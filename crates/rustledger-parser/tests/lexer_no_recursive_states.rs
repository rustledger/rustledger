//! No rule of the lexer may loop through two or more DFA states (#2789).
//!
//! logos's default code generation makes each DFA state a function and each
//! transition a call (`return stateN(lex, offset, context)`); a state that
//! loops onto itself is a plain loop instead. So a cycle of two or more
//! states in the call graph is a recursion, one frame per time round it,
//! and a long enough token overflows the stack: in debug builds, and in
//! release wasm32, which has no tail calls. The shapes that had one are
//! scanned by hand (see "No rule may loop through more than one DFA state"
//! on `Token`); this test runs logos's code generator over the `Token` enum
//! as it is written in `src/logos_lexer.rs` and fails on any cycle left, so
//! a new rule that has one fails here rather than on someone's input.
//!
//! The analysis reads the generated code's text, so it first proves itself
//! on a rule known to recurse and one known not to: if logos changes how it
//! generates code, those checks fail rather than this test passing on
//! nothing.

use std::collections::BTreeMap;

/// The state functions of the code logos generates for `item` (an enum with
/// its `#[regex]` / `#[token]` attributes, no derive), each with the states
/// it calls.
fn call_graph(item: &str) -> BTreeMap<String, Vec<String>> {
    let tokens: proc_macro2::TokenStream = item.parse().expect("the enum tokenizes");
    let mut code = logos_codegen::generate(tokens).to_string();
    // The initial call into the root state follows the last state function;
    // it is not a transition.
    if let Some(at) = code.rfind("(lex , lex . offset () , None)") {
        code.truncate(at);
    }
    let starts: Vec<usize> = code.match_indices("fn state").map(|(i, _)| i).collect();
    let mut bodies = BTreeMap::new();
    for (k, &start) in starts.iter().enumerate() {
        let end = starts.get(k + 1).copied().unwrap_or(code.len());
        let body = &code[start + "fn ".len()..end];
        let name: String = body
            .chars()
            .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
            .collect();
        bodies.insert(name.clone(), body[name.len()..].to_string());
    }
    bodies
        .iter()
        .map(|(name, body)| {
            let calls = bodies
                .keys()
                .filter(|callee| body.contains(&format!("{callee} (lex , offset , context)")))
                .cloned()
                .collect();
            (name.clone(), calls)
        })
        .collect()
}

/// The cycles of `graph`: its strongly connected components of two or more
/// states, or of one state that calls itself (Tarjan's algorithm, iterative).
fn cycles(graph: &BTreeMap<String, Vec<String>>) -> Vec<Vec<String>> {
    let names: Vec<&String> = graph.keys().collect();
    let id: BTreeMap<&String, usize> = names.iter().enumerate().map(|(i, n)| (*n, i)).collect();
    let adj: Vec<Vec<usize>> = names
        .iter()
        .map(|n| graph[*n].iter().map(|m| id[m]).collect())
        .collect();
    let n = adj.len();
    let (mut index, mut low, mut on_stack) = (vec![usize::MAX; n], vec![0; n], vec![false; n]);
    let (mut stack, mut found, mut counter) = (Vec::new(), Vec::new(), 0);
    for root in 0..n {
        if index[root] != usize::MAX {
            continue;
        }
        let mut work = vec![(root, 0usize)];
        while let Some(&(v, edge)) = work.last() {
            if edge == 0 && index[v] == usize::MAX {
                index[v] = counter;
                low[v] = counter;
                counter += 1;
                stack.push(v);
                on_stack[v] = true;
            }
            if let Some(&w) = adj[v].get(edge) {
                work.last_mut().expect("non-empty").1 += 1;
                if index[w] == usize::MAX {
                    work.push((w, 0));
                } else if on_stack[w] {
                    low[v] = low[v].min(index[w]);
                }
                continue;
            }
            work.pop();
            if let Some(&(parent, _)) = work.last() {
                low[parent] = low[parent].min(low[v]);
            }
            if low[v] == index[v] {
                let mut component = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on the stack");
                    on_stack[w] = false;
                    component.push(names[w].clone());
                    if w == v {
                        break;
                    }
                }
                if component.len() > 1 || adj[v].contains(&v) {
                    found.push(component);
                }
            }
        }
    }
    found
}

/// The `Token` enum as written in `src/logos_lexer.rs`, without its derive
/// line (logos's generator takes the item a derive receives).
fn token_enum_source() -> String {
    let path = concat!(env!("CARGO_MANIFEST_DIR"), "/src/logos_lexer.rs");
    let source = std::fs::read_to_string(path).expect("read src/logos_lexer.rs");
    let start = source
        .find("pub enum Token<'src> {")
        .expect("`pub enum Token<'src>` in src/logos_lexer.rs");
    let end = start
        + source[start..]
            .find("\n}\n")
            .expect("the enum's closing brace at column 0")
        + 2;
    source[start..end].to_string()
}

#[test]
fn test_cycle_analysis_finds_a_known_recursive_rule() {
    let graph = call_graph(r#"enum T { #[regex("(ab)+")] X, #[regex("é+")] Y }"#);
    assert!(graph.len() >= 3, "too few state functions found: {graph:?}");
    assert_eq!(cycles(&graph).len(), 2, "{graph:?}");
}

#[test]
fn test_cycle_analysis_finds_no_cycle_in_a_self_loop() {
    let graph = call_graph(r#"enum T { #[regex("[a-z]+")] X, #[regex("[0-9]+(\\.[0-9]*)?")] Y }"#);
    assert!(graph.len() >= 3, "too few state functions found: {graph:?}");
    assert!(
        graph.values().any(|calls| !calls.is_empty()),
        "no transitions found: {graph:?}"
    );
    assert_eq!(cycles(&graph), Vec::<Vec<String>>::new());
}

#[test]
fn test_lexer_token_rules_have_no_recursive_state_cycle() {
    let graph = call_graph(&token_enum_source());
    assert!(
        graph.len() > 50,
        "only {} state functions found: did logos's code generation change?",
        graph.len()
    );
    let found = cycles(&graph);
    assert!(
        found.is_empty(),
        "the lexer's DFA has {} cycle(s) through two or more states, each a \
         recursion per repetition under logos's default code generation; scan \
         that rule by hand (see `Token`'s docs): {found:?}",
        found.len()
    );
}
