pub fn first_word(s: &String) -> &str {
    let bytes = s.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b' ' {
            return &s[..i];
        }
    }
    &s[..]
}

pub fn demo() -> usize {
    let mut s = String::from("hello world");
    let w = first_word(&s);
    s.clear();
    w.len()
}
