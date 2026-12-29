#!/usr/bin/env bash
set -euo pipefail

# Fetch Beancount Test Files from Multiple Sources
#
#   ./scripts/fetch-compat-test-files.sh             # the pinned corpus
#   ./scripts/fetch-compat-test-files.sh --at-head   # each branch tip, pins untouched
#   ./scripts/fetch-compat-test-files.sh --bump      # each branch tip, pins rewritten
#
# Downloads the .beancount files of the open source projects below into
# tests/compatibility/files, the compatibility corpus every corpus baseline
# under tests/baselines/ pins.
#
# PINNED. Each `fetch_repo` line names the commit it is fetched at, so the
# corpus is a function of this file: CI caches it under a key that hashes this
# file, and every machine that runs the script gets the same bytes (#3557).
# Before pins, each repository was cloned at its branch tip, so a cache
# eviction silently changed the corpus under unchanged baselines, and the
# harnesses could only warn about a downloaded file with no pin.
#
# A pinned fetch that fails is an ERROR (after retries): the corpus would not
# be the pinned one, and every baseline would report the missing files. A
# repository that is gone upstream is removed from this list in a reviewed
# change, as tarioch/beancern and others were (#2473).
#
# Bumping the pins (one repository: edit its SHA; all of them: `--bump`,
# which fetches every tip and rewrites the SHAs in place), then regenerate
# every manifest that reads the corpus and commit them with the bump:
#
#   ./scripts/fetch-compat-test-files.sh --bump
#   ./scripts/regen-corpus-baselines.sh                  # parser and CST
#   python3 -I scripts/compat-semantic-parity.py ... --update
#   python3 -I scripts/compat-parse-error-parity.py ... --update
#
# (the full commands for the last two: tests/baselines/README.md). `--at-head`
# is what `corpus-baseline-drift.yml` runs weekly to report what a bump would
# change; it tolerates a few failed clones, as the unpinned fetch did.
#
# A pin is the commit fetched with `git fetch --depth=1 <url> <sha>`, which
# GitHub serves for any commit reachable from a branch or tag. A `"branch"`
# after the SHA is the branch `--at-head` and `--bump` follow (the default
# branch when absent); the pinned fetch does not read it.

DEST="tests/compatibility/files"
TMPDIR="$(mktemp -d "${TMPDIR:-/tmp}/beancount-fetch.XXXXXX")"

MODE=pinned
case "${1:-}" in
  "") ;;
  --at-head) MODE=head ;;
  --bump) MODE=bump ;;
  *)
    echo "usage: $0 [--at-head | --bump]" >&2
    exit 2
    ;;
esac
SCRIPT="$(cd "$(dirname "$0")" && pwd)/$(basename "$0")"

# Only the branch-tip modes tolerate a failed clone (each repo is a
# best-effort source there), up to this many; the count is recorded in
# `$DEST/.fetch-failures`, which corpus-baseline-drift.py reads so it never
# reports a failed clone's files as deleted upstream.
FETCH_FAILURES=0
MAX_FETCH_FAILURES=15
# `name old new` per repository whose tip is not its pin (branch-tip modes).
BUMPS=()

echo "=== Fetching Beancount Test Files ($MODE) ==="
echo ""

mkdir -p "$DEST"

cleanup() {
  rm -rf "$TMPDIR"
}
trap cleanup EXIT

# git fetch of one ref into an empty repository, then a checkout of it.
# Retried: one transient network error must not fail a pinned fetch.
fetch_tree() {
  local dir="$1" url="$2" ref="$3" attempt
  for attempt in 1 2 3; do
    rm -rf "$dir"
    if git -c init.defaultBranch=main init -q "$dir" &&
      git -C "$dir" fetch -q --depth=1 "$url" "$ref" &&
      git -C "$dir" -c advice.detachedHead=false checkout -q FETCH_HEAD; then
      return 0
    fi
    echo "  attempt $attempt to fetch $url $ref failed" >&2
    [ "$attempt" -lt 3 ] && sleep $((attempt * 10))
  done
  return 1
}

# fetch_repo NAME OWNER/REPO SHA [BRANCH]
#
# The repository's .beancount files are copied flat into $DEST/NAME, path
# separators turned into `_`. The directory is emptied first, so a file the
# pinned commit does not have cannot survive from an earlier corpus.
fetch_repo() {
  local name="$1"
  local repo="$2"
  local pin="$3"
  local branch="${4:-}"
  local subdir="$DEST/$name"
  local url="https://github.com/$repo"
  local ref="$pin"

  if [ "$MODE" != pinned ]; then
    ref="${branch:-HEAD}"
  fi

  rm -rf "$subdir"
  mkdir -p "$subdir"
  echo "Fetching $name..."

  if ! fetch_tree "$TMPDIR/$name" "$url" "$ref"; then
    if [ "$MODE" = pinned ]; then
      echo "ERROR: could not fetch $repo at its pin $pin (see stderr above)." >&2
      echo "If the repository or commit is gone upstream, remove or re-pin it in $0." >&2
      exit 1
    fi
    echo "  Warning: Failed to clone $name (see stderr above)"
    FETCH_FAILURES=$((FETCH_FAILURES + 1))
    if [ "$FETCH_FAILURES" -ge "$MAX_FETCH_FAILURES" ]; then
      echo ""
      echo "ERROR: $FETCH_FAILURES clone failures reached the abort threshold ($MAX_FETCH_FAILURES)." >&2
      echo "Check the network and GitHub's status before retrying." >&2
      exit 1
    fi
    return 0
  fi

  local got
  got=$(git -C "$TMPDIR/$name" rev-parse HEAD)
  if [ "$MODE" = pinned ] && [ "$got" != "$pin" ]; then
    echo "ERROR: fetched $got for $repo, expected its pin $pin" >&2
    exit 1
  fi
  if [ "$got" != "$pin" ]; then
    echo "  tip $got (pinned $pin)"
    BUMPS+=("$name $pin $got")
  fi

  # Find and copy all .beancount files, preserving some path info in filename
  find "$TMPDIR/$name" -path "$TMPDIR/$name/.git" -prune -o -name "*.beancount" -type f -print | while read -r f; do
    # Create a unique filename based on relative path
    relpath="${f#"$TMPDIR/$name/"}"
    safename=$(echo "$relpath" | tr '/' '_')
    if ! cp "$f" "$subdir/$safename"; then
      echo "  Warning: failed to copy $relpath" >&2
    fi
  done
  rm -rf "${TMPDIR:?}/$name"

  count=$(find "$subdir" -name "*.beancount" | wc -l | tr -d ' ')
  echo "  Found $count files"
}

# 1. beancount v2 - most comprehensive test data
# Skip beancount v2 - uses plugins removed in v3
# fetch_repo "beancount-v2" "beancount/beancount" "v2"

# 2. beancount v3
fetch_repo "beancount-v3" "beancount/beancount" f6dd8dfede9f2c4fec3ca312d4c499b25aa402a0 "v3"

# 2b. beancount v1 (legacy, may have different test cases)
fetch_repo "beancount-v1" "beancount/beancount" 1203233e63a2dbdaa9513eef9ee41bd005853f2d "v1"

# 3. fava - web interface with test data
fetch_repo "fava" "beancount/fava" 80e87ed98eb4e0491a061c9f35fc936a4fc0c55f

# 4. beangulp - importer framework
fetch_repo "beangulp" "beancount/beangulp" 81972f0e2ad14f24140598cb292bedbb20fe6a83

# 5. ledger2beancount - conversion tool tests
fetch_repo "ledger2beancount" "beancount/ledger2beancount" 1114142aa85c00423225112ba6c24c17a7e9ecea

# 6. beancount-import - import web UI
fetch_repo "beancount-import" "jbms/beancount-import" 8123dac8d5cd7299a7a6ac1ff96d1b90d2bb868e

# 7. LaunchPlatform parser - standalone parser tests
fetch_repo "launchplatform" "LaunchPlatform/beancount-parser" e7e9c4b66ce86cfb03421f3290d7b8b14c40f43f

# 8. smart_importer - ML importers
fetch_repo "smart-importer" "beancount/smart_importer" db71e8cd5538d079324472d276708979adc95506

# 9. beancount_reds_importers
fetch_repo "reds-importers" "redstreet/beancount_reds_importers" 7a3f7c73bac42696b5fb82d53030cf5dad241419

# 10. Community examples
fetch_repo "community-wileykestner" "wileykestner/beancount-example" ede2c5470bec42df42fe54159e94d1fde67a5544

# 11. Parser Lima - comprehensive parser test suite (246 files)
fetch_repo "parser-lima" "tesujimath/beancount-parser-lima" 66004d0c819f57bab3f2280ad2bb21fb2b73b232

# 12. Fava Investor - investment tracking plugin
fetch_repo "fava-investor" "redstreet/fava_investor" f83db450ae3bd47d228c0fcc8b0db7b954f51d26

# 13. Fava Dashboards
fetch_repo "fava-dashboards" "andreasgerstmayr/fava-dashboards" 666778144eace5227c48d7c9119e5314b290dc53

# 14. Beancern (tariochbctools): removed, see the note above "Forks with Test Data".

# 15. double-entry-generator - Chinese accounting tool
fetch_repo "double-entry-generator" "deb-sig/double-entry-generator" 97a4f653347dcacfc383580ab00d78d7e8eeda8f

# 16. beanahead - forward-looking beancount entries
fetch_repo "beanahead" "maread99/beanahead" 6c986d62b905917ade10b19f862cd2737d888ad3

# 17. beancount-boilerplate-cn - Chinese beancount examples
fetch_repo "beancount-boilerplate-cn" "mckelvin/beancount-boilerplate-cn" f250b25c2a05b6cf922b59a598ffb4fda4dead8d

# 18. gnucash-to-beancount converter tests
fetch_repo "gnucash-to-beancount" "andrewstein/gnucash-to-beancount" 069a2ffe7685b92c8502eda65f3cb861fe60128b

# === Official Beancount Org ===
fetch_repo "beancount2ledger" "beancount/beancount2ledger" 06570cd7c563e0ac3ebe14c0ebfed6a7cfb04f45
fetch_repo "beangrow" "beancount/beangrow" 1477a7efc49001dc5c2fa9f19fb3a426a164c0d1
fetch_repo "fava-plugins" "beancount/fava-plugins" 32b299a0cae317a434c09aa772575131e0c144f6

# === Plugins ===
fetch_repo "autobean" "SEIAROTg/autobean" cc20c41bf183b53c074d76bdca9ab7e40850c732
fetch_repo "beancount-lazy-plugins" "Evernight/beancount-lazy-plugins" d22b25b9a5258c312709a7e181b05bc8ce05be6c
fetch_repo "beancount-plugins-metadata" "seltzered/beancount-plugins-metadata-spray" 4a0dc9b788b254743426228b3ba443a89f185e2b
fetch_repo "beancount-portfolio-alloc" "ghislainbourgeois/beancount_portfolio_allocation" 79aeb16bc168afd7668d1852969adbb4b8d99ddc
fetch_repo "reds-plugins" "redstreet/beancount_reds_plugins" b3e3ba0eaa843cd6bfd2597a79c5bae8c4deec75
fetch_repo "michaelbull-plugins" "michaelbull/beancount-plugins" de9e5d0e0fce1f3afd14c1e8b64729d8ee3183a8
fetch_repo "davidastephens-plugins" "davidastephens/beancount-plugins" 802cc8acde28c9554db80cdc3aa7c38776d3c246
fetch_repo "fkarg-plugins" "fkarg/beancount-plugins" afec18f84f71bfe6407207891a3f4c30df0bba2b

# === Fava Extensions ===
fetch_repo "fava-envelope" "polarmutex/fava-envelope" 38572dd7dd844f7a13d6cbed4148ba3996926f8a
fetch_repo "fava-portfolio-returns" "andreasgerstmayr/fava-portfolio-returns" 365be1bb5417885651d2e03929ffc1841258da96
fetch_repo "fava-portfolio-summary" "PhracturedBlue/fava-portfolio-summary" 7d3301619025d735830c389948e5527456050d44
fetch_repo "fava-classy-portfolio" "seltzered/fava-classy-portfolio" 6fd98b41697f9b710eeda5695d2f2078997d2874
fetch_repo "fava-tax-loss" "redstreet/fava_tax_loss_harvester" dac54123539fc2fee7d63c0f2ae3654bd0b82c6e
fetch_repo "fava-budget-freedom" "Leon2xiaowu/fava_budget_freedom" cf61a17fa1b3f0b0bbd9e391eadc1624f38b9c3a

# === Importers - Germany ===
fetch_repo "beancount-commerzbank" "siddhantgoel/beancount-commerzbank" 604772fcb4e7dc26cf0382990622247cba758e7d
fetch_repo "beancount-dkb" "siddhantgoel/beancount-dkb" 311828e3760e8091d450cc3fc52afa714fa9b376
fetch_repo "beancount-ing" "siddhantgoel/beancount-ing" c2e77c50c367e8adfa5d46d7a7c1c192109dd2f9
fetch_repo "beancount-n26" "siddhantgoel/beancount-n26" bd530a1b080a6a992a1b0923bf6f641d83522ce8
fetch_repo "beancount-volksbank" "Fjanks/beancount-importer-volksbank" 6d3d0539a1b17f9959abf49f6475a0416e448a57

# === Importers - France ===
fetch_repo "beancount-ce" "ArthurFDLR/beancount-ce" cd766dfd62cbc5ab79a7b89d8c6bbd881495b545
fetch_repo "beancount-mytools" "grostim/Beancount-myTools" ac4b9ac6a2e8d72ffcd0764517f67e0cc5150c6c
fetch_repo "vrischmann-importers" "vrischmann/beancount-importers" 44562cf3b5ccf4981f4acda81de3d55d10f38208

# === Importers - India ===
fetch_repo "beancount-india" "dumbPy/beancount-importers-india" 37415de698470d82196ded1f6ce72f4c10f716c0
fetch_repo "prabusw-india" "prabusw/beancount-importers-india" a749036fcaf1d6cebb88eabf2662bd122a6c76cb

# === Importers - Netherlands ===
fetch_repo "beancount-abnamro" "deepakg/beancount-abnamro" 46add42a58b2770266997b871683faab0f67b004

# === Importers - Switzerland ===
fetch_repo "beancounttools" "tarioch/beancounttools" 6e9a1e820dfd3ce1cfcac34fdfb3d4f42a4dce3b
fetch_repo "drnuke-bean" "Dr-Nuke/drnuke-bean" 3145bede15ebeb3bd4157c2b10004d418618a9da

# === Importers - UK ===
fetch_repo "evernight-importers" "Evernight/beancount-importers" 06fcd1200d3825eb7a0669f35bd313b2efcaf8cd

# === Importers - US ===
fetch_repo "beancount-capitalone" "mtlynch/beancount-capitalone" 2101e53d9b0d8500ec8b991c2aed3bf6f220bc9b
fetch_repo "beancount-chase-bank" "mtlynch/beancount-chase-bank" e984c427488325749ce04c640f1e86032303eacc
fetch_repo "beancount-chase" "ArthurFDLR/beancount-chase" 5a9a13d147b33fcfb4df70073f4f8f41a5f93bc8
fetch_repo "beancount-mercury" "mtlynch/beancount-mercury" 2892542da6084673000792220006121e5c1cc0b6

# === Converters ===
fetch_repo "csv2beancount" "PaNaVTEC/csv2beancount" 4f914fa6643004c374f99e7406d4f5d433409eb1
fetch_repo "henriquebastos-gnucash" "henriquebastos/gnucash-to-beancount" 8017c73614ef0ad54f3b7958d7f23a8f94589a66
fetch_repo "dtrai2-gnucash" "dtrai2/gnucash-to-beancount" 90a2cc1b925b18501fad52ca9554c54299ac505b
fetch_repo "glasserc-ledger" "glasserc/ledger-to-beancount" d57b648eb1bd51a4f7bfc2bc42a83b564be00ac6
fetch_repo "quicken2beancount" "mortisj/quicken2beancount" f5bf0ea378b840bd21848f2a966c7c569d3a9b0a

# === Tools ===
fetch_repo "beancount-black" "LaunchPlatform/beancount-black" ce264ede73f0446920529b14b3f6b9142e15b56a
fetch_repo "beancount-categorizer" "bratekarate/beancount-categorizer" 9900eaafa47eb0684f9896933bbcff27f8f235be
fetch_repo "lazy-beancount" "Evernight/lazy-beancount" 888d722f581fd35e21380450f9d9257e42358fbe
fetch_repo "beancount-ynab" "hoostus/beancount-ynab" 04eb29b2198ed16f25716f61391b83749e7a7661

# === Bots/UI ===
fetch_repo "beancount-bot-tg" "LucaBernstein/beancount-bot-tg" 203216622e066e678cd10e782dfaa6da6f2b17bd
fetch_repo "beancount-telegram-bot" "blinkstu/beancount-telegram-bot" 95ed49e3f6a7e640881b8c9c619cad374ec07e49
fetch_repo "beancount-mobile" "xuhcc/beancount-mobile" 6c73d6034b6358a31474d97a38cd19711f0ebe1e

# === Editor/Language Support ===
fetch_repo "beancount-language-server" "polarmutex/beancount-language-server" 5eb333a3824dc7694d5c41a85f478edb46adf24c
fetch_repo "tree-sitter-beancount" "polarmutex/tree-sitter-beancount" 97e38a1f9a20ec3d34ea9381bb45f2ba988c0de0
fetch_repo "vscode-beancount" "Lencerf/vscode-beancount" 4e1aba74012b6c58cdb7c1bbb56013fa1dc7d88e
fetch_repo "vim-beancount" "nathangrigg/vim-beancount" 589a4f06f3b2fd7cd2356c2ef1dafadf6b7a97cf

# === Examples/Tutorials ===
fetch_repo "awesome-beancount-wzyboy" "wzyboy/awesome-beancount" cbff4d64aab29a4f9452a98270e5321b985fd879
fetch_repo "awesome-beancount-siddhant" "siddhantgoel/awesome-beancount" a21809127427bb1032c9bfd2fafd16bdc1f297ee
fetch_repo "donearm-ledger" "Donearm/ledger" 8d14cc6518b036fdcbab999b329a21d6c200cfb8

# === Misc ===
fetch_repo "jbeancount" "jbeancount/jbeancount" b22e7ad96f0754dbd1bb6411d9c5c96c44735488
fetch_repo "beanpost" "gerdemb/beanpost" dec44298d72451b529b238e4337cb5210f1b3dfc
fetch_repo "portfolio-returns" "hoostus/portfolio-returns" 20b30ee34a4493da0e7c4f1847e2557d2dd8bf2c

# === Alternative Parsers/Implementations ===
fetch_repo "twilco-beancount" "twilco/beancount" 2d2dd1dfb0ff210e2685f8a0b22950dab4233f29
fetch_repo "jcornaz-parser" "jcornaz/beancount-parser" 62a29e9c4dd2a1d1cd65b87a50f79e4ad204c93d
fetch_repo "intellij-beancount" "Ramblurr/intellij-beancount" 60fc0c29891cb0576a53555c871bd814d806a79e
fetch_repo "jord1e-jbeancount" "jord1e/jbeancount" 31bad8873acbfbab7ce0fd2fe5636e0982cfdda0

# === More Official ===
fetch_repo "beanprice" "beancount/beanprice" ab9e0cc2f03029d5af59f5bfcea38f03e271fb3d
fetch_repo "finance-dl" "jbms/finance-dl" 3c4d1be08cde9f9ca9729058b1a3782a152676af

# === Chinese Tools ===
fetch_repo "beancount-gs" "BaoXuebin/beancount-gs" 3950fb74e53518f9df114b45f542e7e595757129
fetch_repo "beancount-chinese-manual" "maonx/Beancount-Chinese-User-Manual" 5f9537569619b3b42179a4b9c2fb3dd6a39bcb05
fetch_repo "homemade-importers" "heyeshuang/beancount-homemade-importers" 42edabf6e32db62aa7cb75118d700b4a6021af81

# === More Community ===
fetch_repo "beancount-mode" "beancount/beancount-mode" 37648f983ff42426b1f364831ce7d2d0d735686b
fetch_repo "sublime-beancount" "norseghost/sublime-beancount" 9f8dc3415d3dcf078b0ec1433b3d651d941399f1
fetch_repo "zed-beancount" "zed-extensions/beancount" 52d79bd2f0b0872818aebd228f9406155c167d73
fetch_repo "beancount-exporter" "LaunchPlatform/beancount-exporter" 0cab1a25b142d36be522181a8a02365d5cfbc25f
fetch_repo "beanhub-forms" "LaunchPlatform/beanhub-forms" 3d8e7536ea16733eec7fb6132d8ebc1b322f35c6
fetch_repo "beanhub-web-react" "LaunchPlatform/beanhub-web-react" 1125dadbaf9e9f1a4754b1051b89a289cbd00a5c
fetch_repo "beancount-exchangerates" "xuhcc/beancount-exchangerates" 6f032c65926198e564fabbdd6ca768cefbce9a8c
fetch_repo "beancount-cryptoassets" "xuhcc/beancount-cryptoassets" 557f722ef8000bb54c1747e533c5f03f35ebdd65

# Removed 2026-10: tarioch/beancern, LaunchPlatform/beancount-extract and
# iocoop/beancount no longer exist (GitHub 404), and contributed no corpus
# files. Left in, they failed to clone on every run, so `.fetch-failures` was
# never 0 and corpus-baseline-drift.py suppressed EVERY "file is gone" entry
# as possibly a failed clone -- a real upstream deletion could never be
# reported (#2473).
# === Forks with Test Data ===
fetch_repo "beancount-valuation" "Evernight/beancount-valuation" 43cd0eedd448aeaa4494f519c2bc9965f3d63938

# === More Converters ===
fetch_repo "ofxtools" "csingley/ofxtools" d4e20427b56573e17c2fb26f925d584967f959e0
fetch_repo "beancount-bot" "StdioA/beancount-bot" bc4d288dda572b4e5030873ffd6d6b39f680311a
fetch_repo "zhangzhishan-importer" "zhangzhishan/beancount_importer" c3200701a5d87c05f8740b608c7c5ebd36f24859

# === More Regional Importers ===
fetch_repo "jamatute-importer" "jamatute/beancount-importer" a5f510298a09d3543652eeb8961686abce8eab84
fetch_repo "balancechange" "daniel-wells/beancount_balancechange" cd5496872d9885290f4931a87f8498492bed272c
fetch_repo "beancount-balexpr" "w1ndy/beancount_balexpr" 814f8763c6206120bbc90b7cdb4aac1c8fd73c28
fetch_repo "checkclosed" "daniel-wells/beancount_checkclosed" e9382b7044d62ee05be20c27a5de5a32ee87dff1

# === More LSP/Editor Tools ===
fetch_repo "fengkx-lsp" "fengkx/beancount-lsp" c98ad986752778813a46da3fada021ce2b91ec9b
fetch_repo "matze-ls" "matze/beancount-language-server" 8740d655cd5c611423da537f6405228f2f5797d9
fetch_repo "vscode-beancount-langserver" "polarmutex/vscode-beancount-langserver" 4140d1d671960cad6ed9871c70d8bee2e6b05960
fetch_repo "beanquery-mcp" "vanto/beanquery-mcp" 92f54c5498d0877c0cf28c938a0fd47794dd7510

# === More from GitHub Topics ===
fetch_repo "beancount-fava-gtk" "johannesjh/fava-gtk" 694aadf6fc70d8f386533020972c941fa0bf494c
fetch_repo "autobean-format" "SEIAROTg/autobean-format" 545fbb8ba4b29622f0716919b8798f435bbf414c
fetch_repo "autobean-refactor" "SEIAROTg/autobean-refactor" 7d8997df1d692d76332578adf593487dbcce040d

# === From GitHub Code Search ===
fetch_repo "beanbot" "dumbPy/beanbot" ce5afe17ba1b14675cc4a96e26f790797a2d66e2
fetch_repo "pynomina" "WolfgangFahl/pynomina" 400787ef31e3a343ba0046427a956dd46bc9fc2f
fetch_repo "beancount-blog-examples" "LalitMaganti/beancount-blog-examples" 582d93c4f62e8d18105ca708535fa957819b02f0
fetch_repo "beancount-staging" "jakobhellermann/beancount-staging" e41d37cabe2b7b8ae1b5ce9e5acf0e828c52132a
fetch_repo "pinto-reports" "sjoblomj/pinto-reports" f2d299d97c0598abf4eab0bc2edb703503d07b2d
fetch_repo "portfolio-eidorb" "eidorb/portfolio" 2409b378f8e345848e76e940303056e46f90f66f
fetch_repo "apyb-financeiro" "apyb/financeiro" 1fb6e90e3d6162824cbd2fc5e971dbee6b5951da
fetch_repo "cookbook-beancount-llm" "David-Barnes-Data-Imaginations/cookbook-beancount-llm" 5f0fa89d7d3777cef108ea206a51c6a8fe4ae697

# === Fix short plugin names ===
# Some test files use short plugin names that only work in specific Python environments.
# Replace them with full module paths for compatibility testing.
echo ""
echo "=== Fixing short plugin names ==="

# Fix beancount_reds_plugins capital_gains_classifier short names
find "$DEST" -name "*.beancount" -type f -exec grep -l 'plugin "gain_loss"' {} \; 2>/dev/null | while read -r file; do
  sed -i 's/plugin "gain_loss"/plugin "beancount_reds_plugins.capital_gains_classifier.gain_loss"/' "$file"
  echo "  Fixed: $(basename "$file")"
done

find "$DEST" -name "*.beancount" -type f -exec grep -l 'plugin "long_short"' {} \; 2>/dev/null | while read -r file; do
  sed -i 's/plugin "long_short"/plugin "beancount_reds_plugins.capital_gains_classifier.long_short"/' "$file"
  echo "  Fixed: $(basename "$file")"
done

# Fix beanahead rx_txn_plugin short name
find "$DEST" -name "*.beancount" -type f -exec grep -l 'plugin "rx_txn_plugin"' {} \; 2>/dev/null | while read -r file; do
  sed -i 's/plugin "rx_txn_plugin"/plugin "beanahead.plugins.rx_txn_plugin"/' "$file"
  echo "  Fixed: $(basename "$file")"
done

# Fix plugins.redstreet.zerosum path to beancount_reds_plugins.zerosum
find "$DEST" -name "*.beancount" -type f -exec grep -l 'plugins.redstreet.zerosum' {} \; 2>/dev/null | while read -r file; do
  sed -i 's/plugins\.redstreet\.zerosum/beancount_reds_plugins.zerosum/' "$file"
  echo "  Fixed: $(basename "$file")"
done

# === Deduplication ===
# Remove duplicate files based on content hash to avoid testing the same content twice
echo ""
echo "=== Deduplicating files by content hash ==="

# Build hash index: hash -> first file with that hash
declare -A seen_hashes
duplicates_removed=0

# Process all .beancount files
while IFS= read -r -d '' file; do
  hash=$(sha256sum "$file" | cut -d' ' -f1)
  if [[ -n ${seen_hashes[$hash]:-} ]]; then
    # Duplicate found - remove it
    rm "$file"
    duplicates_removed=$((duplicates_removed + 1))
  else
    seen_hashes[$hash]="$file"
  fi
# LC_ALL=C is load-bearing, not tidiness. The survivor of a duplicate pair is
# whichever name sorts first, so collation decides which files the corpus
# contains. Under en_US.UTF-8 punctuation is weak-weighted, so
# `...Repeated2.beancount` sorts before `...Repeated.beancount`; under C the
# byte order reverses it. The manifest was generated on a UTF-8 machine and the
# drift workflow fetches on a C one, so the two disagreed about which member of
# an identical-content pair exists, and it reported phantom "new files with no
# baseline" on every run (#2267). Byte order is identical everywhere; UTF-8
# collation varies with locale and libc version.
done < <(find "$DEST" -name "*.beancount" -type f -print0 | LC_ALL=C sort -z)

echo "  Removed $duplicates_removed duplicate files"

# Summary
echo ""
echo "=== Summary ==="
echo ""

total=0
for dir in "$DEST"/*/; do
  if [ -d "$dir" ]; then
    count=$(find "$dir" -name "*.beancount" | wc -l | tr -d ' ')
    dirname=$(basename "$dir")
    printf "  %-25s %4d files\n" "$dirname:" "$count"
    total=$((total + count))
  fi
done

# Also count top-level files
top_count=$(find "$DEST" -maxdepth 1 -name "*.beancount" | wc -l | tr -d ' ')
if [ "$top_count" -gt 0 ]; then
  printf "  %-25s %4d files\n" "(top-level):" "$top_count"
  total=$((total + top_count))
fi

echo ""
echo "Total: $total beancount files"
# Record the count where a later step can read it. A consumer that regenerates
# the baseline needs to know the corpus is incomplete: files missing because a
# clone failed are indistinguishable, by inspection alone, from files deleted
# upstream, and reporting the first as the second is a confident lie.
echo "$FETCH_FAILURES" > "$DEST/.fetch-failures"

if [ "$FETCH_FAILURES" -gt 0 ]; then
  echo "Note: $FETCH_FAILURES repository clone(s) failed (under the abort threshold of $MAX_FETCH_FAILURES). The corpus may be slightly smaller than usual."
fi
echo ""
echo "Files saved to: $DEST"

# The branch-tip modes: which pins the tips have moved past, and with
# `--bump` the pins rewritten to them (a failed clone keeps its old pin).
if [ "$MODE" != pinned ]; then
  echo ""
  echo "${#BUMPS[@]} repositories have moved past their pin:"
  for b in ${BUMPS[@]+"${BUMPS[@]}"}; do
    read -r name old new <<<"$b"
    echo "pin-bump $name $old $new"
    if [ "$MODE" = bump ]; then
      # Not `sed -i`, whose syntax differs between GNU and BSD.
      sed "s/^\(fetch_repo \"$name\" \"[^\"]*\" \)$old/\1$new/" "$SCRIPT" >"$TMPDIR/bumped"
      cat "$TMPDIR/bumped" >"$SCRIPT"
    fi
  done
  if [ "$MODE" = bump ]; then
    echo "Rewrote the pins in $SCRIPT; regenerate the corpus manifests (see its header)."
  fi
fi
