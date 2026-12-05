#!/usr/bin/env bash
# Write the CycloneDX SBOM of the `rledger` release binaries.
#
# What ships is the `rustledger` crate built `--no-default-features --features
# mimalloc` (release-build.yml): no wasmtime, no Python or WASM plugin runtime.
# cargo-cyclonedx cannot describe that on its own. It resolves features across
# the whole workspace, and other members depend on `rustledger` with its
# default features, so its BOM lists the plugin runtimes the release leaves
# out (375 components where the binary links 293, wasmtime among the extra).
# So: generate with cargo-cyclonedx for the license, purl and hash metadata,
# then keep only the packages `cargo tree` resolves for the release's exact
# feature selection, normal (linked) dependencies only, and drop dependency
# edges to anything removed.
#
# Usage: scripts/release-sbom.sh TARGET OUT.cdx.json
# Needs: cargo, cargo-cyclonedx, jq.
set -euo pipefail

target=${1:?usage: $0 TARGET OUT.cdx.json}
out=${2:?usage: $0 TARGET OUT.cdx.json}
features=(--no-default-features --features mimalloc)

cd "$(dirname "$0")/.."

# The exact package set of the shipped binary, as "name version" lines.
# `--color never`: CI sets CARGO_TERM_COLOR=always, and color codes in the
# output would break the parsing below.
keep=$(cargo tree --locked -q --color never -p rustledger "${features[@]}" -e normal \
  --target "$target" --prefix none --format '{p}' |
  sed -E 's/ \(.*//; s/ v/ /' | sort -u)

name="rustledger-sbom-$$"
cargo cyclonedx -q --format json --spec-version 1.5 --no-build-deps \
  --manifest-path crates/rustledger/Cargo.toml "${features[@]}" \
  --target "$target" --override-filename "$name"
raw="crates/rustledger/$name.json"
# cargo-cyclonedx writes one file per workspace member; only ours is wanted.
trap 'find crates -name "$name.json" -delete' EXIT

jq --arg keep "$keep" '
  ($keep | split("\n") | map(select(length > 0)) | map({(.): true}) | add) as $k
  | .components |= map(select($k[.name + " " + .version]))
  | ([.metadata.component["bom-ref"]] + [.components[]["bom-ref"]]) as $refs
  | ($refs | map({(.): true}) | add) as $r
  | .dependencies |= (map(select($r[.ref]))
      | map(if .dependsOn then .dependsOn |= map(select($r[.])) else . end))
' "$raw" >"$out"

want=$(wc -l <<<"$keep")
got=$(jq '.components | length' "$out")
# The crate itself is the BOM's metadata.component, not a component.
if [ "$got" -ne $((want - 1)) ]; then
  echo "error: SBOM has $got components, cargo tree resolves $((want - 1)) dependencies" >&2
  comm -3 <(grep -v "^rustledger [0-9]" <<<"$keep" | sort) \
    <(jq -r '.components[] | .name + " " + .version' "$out" | sort) >&2 || true
  exit 1
fi
echo "SBOM: $out, CycloneDX $(jq -r .specVersion "$out"), $got components for $target"
