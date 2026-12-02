#!/usr/bin/env bash
# Make a minimal Lake project with an outside project's Lean toolchain and Mathlib revision, with Mathlib's cached
# build, for compiling closures against the outside pin (run 2026-12-02T0828Z, annex LIV).
#   scripts/external/pin_env.sh <outside lean dir> <new project dir>      then: PIN=<new project dir> compile_closure.sh ...
# Why: some frozen challenges do not elaborate under this repository's Mathlib (O93, O97), so their closures could not
# be compiled locally; the replay job compiles at the pin, but only after a CI round trip. Takes about 10 minutes and
# 5 GB (the Mathlib cache).
set -euo pipefail
OUT=$1; D=$2
rev=$(python3 -c "import json,sys; m=json.load(open(sys.argv[1]+'/lake-manifest.json')); print([p['rev'] for p in m['packages'] if p['name']=='mathlib'][0])" "$OUT")
mkdir -p "$D"; cp "$OUT/lean-toolchain" "$D/"
cat > "$D/lakefile.toml" <<EOT
name = "pinmath"

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4.git"
rev = "$rev"
EOT
cd "$D"; export PATH="$HOME/.elan/bin:$PATH"
lake update && lake exe cache get
echo "pin environment ready: $D (mathlib $rev, $(cat lean-toolchain))"
