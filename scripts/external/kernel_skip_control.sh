#!/usr/bin/env bash
# Planted control for the one-kernel route of validation/kernel_heavy.txt lines (run 2026-12-17T0627Z, annex LIV).
#   scripts/external/kernel_skip_control.sh <pin project dir> <lean4export binary> <nanoda_bin> [<nanoda.json template>]
# A module built with -Ddebug.skipKernelTC=true is trusted only through nanoda. This control builds
# kernel_skip_control/Ctl/Bad.lean (an ill-typed theorem `Ctl.bad : False := True.intro`, added by a command that
# bypasses the elaborator) three ways and requires: the Lean kernel rejects it; with the kernel skipped the build
# accepts it (so the skipped build really skipped the check); nanoda rejects the export. Any other outcome: FAIL.
# Tested locally at Lean 4.34.1 / nanoda 7aa17cf: kernel "declaration type mismatch", skipped build rc 0, nanoda
# panics "assertion failed: self.def_eq(u, v)" (exit 101).
set -uo pipefail
PIN=$1; L4E=$2; NAN=$3; TPL=${4:-}
here="$(cd "$(dirname "$0")" && pwd)"; d=$(mktemp -d)
cp -r "$here/kernel_skip_control/Ctl" "$d/"; cp "$PIN/lean-toolchain" "$d/"; mkdir -p "$d/build/Ctl"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH):$d/build
cd "$d"
if LEAN_PATH=$LP lean -R "$d" -o build/Ctl/Bad.olean Ctl/Bad.lean > kernel.log 2>&1; then
  echo "FAIL: kernel_skip_control: the Lean kernel accepted Ctl.bad"; exit 1; fi
grep -q "(kernel) declaration type mismatch" kernel.log || { echo "FAIL: kernel_skip_control: unexpected kernel error"; cat kernel.log; exit 1; }
LEAN_PATH=$LP lean -Ddebug.skipKernelTC=true -R "$d" -o build/Ctl/Bad.olean Ctl/Bad.lean > skip.log 2>&1 \
  || { echo "FAIL: kernel_skip_control: the skipped build rejected Ctl.bad (not a kernel-skipped build)"; cat skip.log; exit 1; }
LEAN_PATH=$LP "$L4E" Ctl.Bad -- Ctl.bad Ctl.good > export.ndjson || { echo "FAIL: kernel_skip_control: export"; exit 1; }
if [ -n "$TPL" ]; then sed 's#"export_file_path": *"[^"]*"#"export_file_path": "export.ndjson"#' "$TPL" > nanoda.json
else printf '{ "export_file_path": "export.ndjson", "use_stdin": false, "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "print_success_message": true }\n' > nanoda.json; fi
if "$NAN" nanoda.json > nanoda.log 2>&1; then echo "FAIL: kernel_skip_control: nanoda accepted Ctl.bad"; cat nanoda.log; exit 1; fi
echo "kernel_skip_control: ok (Lean kernel rejects, skipped build accepts, nanoda rejects: $(grep -m1 -o 'assertion failed[^,]*\|error.*' nanoda.log | head -c 80))"
