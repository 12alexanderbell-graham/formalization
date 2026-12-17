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
# Run 2026-12-17T0827Z: absolute paths. replay.sh passed `nanoda.json` relative to its work dir; after the `cd` below
# the template was not found, nanoda read an empty config and "rejected" Ctl.bad by failing to parse it, a pass of
# this control that tested nothing (found by the Ctl.good acceptance check added below).
abs() { case "$1" in /*) echo "$1" ;; */*) echo "$(cd "$(dirname "$1")" && pwd)/$(basename "$1")" ;; *) if [ -e "$1" ]; then echo "$PWD/$1"; else command -v "$1" || echo "$1"; fi ;; esac; }
PIN=$(abs "$PIN"); L4E=$(abs "$L4E"); NAN=$(abs "$NAN"); [ -z "$TPL" ] || TPL=$(abs "$TPL")
[ -z "$TPL" ] || [ -s "$TPL" ] || { echo "FAIL: kernel_skip_control: nanoda config template $TPL missing or empty"; exit 1; }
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
# Run 2026-12-17T0827Z: a nanoda that fails for any reason (a bad config, a crash) also "rejects"; so first the same
# nanoda, same config, must ACCEPT an export of the well-typed Ctl.good from the same kernel-skipped module.
LEAN_PATH=$LP "$L4E" Ctl.Bad -- Ctl.good > export_good.ndjson || { echo "FAIL: kernel_skip_control: export of Ctl.good"; exit 1; }
sed 's#"export_file_path": *"[^"]*"#"export_file_path": "export_good.ndjson"#' nanoda.json > nanoda_good.json
"$NAN" nanoda_good.json > nanoda_good.log 2>&1 || { echo "FAIL: kernel_skip_control: nanoda rejected the well-typed Ctl.good"; tail -20 nanoda_good.log; exit 1; }
if "$NAN" nanoda.json > nanoda.log 2>&1; then echo "FAIL: kernel_skip_control: nanoda accepted Ctl.bad"; cat nanoda.log; exit 1; fi
echo "kernel_skip_control: ok (Lean kernel rejects Ctl.bad, kernel-skipped build accepts it, nanoda accepts Ctl.good and rejects Ctl.bad: $(grep -m1 -o -a 'assertion failed[^,]*\|[Ee]rror.*' nanoda.log | head -c 100))"
