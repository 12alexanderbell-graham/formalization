#!/usr/bin/env bash
# Read an outside library's declarations (signatures and definitions) from its BUILD, with no source clone
# (run 2026-12-18T0227Z, annex LIV).
#
#   PIN=<pin env from pin_env.sh> ART=<fetch_build.sh dest> scripts/external/lib_probe.sh '<Mod> [<Mod> ...]' \
#       [-s '<substring> ...'] [-p '<Name> ...'] [-t '<Const> <Const> ...']
#   e.g. PIN=/home/claude/pin_oai ART=/home/claude/art/iso scripts/external/lib_probe.sh \
#          'OAI.Geometry.IsometricImmersion.Main' -s 'all_jets prescribedFactor_' -p 'OAI.SmoothLocal.Geometry.square'
#
# Why: in run 2026-12-18T0227Z the session's GitHub scope did not include openai/math (`gh api` answered 403,
# "not enabled for this session"), so the source clone that every target-O closure had used was unavailable and
# the O83 closure plan named lemmas whose statements nobody could read. The replay artifacts of our own CI hold the
# outside library's .olean files (fetch_build.sh, two days); the environment they load has every statement and
# definition. -s prints `name : type` for every declaration of the outside project whose full name contains a
# substring (names starting with the first component of the first module, e.g. `OAI`); -p prints `#print` of each
# name (definitions with their bodies). Closures were then written against the printed statements and compiled at
# the pin against the artifact (pin_compile.sh), and the binding check stays the replay at the outside pin.
set -uo pipefail
: "${PIN:?set PIN to a pin_env.sh project}"; : "${ART:?set ART to a fetch_build.sh directory}"
MODS=$1; shift
SUBS=""; PRINTS=""; TYPES=""
while [ $# -gt 0 ]; do
  case "$1" in -s) SUBS=$2; shift 2 ;; -p) PRINTS=$2; shift 2 ;; -t) TYPES=$2; shift 2 ;; *) echo "unknown argument $1"; exit 2 ;; esac
done
export PATH="$HOME/.elan/bin:$PATH"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
# Run 2026-12-19T0827Z (annex LIV): a build whose library imports outside packages (O-qrh-*: PrimeNumberTheoremAnd,
# rellich-kondrachov) carries their oleans under $ART/packages/<pkg>/.lake/build/lib/lean (fetch_build.sh prints them);
# without them on LEAN_PATH every probe of that build failed with "unknown module prefix 'RellichKondrachov'"
# (run 2026-12-19T0627Z's O1 estimate). Add every such directory.
PKGS=""; for d in "$ART"/packages/*/.lake/build/lib/lean; do if [ -d "$d" ]; then PKGS="$PKGS:$d"; fi; done
# Run 2026-12-20T1027Z (annex LIV): Lean maps every imported .olean (and, from Lean 4.34, its .olean.private and
# .olean.server) into memory; OpenAI's O-bsd build (14,695 modules) plus Mathlib passed the kernel's default limit of
# 65,530 mappings and the probe stopped at once with "failed to read file '...Chime.olean.private'", a message
# that reads like a broken artifact. Raise the limit when we may, else say why the probe cannot load.
need=$(( ( $(find "$ART/lib/lean" -name '*.olean' 2>/dev/null | wc -l) + 9000 ) * 4 ))
cur=$(cat /proc/sys/vm/max_map_count 2>/dev/null || echo 0)
if [ "$cur" -gt 0 ] && [ "$cur" -lt "$need" ]; then
  { echo "$need" > /proc/sys/vm/max_map_count; } 2>/dev/null \
    && echo "lib_probe: vm.max_map_count raised $cur -> $need (one mapping per .olean part)" >&2 \
    || echo "lib_probe: WARNING vm.max_map_count $cur < about $need: a large build fails with 'failed to read file ... .olean.private'" >&2
fi
TC=$(cat "$PIN/lean-toolchain"); LEAN="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin/lean"
root=$(echo "$MODS" | awk '{print $1}' | cut -d. -f1)
T=$(mktemp -d); f="$T/Probe.lean"
{
  for m in $MODS; do echo "import $m"; done
  echo 'open Lean Elab Command'
  echo 'elab "#lib_probe_sub " root:str pats:str* : command => do'
  echo '  let env ← getEnv'
  echo '  let ps := pats.map (·.getString)'
  echo '  for (n, ci) in env.constants.toList do'
  echo '    let s := n.toString'
  echo '    if s.startsWith root.getString && ps.any (fun p => (s.splitOn p).length > 1) then'
  echo '      let t ← liftTermElabM <| Meta.ppExpr ci.type'
  echo '      logInfo m!"{n} : {t}"'
  # -t (run 2026-12-19T0027Z, annex LIV): search by STATEMENT, not by name. Prints `name : type` for every
  # declaration of the outside project whose type uses, for EACH query, a constant whose full name is the query or
  # ends with `.<query>` (e.g. -t 'ContDiffOn geodesicPhase' finds RiemannianCoordinates.geodesicPhase_variation_smooth).
  # Why: run 2026-12-18T2227Z built a C^2 -> C^inf bootstrap lemma for O143 because no library NAME suggested one;
  # the library's geodesicPhase_variation_smooth (a statement about ContDiffOn of geodesicPhase solutions) and
  # chart_geodesic already did it, and run 2026-12-19T0027Z closed the bridge without the bootstrap.
  echo 'elab "#lib_probe_types " root:str qs:str* : command => do'
  echo '  let env ← getEnv'
  echo '  let qs := qs.map (·.getString)'
  echo '  for (n, ci) in env.constants.toList do'
  echo '    if n.toString.startsWith root.getString && !n.isInternalDetail then'
  echo '      let used := ci.type.getUsedConstants.map (·.toString)'
  echo '      if qs.all (fun q => used.any (fun u => u == q || u.endsWith ("." ++ q))) then'
  echo '        let t ← liftTermElabM <| Meta.ppExpr ci.type'
  echo '        logInfo m!"{n} : {t}"'
  if [ -n "$TYPES" ]; then printf '#lib_probe_types "%s"' "$root"; for s in $TYPES; do printf ' "%s"' "$s"; done; echo; fi
  if [ -n "$SUBS" ]; then printf '#lib_probe_sub "%s"' "$root"; for s in $SUBS; do printf ' "%s"' "$s"; done; echo; fi
  for p in $PRINTS; do echo "#print $p"; done
} > "$f"
LEAN_PATH="$LP:$ART/lib/lean$PKGS" "$LEAN" "$f" 2>&1 | grep -v '^warning' | sed "s|$f:[0-9]*:[0-9]*: ||"
rc=${PIPESTATUS[0]}
rm -rf "$T"
exit "$rc"
