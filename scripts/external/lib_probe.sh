#!/usr/bin/env bash
# Read an outside library's declarations (signatures and definitions) from its BUILD, with no source clone
# (run 2026-12-18T0227Z, annex LIV).
#
#   PIN=<pin env from pin_env.sh> ART=<fetch_build.sh dest> scripts/external/lib_probe.sh '<Mod> [<Mod> ...]' \
#       [-s '<substring> ...'] [-p '<Name> ...']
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
SUBS=""; PRINTS=""
while [ $# -gt 0 ]; do
  case "$1" in -s) SUBS=$2; shift 2 ;; -p) PRINTS=$2; shift 2 ;; *) echo "unknown argument $1"; exit 2 ;; esac
done
export PATH="$HOME/.elan/bin:$PATH"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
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
  if [ -n "$SUBS" ]; then printf '#lib_probe_sub "%s"' "$root"; for s in $SUBS; do printf ' "%s"' "$s"; done; echo; fi
  for p in $PRINTS; do echo "#print $p"; done
} > "$f"
LEAN_PATH="$LP:$ART/lib/lean" "$LEAN" "$f" 2>&1 | grep -v '^warning' | sed "s|$f:[0-9]*:[0-9]*: ||"
rc=${PIPESTATUS[0]}
rm -rf "$T"
exit "$rc"
