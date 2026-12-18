#!/usr/bin/env bash
# List the declarations of an outside library whose NAMES say the library proves less than a full claim
# (run 2026-12-18T0827Z, annex LIV).
#
#   PIN=<pin env from pin_env.sh> ART=<fetch_build.sh dest> scripts/external/lib_hedge_scan.sh '<Mod> [<Mod> ...]'
#   e.g. PIN=/home/claude/pin_oai ART=/home/claude/art/ts scripts/external/lib_hedge_scan.sh OAI.Probability.ThreeState.Main
#
# Why: O152's 16 readings stayed open for two weeks as "non-reconstruction is outside the challenge" (scope document
# 229). Run 2026-12-18T0627Z searched the library and found non-reconstruction theorems; run 0827Z found that the
# library's OWN names (`regular_threshold_in_proved_region`, `poisson_nonreconstruction_in_proved_region`) say it
# proves the manuscript's exact threshold only on a region, and that the manuscript's "in particular" case lies
# outside it (`runs/2026-12-18T0827Z/O/threestate/Gap.lean`). The library had said so in a name; nothing read names.
# A library also states what it cannot prove as a hypothesis bundle (`...Hypotheses`, `...Assumption`) or a
# conjecture (`...Conjecture`): a theorem of the library that takes one is conditional, whatever the manuscript says.
# This scan prints every declaration of the outside project (names starting with the first component of the first
# module) whose last name component contains a hedge word, case-insensitively, with its kind (thm/def/struct/...),
# and for theorems the number of hypotheses whose head constant is itself such a declaration (conditional theorems).
# For a theorem it also prints the head constant of its statement (`main_proved : MainClaim` is benign: the library
# proving a named claim outright). Read each hit against the family's manuscript and scope document: a hedge the scope document does not disclose is
# an undisclosed coverage gap (EXTERNAL_O rules); a disclosed one gives the exact residual to state in Lean.
# Within the solution's import closure only (the artifact holds nothing else): say so when it finds nothing.
set -uo pipefail
: "${PIN:?set PIN to a pin_env.sh project}"; : "${ART:?set ART to a fetch_build.sh directory}"
MODS=$1
WORDS=${HEDGE_WORDS:-"_proved proved_ hypothes assumption assuming conjectur cited provisional heuristic unproved axiom sorry"}
export PATH="$HOME/.elan/bin:$PATH"
LP=$(cd "$PIN" && lake env printenv LEAN_PATH)
TC=$(cat "$PIN/lean-toolchain"); LEAN="$HOME/.elan/toolchains/$(echo "$TC" | sed 's|/|--|; s|:|---|')/bin/lean"
root=$(echo "$MODS" | awk '{print $1}' | cut -d. -f1)
T=$(mktemp -d); f="$T/Hedge.lean"
{
for m in $MODS; do echo "import $m"; done
cat <<'EOF'
open Lean Elab Command Meta
def hedgeAux (s : String) : Bool :=
  ["_proof", "_simp", "match_", "eq_", "_eq_", "proof_", "_unary", "_sunfold", "_cstage", "_spec", "brecOn", "below",
   "casesOn", "recOn", "noConfusion", "_private", "_aux"].any (fun p => (s.splitOn p).length > 1)
elab "#hedge_scan " root:str ws:str* : command => do
  let env ← getEnv
  let words := ws.map (·.getString.toLower)
  let isHedge (n : Name) : Bool :=
    let last := (match n with | .str _ s => s | _ => "").toLower
    words.any (fun w => (last.splitOn w).length > 1)
  let mut hits : Array Name := #[]
  for (n, _) in env.constants.toList do
    if n.toString.startsWith root.getString && !hedgeAux n.toString && !n.isInternal && isHedge n then
      hits := hits.push n
  let hitSet : NameSet := hits.foldl (·.insert ·) {}
  for n in hits.qsort (·.toString < ·.toString) do
    let some ci := env.find? n | continue
    let kind := match ci with
      | .thmInfo _ => "thm" | .defnInfo _ => "def" | .axiomInfo _ => "AXIOM" | .opaqueInfo _ => "opaque"
      | .inductInfo _ => (if isStructure env n then "struct" else "inductive") | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec" | .quotInfo _ => "quot"
    -- for a theorem, its statement's head constant: `X_proved : X` with X a closed Prop is a benign "proved"
    let head : String := match ci with
      | .thmInfo t => match t.type.getAppFn.constName? with
        | some c => s!" : {c}{if t.type.hasLooseBVars || t.type.isForall then " (with hypotheses)" else ""}"
        | none => if t.type.isForall then " : ∀ …" else ""
      | _ => ""
    logInfo m!"HEDGE {kind} {n}{head}"
  -- conditional theorems: a hypothesis whose head constant is a hedge declaration
  for (n, ci) in env.constants.toList do
    if !(n.toString.startsWith root.getString) || hedgeAux n.toString || n.isInternal then continue
    let .thmInfo _ := ci | continue
    -- a field projection of a hedge structure (`PropagationStepHypotheses.L_pos`) is not a conditional result
    if hitSet.contains n.getPrefix then continue
    let c : Nat ← liftTermElabM <| forallTelescope ci.type fun xs _ => do
      let mut k : Nat := 0
      for x in xs do
        let t ← inferType x
        if (← isProp t) then
          if let some h := t.getAppFn.constName? then
            if hitSet.contains h then k := k + 1
      return k
    if c > 0 then logInfo m!"CONDITIONAL {n} ({toString c} hedge hypothesis/es)"
EOF
printf '#hedge_scan "%s"' "$root"; for w in $WORDS; do printf ' "%s"' "$w"; done; echo
} > "$f"
LEAN_PATH="$LP:$ART/lib/lean" "$LEAN" "$f" 2>&1 | grep -v '^warning' | sed "s|$f:[0-9]*:[0-9]*: ||; s|^info: ||" | grep -E "^(HEDGE|CONDITIONAL)|error" -A3 | sort -u
rc=${PIPESTATUS[0]}
rm -rf "$T"
exit "$rc"
