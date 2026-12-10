VERDICT: no defect found

# Hostile referee, A2 `vp-vnp` (anthropics/zeta-23-lean @ 6bb031d7e), run 2026-12-10T1428Z

Claim under test: with only the standard axioms, the frozen theorems prove VP ≠ VNP over every field, plus
superpolynomial circuit lower bounds for PERM (char ≠ 2) and HC (every char), also for approximating circuits.
Sources: local files only (project at /home/claude/zeta/vp-vnp, `git rev-parse HEAD` = 6bb031d7e…; CI log
/tmp/claude-0/vp.log; scripts/external/). No web, no reviews. Nothing was committed.
Sanity file: runs/2026-12-10T1428Z/A2/Sanity.lean (compiles, no sorry, local Lean 4.34.1 / Mathlib d13f23b).

## Attack 1: what Statement.lean means (all 98 lines read)

- `Computes f s` (Statement.lean:23-27): a function `l : ℕ → MvPolynomial V R`. Each entry `k < s` is `X v`, `C a`
  for any `a : R`, or `l i + l j` / `l i * l j` with `i, j < k` (possibly `i = j`). And `f = l k` for some `k < s`.
  This is the standard general arithmetic circuit:
  - fan-in 2;
  - unrestricted reuse, so it is a circuit, not a formula;
  - every field constant is allowed;
  - size counts the inputs.
  Subtraction is multiplication by `C (-1)`. `f` is equality in `MvPolynomial`, so this is formal polynomial
  identity, not equality as functions. Small finite fields therefore do not degenerate it.
  Checked in Sanity.lean (2), (3):
  - one variable has a 1-gate circuit;
  - nothing has a 0-gate circuit;
  - `perm F 2 = x00·x11 + x10·x01` exactly, with a 7-gate circuit.
- `perm` (:30-31) is `∑_σ ∏_i X(σ i, i)`. This is the transpose of the paper's `x_{i,σ(i)}` and is the same
  polynomial (reindex by σ⁻¹; the closure proves it, per validation/EXTERNAL_A.md:15).
  `hc` (:35-36) sums `∏ X(i, σ i)` over the σ with `σ.IsCycleOn Set.univ`, that is, permutations with one cycle
  through all points. This is standard.
  Non-degeneracy: Sanity (5) proves `¬ Beyond c m 1` for c ≥ 0, m ≥ 1, and the zero polynomial has a 1-gate
  circuit. So the proved theorem itself forces `hc F m ≠ 0` (and `perm F m ≠ 0` for p ≠ 2) for m ≥ m₀.
  A vacuous filter or a zero polynomial could not have passed.
- `Beyond c m s` (:39) is `(m:ℝ)^(c * (logb 2 m)^(1/3:ℝ)) < s`.
  - Parse checked by `Iff.rfl` in Sanity (1): the exponent is real 1/3, not ℕ-division 0, and it applies to
    `logb 2 m`.
  - It is superpolynomial: `Paper.exists_beyond_poly` (Paper/Fields.lean:113) proves that it eventually exceeds
    every `m^C + C`. That lemma is kernel-checked, because it is used in the proof of `separation`.
  - The quantifier is `∃ c > 0, ∀ p, ∃ m₀ (depending on p only), ∀ F of char p, ∀ m ≥ m₀`. This is not
    "s > c·m".
- `MainTheorem` (:44-46) and `MainTheoremApprox` (:58-60): the field universe `u` is arbitrary (the frozen theorems
  are `.{u}`). p is not prime and not 0 ⇒ no field has `CharP F p`, so that case is vacuous; Solution.lean:31
  handles it.
  PERM is excluded only for p = 2. This is necessary, since perm = det there, and det has polynomial-size circuits.
- `Approximates` (:53-55): a circuit over `LaurentSeries F` with arbitrary Laurent-series constants. Its output's
  coefficients have no negative ε-powers, and their ε⁰ part is f.
  - This model is at least as generous as standard border complexity, which uses constants in F(ε) ⊂ F((ε)) and
    g ∈ F[ε][x] ⊂ F[[ε]][x]. So the lower bound is, if anything, stronger.
  - The paper itself proves the equivalent coefficientwise form (`Paper.def_approx`, Paper/Approximate.lean:26).
- `VP` (:76-78) bounds the number of variables, the totalDegree and the circuit size, all by `n^a + a`. This is
  standard p-families. Non-vacuity: Sanity (4) puts `n ↦ x₀` in VP.
- `VNP` (:87-90) is Valiant's definition: `f n = ∑_{e∈{0,1}^{r n}} g n (x, e)` with `g` in VP.
  - `r` is not bounded in the text, but `card (vars n ⊕ Fin (r n)) ≤ n^a + a` bounds it polynomially.
  - The degree of `f` is bounded through `g`, since substituting constants does not raise the degree.
  - `VP ⊆ VNP` is proved (`Paper.vp_subset_vnp`, Paper/Rate.lean:491).
  - HC ∈ VNP over every field is proved (`Paper.hc_mem_VNP`, Fields.lean:131).
- `Separation` (:93) is `VP F ⊂ VNP F`, that is ⊆ ∧ ¬⊇, for every field in every universe.
  `SeparationClosure` (:96) is `¬ VNP F ⊆ VPBar F`. `VPBar` (:81-83) is VP with `Approximates`.
- `Family.vars : ℕ → Type` (universe 0) is harmless: every finite variable set is equivalent to some `Fin k`.
- I found no quirk that makes any frozen statement easier than its standard meaning.
- Observation (not a defect): the proof's constant is `c = 1/1600²` (Fields.lean:87). Sanity (6) proves that for
  log₂ m ≤ 64, any circuit with more than m² gates already meets the bound. By the same computation this holds up
  to log₂ m ≈ (2·1600²)³ ≈ 1.3·10²⁰.
  - So the theorem says nothing beyond the trivial count of input gates for any m < 2^(10²⁰).
  - Its content is purely asymptotic. That is enough for VP ≠ VNP, but it is no concrete size bound.
  - m₀ is not explicit.

## Attack 2: the checks and the coverage

- How the comparison works (compare_decls.lean, the vp.log lines "compared 5 reachable challenge declarations:
  0 differences" / "COMPARE OK"):
  - It compares only the constants declared in Challenge.lean, which are the 5 theorem types.
  - Statement.* definitions are not compared. Challenge and Solution import the same Statement module, so
    `MainTheorem` etc. are by construction the same constants.
  - The definitions are therefore covered only by a human reading of Statement.lean (Attack 1). The README says
    the same at line 15: no machine checks that this file says what is claimed.
  - The paper prints Statement.lean (paper.pdf §3, pdftotext lines ~596-690), and it matches the repo file.
- Axioms: vp.log shows `[propext, Classical.choice, Quot.sound]` for all 5. That line came from `collectAxioms`.
  - Running the program's own compare at the pin needs compare_decls.lean at commit b56b0eed or later. That version
    prints "axioms by direct walk" lines, and those lines are absent here.
  - `collectAxioms` reads per-module lists written by the outside build. In this job that build was restored from
    run 48555018190's artifact, not rebuilt from scratch (vp.log "resumed from run 48555018190: 322 oleans").
  - The independent axiom guard is nanoda (replay.sh:465-468). It ran with `permitted_axioms` = the 3 standard
    ones and `unpermitted_axiom_hard_error: true` over the export of the 5 targets and all their dependencies.
    Result: "Checked 63236 declarations with no typechecker errors … nanoda: OK".
  - That run also logged 1 pretty-printer error, "Unable to print axioms". This means nanoda's own axiom list was
    not printed. UNVERIFIED whether this is fully benign; the hard-error setting should have rejected any other
    axiom.
- Lean kernel replay: leanchecker 4/4 is not in vp.log (LC_SKIP=1). Its only evidence is the program's records
  (validation/external_replays.txt:381, EXTERNAL_A.md:15). UNVERIFIED by me.
- Source scan of all 324 .lean files (72,932 lines):
  - none of the following: `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, `native_decide`/`ofReduceBool`,
    `run_cmd`, `elab`/`macro`/`syntax`, `import Lean`, `debug.*`/`trust` options, Lean `module` files;
  - `sorry` appears only in Challenge.lean.
  - The scanner's "instance attribute change 1" is `attribute [-instance] Subtype.instBEq` (Nc/Tower/Tower.lean:19).
    The "custom syntax 1" hit was not identified (UNVERIFIED). Neither can bypass the kernel.
- Frozen vs headline:
  - Abstract, PERM over ℝ: `permanent_over_real`.
  - Abstract and Thm 1.1, PERM in every char ≠ 2 and HC in every char: `mainTheorem`.
  - Cor 1.2 (VP ⊊ VNP over every field): `separation`.
  - Thm 1.4 (approximate bound and VNP ⊄ VP-bar): `mainTheoremApprox`, `separationClosure`.
  - **No frozen theorem**: the consequence for determinantal complexity in §1.2 / Remark N.6 (PERM not
    approximated by determinants of size m^{c(log m)^{1/3}}; Mulmuley–Sohoni). The paper itself says this is not
    formalized (paper.pdf §3, Remark N.6).
  - Also unfrozen (each has a Lean theorem but is not in comparator.json): PERM ∈ VNP, HC ∈ VNP, the internal
    theorems (L.1, the flat/contracting rates), and Cor `cor_classes` (VP ℝ ⊊ VNP ℝ, which `separation` implies).

## Attack 3: the Solution.lean route, two levels (no hypothesis in disguise found)

- None of the five frozen theorems has a binder or an instance argument. Their types are the closed propositions
  `MainTheorem.{u}`, …, so an instance hypothesis cannot be smuggled in.
- The only `class` in the project is `Cat.CN` (Nc/Cat/Core.lean:22), a Prop class: complete space with the CN
  midpoint inequality. It is used only as an instance argument of lemmas. Its instances are built by proved
  theorems (Toolkit.lean:327-339, Curvature.lean:168). There is no `instance` declaration of an unproved Prop class.
- Level 1 (Solution.lean), in plain words:
  - `mainTheorem` (:26-31) is `Paper.thm_allfields`, plus the remark that p not 0 and not prime admits no field.
  - `mainTheoremApprox` (:39-44) is the first half of `Paper.thm_approx`, the same way.
  - `separation` (:34-36) and `separationClosure` (:47-48) are `Paper.cor_allclasses` / the second half of
    `thm_approx`. The Statement and Nc class definitions are matched by definitional unfolding (`toNc`/`ofNc`,
    the same fields, `Nc.Computes` = `Statement.Computes` via `IsStep`). This is kernel-checked.
  - `permanent_over_real` (:51-53) is `Paper.thm_main` verbatim.
- Level 2 (Paper/Fields.lean:83-111, Approximate.lean:268-305, Rate.lean:529), in plain words.
  1. Fix c = 1/1600².
  2. For char p, take K = the algebraic closure of ℚ or of ZMod p (`exists_closed`).
  3. `thm_alt K`: K is Flat or Contracting. This is proved by excluded middle plus `thm_alt_euclidean`
     (Alternative.lean:857, 921). It is a theorem, not an assumption.
  4. In each case: in the flat case, `thm_flat_rate` / `flat_rate_hc` gives circuits for PERM/HC over K more than
     2^((log m)^{4/3}/1600²) gates. In the contracting case, `thm_contracting` gives 2^(c(log m)²/log log m), and
     `thm_allfields_exceeds` shows that this eventually dominates the flat-case bound.
  5. `lem_transfer` (Transfer.lean:21): an S-gate circuit over any field F of char p for an integer polynomial
     gives an S-gate circuit over K.
  6. `beyond_of_rate` rewrites 2^((log m)^{4/3}/1600²) as m^{c(log m)^{1/3}}.
  7. Separation: HC ∈ VNP (`hc_mem_VNP`), and the bound beats every polynomial (`exists_beyond_poly`).
- The mathematical depth sits in `thm_flat_rate` and `thm_contracting` (Sections A–K, about 72k lines). I did not
  audit those internals. Under the claim's standard, their correctness is exactly what the kernel checks certify.

## Residual risk (not a defect)

- The result rests on kernel soundness. Evidence:
  - nanoda accepted the full dependency export of the 5 targets (vp.log);
  - the Lean kernel replay (leanchecker 4/4) is recorded but not seen by me;
  - no human or independent proof-reading of Sections A–K.
- The oleans were reused from an earlier artifact of the program's own CI. The replay's `lake build` would rebuild
  on a trace mismatch, and nanoda checks the exported terms, not the source.
- My Lean checks ran on Mathlib d13f23b, not the pin. Name differences: `MvPolynomial.coeff d p` at 0df444a is
  `p.coeff d` locally (MvPolynomial is an `AddMonoidAlgebra` abbrev there). Everything else was used verbatim.
