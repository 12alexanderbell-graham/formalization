# Writer brief: Chen's concatenation for the frozen iterated-integral recursion (run 2026-12-16T1227Z)

Context: `PLAN_BC.md` step 4. File `runs/2026-12-16T1227Z/O/curveperiods/closure/Chen.lean`, `import Mathlib` only,
`namespace TargetO.CurveChen`, standard axioms, no `sorry`. Check with `/home/claude/w9/check.sh <abs path>`.

Generic recursion with a base point (the frozen `iteratedIntegral` is the case a = 0, φ = the letter integrands):

    noncomputable def J (a : ℝ) : List (ℝ → ℂ) → ℝ → ℂ
      | [], _ => 1
      | φ :: l, t => ∫ s in a..t, φ s * J a l s

Targets (hypotheses: every φ in the word continuous on [a, c], or `IntervalIntegrable` on the relevant intervals,
whichever makes the proofs go; say which):
1. `J_concat`: for a ≤ b ≤ c,
   `J a w c = ∑ over splittings w = u ++ v of J b u c * J a v b`
   (write the sum over `Finset.range (w.length + 1)` with `u = w.take k`, `v = w.drop k`, or by recursion on w).
   Proof idea: induction on w; `J a (φ :: l) c = J a (φ :: l) b + ∫ s in b..c, φ s * J a l s`
   (`intervalIntegral.integral_add_adjacent_intervals`), expand `J a l s` for s ∈ [b, c] by the induction
   hypothesis (it holds for every c ≥ b), and recognise `∫ s in b..c, φ s * J b u s` as `J b (φ :: u) c`.
2. `J_affine`: for a < b and the affine map r(s) = a + (b − a) s, if φ_i(s) = (b − a) ψ_i(r(s)) ... — state the
   change of variables so that the iterated integral over [a, b] of ψ equals the iterated integral over [0, 1] of
   s ↦ (b − a) ψ(r s) (this is how a sub-path, reparametrized to [0,1], has the same iterated integrals; Mathlib:
   `intervalIntegral.integral_comp_mul_add` / `integral_comp_add_mul`, `smul_integral_comp_mul_add`).
3. `J_mono`: if the letters are continuous (or just integrable), J a w is continuous in t (needed by 1's induction for
   integrability of products): `intervalIntegral.continuousOn_primitive_interval` or
   `continuous_primitive`.
If a target is false as stated, fix the statement minimally and say so. Hard limit about 35 minutes; if unfinished,
leave proved lemmas complete and any remaining gap as named `sorry` lemmas, and report precisely.
