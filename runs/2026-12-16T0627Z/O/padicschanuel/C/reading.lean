import Mathlib

/-!
Blind reading C of the p-adic Schanuel excerpt (Theorem A, `thm:main`, and the
"At the other extreme" paragraph). Only the brief and `sources/excerpts.tex` were read,
plus Mathlib source for general names.

Conventions and choices (see the comment block at the end for the full list):
* `ℂ_[p]` is Mathlib's `PadicComplex p`, the completion of an algebraic closure of `ℚ_[p]`.
  Mathlib's norm satisfies `‖(p : ℂ_[p])‖ = p⁻¹` (`PadicComplex.valuation_p` gives the
  valuation `1/p`), so `‖z‖ = p^(-v_p z)` with `v_p(p) = 1`, as the source normalizes.
* `D_p = {z | v_p z > 1/(p-1)}` is written as `‖z‖ < p^(-1/(p-1))`.
* `expP p z` is the series `∑_{j≥0} z^j / j!` (a `tsum` in `ℂ_[p]`).
* `r(z) = Module.finrank ℚ (Submodule.span ℚ (Set.range z))`.
* `ℚ(z, Ez)` is `IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Ez))` inside `ℂ_[p]`,
  and its transcendence degree is `Algebra.trdeg ℚ _ : Cardinal`.
* The universal derivation is `KaehlerDifferential.D ℚ ℂ_[p] : Derivation ℚ ℂ_[p] Ω[ℂ_[p]⁄ℚ]`.
-/

namespace ReaderPSchC

/-- The disk `D_p = {z ∈ ℂ_[p] : v_p(z) > 1/(p-1)}`, with `v_p(p) = 1`. Since Mathlib's norm
satisfies `‖z‖ = p^(-v_p z)`, the condition is `‖z‖ < p^(-1/(p-1))`. -/
def Dp (p : ℕ) [Fact p.Prime] : Set ℂ_[p] :=
  {z | ‖z‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))}

/-- The `p`-adic exponential as the power series `∑_{j ≥ 0} z^j / j!`. On `D_p` the series
converges and this `tsum` is the series sum. Off `D_p` the `tsum` is whatever Lean assigns to
non-summable families (0); the claims below quantify only over `D_p`, so this value is unused. -/
noncomputable def expP (p : ℕ) [Fact p.Prime] (z : ℂ_[p]) : ℂ_[p] :=
  ∑' j : ℕ, z ^ j / (j.factorial : ℂ_[p])

/-- The rational rank `r(z) = dim_ℚ ⟨z_1, …, z_n⟩_ℚ`, a natural number. -/
noncomputable def rrank (p : ℕ) [Fact p.Prime] {n : ℕ} (z : Fin n → ℂ_[p]) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The field `ℚ(z, Ez)` inside `ℂ_[p]`. -/
noncomputable def fieldZEz (p : ℕ) [Fact p.Prime] {n : ℕ} (z : Fin n → ℂ_[p]) : IntermediateField ℚ ℂ_[p] :=
  IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i => expP p (z i)))

/-- The form `ω(u) = dE(u)/E(u) − du` in the Kähler differentials of `ℂ_[p]` over `ℚ`.
The division by `E(u)` is `(E u)⁻¹ •`; `E(u) ≠ 0` on `D_p`, so there it is honest division. -/
noncomputable def omegaForm (p : ℕ) [Fact p.Prime] (u : ℂ_[p]) : Ω[ℂ_[p]⁄ℚ] :=
  (expP p u)⁻¹ • KaehlerDifferential.D ℚ ℂ_[p] (expP p u) - KaehlerDifferential.D ℚ ℂ_[p] u

/-- Theorem A, first display: `trdeg_ℚ ℚ(z, Ez) ≥ r(z)` for `z ∈ D_p^n`. -/
theorem reading_trdeg :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]), (∀ i, z i ∈ Dp p) →
      (rrank p z : Cardinal) ≤ Algebra.trdeg ℚ (fieldZEz p z) := by
  sorry

/-- Theorem A, second display: the `ℂ_[p]`-dimension of the span of `ω(z_1), …, ω(z_n)` equals
`r(z)`. -/
theorem reading_rank :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]), (∀ i, z i ∈ Dp p) →
      Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i => omegaForm p (z i)))
        = rrank p z := by
  sorry

/-- "At the other extreme": algebraic, rationally independent inputs in `D_p` have algebraically
independent exponentials, over `ℚ`. -/
theorem reading_lindemann :
    ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p]), (∀ i, z i ∈ Dp p) →
      (∀ i, IsAlgebraic ℚ (z i)) → LinearIndependent ℚ z →
      AlgebraicIndependent ℚ (fun i => expP p (z i)) := by
  sorry

end ReaderPSchC

/-!
## Comment block: ambiguities and choices

1. Norm and `D_p`. Mathlib's `ℂ_[p]` is `UniformSpace.Completion (PadicAlgCl p)` with norm extending
   that of `ℚ_[p]`; `PadicComplex.valuation_p` gives `v(p) = 1/p`, so `‖p‖ = p⁻¹`, i.e. `‖z‖ = p^(-v_p z)`.
   Then `v_p z > 1/(p-1)` iff `‖z‖ < p^(-1/(p-1))`. Choice of `ℝ`-rpow for the bound. Could this make
   the claim easier? Only if the normalization were off by a power; it is not, as checked above.
   The source states `v_p(p)=1` explicitly, and `ℂ_[p]` has `v_p` normalized as such.

2. `expP`. Defined as an unconditional `tsum`. On `D_p` the terms `z^j/j!` tend to 0 (ultrametric,
   `v_p(z^j/j!) ≥ j/(p-1) − v_p(j!)` grows), so the family is summable and the tsum equals the series
   (the convergence on `D_p` is a fact, not used as a hypothesis here). Off `D_p` the value is whatever
   the tsum gives (0 when not summable). Claims never evaluate it off `D_p`: `reading_trdeg`, `reading_rank`
   and `reading_lindemann` all restrict `z i ∈ Dp p`, and `omegaForm` and `fieldZEz` only evaluate `expP` at
   the tuple entries. So the off-disk value cannot make a claim easier. (Note: `expP p (z i)` is only
   well-behaved on `D_p`; the source says `E = exp_p` on `D_p`.) The source also says `exp_p` maps `D_p`
   isometrically onto `1+D_p`, which I did not encode; it is not needed by the three statements.

3. `r(z)`. `Module.finrank ℚ (Submodule.span ℚ (Set.range z))`, a natural number. For a finite tuple
   the span is finite-dimensional, so `finrank` is the true dimension, not the 0-convention for infinite
   dimension. `Set.range z` vs. the tuple's index set: duplicates collapse, which is the intended
   rational rank (`⟨z_1,…,z_n⟩_ℚ` as a subspace).

4. `ℚ(z, Ez)` and trdeg. `IntermediateField.adjoin ℚ (Set.range z ∪ Set.range Ez)` inside `ℂ_[p]`.
   `Algebra.trdeg ℚ ↥K : Cardinal` (Mathlib `Algebra.trdeg`). The source's trdeg is a natural number for
   finite tuples. The comparison is the same: the RHS is a finite cardinal ≤ n + n, and `(rrank : Cardinal)`
   is compared in `Cardinal`, so `≤` in `Cardinal` is the same as `≤` of naturals when the trdeg is finite.
   Here trdeg is at most the number of generators, so it is finite; the cardinal comparison
   therefore agrees with the natural-number one. (A weaker formulation could hide infinite trdeg, but
   that is not possible here.)

5. Universal derivation. `KaehlerDifferential.D ℚ ℂ_[p] : Derivation ℚ ℂ_[p] Ω[ℂ_[p]⁄ℚ]` is the universal
   ℚ-derivation, with `Ω[ℂ_[p]⁄ℚ]` a `ℂ_[p]`-module. This matches the source's "universal derivation of
   ℂ_p over ℚ". The span `⟨…⟩_{ℂ_p}` is over `ℂ_[p]` acting on Ω. The universal derivation is not
   ℂ_[p]-linear; the source's "d" is that map, so the form ω(u) lies in `Ω`.

6. Division by `E(u)`. `(expP p u)⁻¹ •`. In a field `x⁻¹` is defined everywhere (0⁻¹ = 0). We need
   `E(u) ≠ 0` for the division to be the intended one. On `D_p`, `E(u) ∈ 1+D_p` (source: "They lie in
   1+D_p"), so `E(u) ≠ 0`. This is not proven here, since `reading_rank` is stated for `z ∈ D_p^n`
   and the Lean `⁻¹` agrees with honest division whenever `E(u) ≠ 0`. A Lean-side reading
   that gave `E(u)⁻¹` as 0 at `E(u) = 0` would only matter off `D_p`, which is excluded by hypothesis.

7. `ω` sign. Source: `ω(u) = dE(u)/E(u) − du`. The brief and source agree; I used the same sign.

8. "dimension" of a span. `Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (fun i => ω (z i))))`,
   a natural number, as `r(z)` is. A finitely generated span is finite-dimensional here (n vectors),
   so finrank is the true dimension.

9. Lindemann. "Algebraically independent" over `ℚ` (the field `ℚ` of the trdeg claim). The source's
   "algebraically independent" is not given a base field; I chose `ℚ` for consistency: the full
   theorem's trdeg is over `ℚ`, and `ℚ(z)` algebraic over `ℚ` (with `IsAlgebraic ℚ (z i)`) gives
   `trdeg_ℚ ℚ(z, Ez) = trdeg_ℚ ℚ(Ez)`, so the ≥ n bound is exactly algebraic independence of the `E(z_i)`
   over `ℚ`. Over `ℚ̄` (an algebraic closure) would be stronger and the source does not claim it.
   (Algebraic independence over ℚ̄ implies it over ℚ, so the `ℚ` reading is the weaker one; the source
   gives the `ℚ` reading.) "Rationally independent": `LinearIndependent ℚ z`, as a family.
   Could `IsAlgebraic ℚ (z i)` and `LinearIndependent ℚ z` make the claim easier than the source? They
   are the source's stated hypotheses; no extra hypotheses are added.

10. Hypothesis `z i ∈ Dp p` in Lindemann. The source: "if the z_i ∈ D_p are algebraic and rationally
    independent". Included.

11. Left open by the source. The "Complete fields" paragraph (not in this round's scope) and the
    field `ℂ_p` as the algebraic closure of `ℚ_p` completed (the source says "completion of an algebraic
    closure of ℚ_p", matched by Mathlib's construction). The source's "Field derivations and the chain rule"
    paragraph is a remark, not a claim, and is not encoded.

12. Not checked: that `expP` converges on `D_p` in Mathlib (not needed for the statements, which only use
    `expP` as a definition); no proofs given (all `sorry`).
-/
