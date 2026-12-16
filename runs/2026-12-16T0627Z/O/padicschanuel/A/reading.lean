import Mathlib

/-!
# Blind reading A: the full p-adic Schanuel theorem (Theorem A, `thm:main`)

Source: `sources/excerpts.tex` (main.tex lines 201-299).  Every notion below is written here from the
excerpt and from the standard meaning of the words; only general Mathlib notions are used
(`ℂ_[p]`, `tsum`, `Submodule.span`, `Module.finrank`, `IntermediateField.adjoin`, `Algebra.trdeg`,
`KaehlerDifferential.D`, `AlgebraicIndependent`).
-/

namespace ReaderPSchA

open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-! ## ℂ_p and its norm

`ℂ_[p]` (`PadicComplex p`) is Mathlib's completion of an algebraic closure of `ℚ_[p]`, exactly the
source's `\Cp`.  Its norm extends the `p`-adic norm of `ℚ_[p]` and has `‖p‖ = p⁻¹` (checked below),
so with `v_p(p) = 1` we have `‖z‖ = p ^ (-v_p(z))` (and `‖0‖ = 0`, `v_p(0) = ∞`). -/

/-- Normalization check: `‖(p : ℂ_[p])‖ = p⁻¹`, i.e. Mathlib's norm is `p ^ (-v_p)` with `v_p(p)=1`. -/
theorem norm_p_check : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
  have := PadicComplex.norm_extends' p (p : ℚ_[p])
  rw [Padic.norm_p] at this
  simpa using this

/-- `D_p = {z ∈ ℂ_p : v_p(z) > 1/(p-1)}`.  Since `‖z‖ = p ^ (-v_p z)` and `t ↦ p ^ (-t)` is strictly
decreasing (`p > 1`), `v_p z > 1/(p-1)` iff `‖z‖ < p ^ (-1/(p-1))`.  (For `p = 2`: `‖z‖ < 1/2`,
i.e. `v_2(z) > 1`, as the excerpt remarks.) -/
def Dp : Set ℂ_[p] := {z | ‖z‖ < (p : ℝ) ^ (-(1 : ℝ) / ((p : ℝ) - 1))}

/-- Sanity check: `0 ∈ D_p` (so `D_p` is the open disc around `0`, not the complement). -/
theorem zero_mem_Dp : (0 : ℂ_[p]) ∈ Dp p := by
  show ‖(0 : ℂ_[p])‖ < _
  rw [norm_zero]
  have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  positivity

/-! ## exp_p -/

/-- `E(z) = exp_p(z) = ∑_{j ≥ 0} z^j / j!`, written literally as the series (`tsum`).
On `D_p` the terms tend to `0` (`v_p(z^j/j!) ≥ j(v_p z − 1/(p−1)) → ∞`, Legendre), and in the complete
nonarchimedean field `ℂ_[p]` this makes the family summable, so `expP p z` IS the series value there.
Off `D_p` the terms do not tend to `0` (on the boundary `v_p(z^j/j!) = s_p(j)/(p−1)` stays bounded),
so the family is not summable and Mathlib's `tsum` returns the junk value `0`.  The claims below
only ever evaluate `expP` at points `z i` with `z i ∈ D_p` (hypothesis `hz`), so the junk value is
never used. -/
noncomputable def expP (z : ℂ_[p]) : ℂ_[p] := ∑' j : ℕ, ((j ! : ℂ_[p]))⁻¹ * z ^ j

/-! ## rational rank, the field ℚ(z, Ez), the universal derivation -/

/-- `r(z) = dim_ℚ ⟨z_1, …, z_n⟩_ℚ`, the rational rank.  The span of `n` vectors is finite
dimensional, so `Module.finrank` is the true dimension (no junk `0`). -/
noncomputable def ratRank {n : ℕ} (z : Fin n → ℂ_[p]) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The field `ℚ(z, Ez) = ℚ(z_1, …, z_n, E(z_1), …, E(z_n)) ⊆ ℂ_p`. -/
noncomputable def fieldZEz {n : ℕ} (z : Fin n → ℂ_[p]) : IntermediateField ℚ ℂ_[p] :=
  IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i => expP p (z i)))

/-- The universal derivation `d : ℂ_p → Ω¹_{ℂ_p/ℚ}` of `ℂ_p` over `ℚ` (Kähler differentials,
a `ℂ_[p]`-module). -/
noncomputable abbrev d : Derivation ℚ ℂ_[p] Ω[ℂ_[p]⁄ℚ] := KaehlerDifferential.D ℚ ℂ_[p]

/-- `ω(u) = dE(u)/E(u) − du`, the division being multiplication by `E(u)⁻¹` in the
`ℂ_[p]`-module `Ω[ℂ_[p]⁄ℚ]`.  For `u ∈ D_p`, `E(u) ∈ 1 + D_p` (`‖E(u) − 1‖ = ‖u‖ < 1`), so `E(u) ≠ 0`
and `E(u)⁻¹` is the honest inverse. -/
noncomputable def omega (u : ℂ_[p]) : Ω[ℂ_[p]⁄ℚ] :=
  (expP p u)⁻¹ • d p (expP p u) - d p u

/-! ## The claims -/

/-- Theorem A, first display: for every prime `p` and every `z ∈ D_p^n`,
`trdeg_ℚ ℚ(z, Ez) ≥ r(z)`. -/
theorem reading_trdeg (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])
    (hz : ∀ i, z i ∈ Dp p) :
    ((ratRank p z : ℕ) : Cardinal) ≤ Algebra.trdeg ℚ (fieldZEz p z) := sorry

/-- Theorem A, second display: with `d` the universal derivation of `ℂ_p` over `ℚ` and
`ω(u) = dE(u)/E(u) − du`, `dim_{ℂ_p} ⟨ω(z_1), …, ω(z_n)⟩_{ℂ_p} = r(z)`. -/
theorem reading_rank (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])
    (hz : ∀ i, z i ∈ Dp p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range (fun i => omega p (z i))))
      = ratRank p z := sorry

/-- "At the other extreme" (p-adic Lindemann–Weierstrass): if the `z_i ∈ D_p` are algebraic
(over `ℚ`) and linearly independent over `ℚ`, then `E(z_1), …, E(z_n)` are algebraically
independent over `ℚ`. -/
theorem reading_lindemann (p : ℕ) [Fact p.Prime] (n : ℕ) (z : Fin n → ℂ_[p])
    (hz : ∀ i, z i ∈ Dp p) (halg : ∀ i, IsAlgebraic ℚ (z i)) (hind : LinearIndependent ℚ z) :
    AlgebraicIndependent ℚ (fun i => expP p (z i)) := sorry

end ReaderPSchA

/-
## Choices, justifications, ambiguities (reader A)

1. ℂ_p.  `ℂ_[p]` = completion of an algebraic closure of `ℚ_[p]` (Mathlib `PadicComplex`), matching
   "the completion of an algebraic closure of ℚ_p".  "Every prime p": explicit `(p : ℕ)` with
   `[Fact p.Prime]` (required by `ℂ_[p]`).

2. Norm normalization / D_p.  `norm_p_check` proves `‖p‖ = p⁻¹`, so `‖z‖ = p^(-v_p z)` with
   `v_p(p) = 1` (the source's normalization).  `v_p(z) > 1/(p-1)` ⇔ `‖z‖ < p^(-1/(p-1))`; strict
   inequality kept (open disc).  Real power `(p:ℝ) ^ (-(1:ℝ)/((p:ℝ)-1))`; for p = 2 this is `1/2`,
   consistent with "the disk at 2 is given by v_2(z) > 1".  Could not make the claims easier: a
   smaller disc would weaken them, but this is exactly the stated disc.

3. exp_p.  Defined by hand as the literal series `∑' j, (j!)⁻¹ * z^j` (rather than
   `NormedSpace.exp`, which is the same series sum `(expSeries ℚ _).sum`; either would do).  On
   `D_p` the series is summable, so the value is the series.  Off `D_p` it is not summable and
   `tsum` gives `0`; every claim has hypothesis `hz : ∀ i, z i ∈ Dp p` and evaluates `expP` only at
   the `z i`, so the junk value is never reached.  It cannot make the claims easier: on the inputs
   used the function is the genuine exponential.  (Note: `ω` is only ever applied to `z i` too.)

4. r(z).  `Module.finrank ℚ (Submodule.span ℚ (Set.range z))`, a natural number; the span is
   finitely generated so finrank is the true dimension.  The ℚ-algebra structure on `ℂ_[p]` is the
   canonical one (`Algebra ℚ K` is a subsingleton for a char-0 field, so no diamond).  Using
   `Set.range z` (a set) rather than the family is harmless: the span of a family is the span of its
   range, so repeated entries do not change r(z) — matching "dim of the ℚ-span".

5. ℚ(z, Ez) and trdeg.  `IntermediateField.adjoin ℚ (range z ∪ range (E ∘ z))` inside `ℂ_[p]`;
   `Algebra.trdeg ℚ K` is a `Cardinal` (sup of cardinalities of algebraically independent sets).
   The claim compares `(r(z) : Cardinal) ≤ trdeg`.  Since K is generated by 2n elements, its trdeg
   is finite (≤ 2n), so this is equivalent to the natural-number comparison
   `r(z) ≤ (trdeg).toNat`; the cardinal form avoids the `toNat`-of-infinite junk (which can't occur
   here anyway).  Computing trdeg of the subfield K (rather than of the subalgebra or of ℂ_p) is
   the source's meaning; trdeg of ℚ[z,Ez] would be the same.

6. Universal derivation.  `KaehlerDifferential.D ℚ ℂ_[p] : Derivation ℚ ℂ_[p] Ω[ℂ_[p]⁄ℚ]`, the
   universal ℚ-derivation of ℂ_p (purely algebraic Kähler differentials, no continuity/completion:
   the excerpt stresses "There is no continuity requirement", so the algebraic module is meant;
   the continuous/completed differentials of ℂ_p over ℚ would be different — essentially zero — and
   would make the rank claim false/trivial).  Any universal derivation is isomorphic to this one by
   the universal property, and an isomorphism of ℂ_p-modules preserves span dimensions.

7. Division by E(u).  `(E u)⁻¹ • d(E u)`.  For u ∈ D_p, `E(u) ∈ 1 + D_p`, hence nonzero, so `⁻¹` is
   a true inverse (field `⁻¹ 0 = 0` never triggered for the inputs used).  Sign: ω = dE/E − du as
   in the excerpt (the excerpt notes negation does not change rank, so the sign is immaterial).

8. "dimension" of a span.  `Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (range (ω ∘ z)))`; the span
   of n vectors is finite dimensional, so finrank is the real dimension (no junk 0 from infinite
   dimension); it is compared as a natural number with r(z).

9. Lindemann paragraph.  "Algebraic" for z_i ∈ ℂ_p means algebraic over ℚ (the whole theorem is
   about transcendence degree over ℚ, and "the lower bound n entirely on the transcendence degree of the
   E(z_i)" — i.e. trdeg_ℚ ℚ(z,Ez) = trdeg_ℚ ℚ(Ez) when the z_i are algebraic over ℚ).  The
   conclusion is algebraic independence over ℚ (equivalently over the algebraic closure of ℚ in
   ℂ_p, since ℚ(z, Ez) is algebraic over ℚ(Ez)): with n generators E(z_i) of a field of trdeg ≥ n
   over ℚ they must be ℚ-algebraically independent.  It is NOT over ℚ_p: e.g. z_1 = p ∈ ℚ (p odd)
   gives E(p) ∈ ℚ_p, algebraic over ℚ_p, so independence over ℚ_p is false; the theorem's base
   field is ℚ throughout.  "Rationally independent" = `LinearIndependent ℚ z` (so r(z) = n; in
   particular the z_i are pairwise distinct and nonzero).

10. Left open / ambiguities.
   * The tuple length n: any n ≥ 0 (n = 0 trivial).  Inputs indexed by `Fin n`.
   * The excerpt does not say whether z ∈ D_p^n is a family (with repetitions) or a set; family
     chosen, with r(z) and the span depending only on the range.
   * The "Complete fields" paragraph (other base fields F, the r(z)+1 bound) is out of scope.
   * Whether `D_p` should be open or closed is fixed by the strict ">" in the source (open).
-/
