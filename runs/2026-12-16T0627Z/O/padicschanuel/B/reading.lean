import Mathlib

namespace ReaderPSchB

open scoped Nat

variable (p : ℕ) [Fact p.Prime]

/-- Disk of convergence D_p = {z : v_p(z) > 1/(p-1)}, v_p(p)=1.  In Mathlib `‖(p:ℚ_[p])‖ = p⁻¹`,
so `‖z‖ = p^(-v_p z)` and `v_p z > 1/(p-1)` iff `‖z‖ < p^(-1/(p-1))`. (z = 0 included: norm 0.) -/
def D : Set ℂ_[p] := {z | ‖z‖ < (p : ℝ) ^ (-(1 / ((p : ℝ) - 1)))}

/-- exp_p as the power series `∑ z^j / j!`, as an (unconditional) `tsum`. On D_p the series is
summable, so tsum is the sum; off D_p the terms do not tend to 0, the tsum is the junk value 0, which
the claims never use since all inputs are hypothesised in D_p. -/
noncomputable def E (z : ℂ_[p]) : ℂ_[p] := ∑' j : ℕ, z ^ j / (j ! : ℂ_[p])

/-- Rational rank r(z): dimension over ℚ of the ℚ-span of the z_i (a natural number). -/
noncomputable def r {n : ℕ} (z : Fin n → ℂ_[p]) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The field ℚ(z, Ez) inside ℂ_p. -/
noncomputable def fieldZE {n : ℕ} (z : Fin n → ℂ_[p]) : IntermediateField ℚ ℂ_[p] :=
  IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (fun i => E p (z i)))

/-- ω(u) = dE(u)/E(u) − du, with d the universal derivation of ℂ_p over ℚ, valued in the
ℂ_p-module Ω[ℂ_p⁄ℚ] of Kähler differentials. -/
noncomputable def omega (u : ℂ_[p]) : Ω[ℂ_[p]⁄ℚ] :=
  (E p u)⁻¹ • KaehlerDifferential.D ℚ ℂ_[p] (E p u) - KaehlerDifferential.D ℚ ℂ_[p] u

/-- Theorem A, first display. Transcendence degree as a cardinal; r(z) cast to a cardinal
(r(z) is finite, so this is the same as comparing as naturals when trdeg is finite). -/
theorem reading_trdeg (n : ℕ) (z : Fin n → ℂ_[p]) (hz : ∀ i, z i ∈ D p) :
    (r p z : Cardinal) ≤ Algebra.trdeg ℚ (fieldZE p z) := sorry

/-- Theorem A, second display. -/
theorem reading_rank (n : ℕ) (z : Fin n → ℂ_[p]) (hz : ∀ i, z i ∈ D p) :
    Module.finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i => omega p (z i))) = r p z := sorry

/-- Lindemann–Weierstrass remark: algebraic (over ℚ), ℚ-linearly independent z_i in D_p have
E(z_i) algebraically independent over ℚ. -/
theorem reading_lindemann (n : ℕ) (z : Fin n → ℂ_[p]) (hz : ∀ i, z i ∈ D p)
    (halg : ∀ i, IsAlgebraic ℚ (z i)) (hli : LinearIndependent ℚ z) :
    AlgebraicIndependent ℚ (fun i => E p (z i)) := sorry

end ReaderPSchB

/-
Ambiguities / choices.

* Norm: Mathlib `ℂ_[p]` has ‖p‖ = p⁻¹ (padicNormE.norm_p), so ‖z‖ = p^(-v_p z). Hence
  v_p z > 1/(p-1)  <=>  ‖z‖ < p^(-1/(p-1)). For p = 2 this is ‖z‖ < 1/2, i.e. v_2 > 1. Open disk, as source.
* exp: own tsum definition (not NormedSpace.exp, whose junk branch and ℚ-algebra choice add noise).
  Division by j! is in the field ℂ_p (char 0, so j! ≠ 0). tsum in a nonarchimedean complete field
  is summable iff terms -> 0; this holds on D_p (v(z^j/j!) >= j v(z) - j/(p-1)+ ... -> infinity), so the
  value agrees with the series. Off D_p the value is 0 junk (or a genuine sum on the boundary-free
  region, whatever); the theorems only use points of D_p via hypotheses hz, so it cannot make anything
  easier or harder. Source's "normalization log_p p = 0" concerns outside D_p, not read.
* E(u) ≠ 0 on D_p: E(u)E(-u)=1 (D_p closed under negation), or ‖E(u)-1‖<1 (isometry onto 1+D_p).
  In Lean ⁻¹ on a field is total; since E u ≠ 0 on D_p, no junk value arises in omega.
* r(z): finrank over ℚ of the ℚ-span of the range of z (repeated entries counted once, as a span).
  n = 0 gives 0.
* trdeg: Algebra.trdeg ℚ ↥(ℚ(z,Ez)) is a Cardinal. r(z) is a natural, cast to Cardinal.
  If the trdeg is finite (it is, ≤ 2n, as the field is finitely generated), same as the ℕ comparison.
  Cardinal form is the stronger-or-equal literal reading and not easier.
* Universal derivation: KaehlerDifferential.D ℚ ℂ_[p] : Derivation ℚ ℂ_[p] Ω[ℂ_[p]⁄ℚ]; Ω is a ℂ_p-module,
  universal among ℚ-derivations (ℚ-derivations = all additive ones killing ℚ, i.e. all derivations, no
  continuity). Equivalent to the abstract "universal derivation".
* dimension of span: Module.finrank ℂ_p of the span (a finite generated submodule, finite-dim).
  finrank of an infinite-dim module would be 0, but the span is finitely generated so no junk.
  Span taken inside Ω[ℂ_p/ℚ] (Submodule.span of the range in the ambient module), finrank of the subtype.
* Lindemann: field = ℚ. With z_i algebraic over ℚ, ℚ(z) is algebraic over ℚ, so trdeg_ℚ ℚ(z,Ez)
  = trdeg_ℚ ℚ(Ez) over ... ; independence over ℚ is equivalent to independence over ℚ-bar (z's field)
  and is the weakest-field statement of the same bound (n = trdeg of ℚ(z,Ez) = trdeg ℚ(Ez)(alg. over ℚ) ).
  "Algebraic" read as algebraic over ℚ (inside ℂ_p, so ℚ-bar ∩ ℂ_p, not algebraic over ℚ_p). Rationally
  independent = LinearIndependent ℚ z (hence injective z). Using ℚ is the stronger claim vs ℚ-bar? They are
  equivalent here as ℚ-bar algebraic over ℚ.
* Source leaves open: whether n may be 0 (trivial), whether tuples can have repeats (handled by span),
  and the Lindemann hypothesis that z_i lie in D_p (implicit since E defined there).
-/
