import Mathlib

namespace ReaderSDiffB

open Complex

/-- The universal derivation `d : ℂ → Ω¹_{ℂ/ℚ}`. -/
noncomputable abbrev dQ : Derivation ℚ ℂ (KaehlerDifferential ℚ ℂ) :=
  KaehlerDifferential.D ℚ ℂ

/-- `w(z) = dz - d(e^z)/e^z` in `Ω¹_{ℂ/ℚ}` (a ℂ-module; `e^z ≠ 0` so the inverse is fine). -/
noncomputable def w (z : ℂ) : KaehlerDifferential ℚ ℂ :=
  dQ z - (Complex.exp z)⁻¹ • dQ (Complex.exp z)

/-- rational rank of a finite tuple: dimension over ℚ of its ℚ-span. -/
noncomputable def ratRank {n : ℕ} (z : Fin n → ℂ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- Theorem `diff`, first sentence. -/
theorem reading_rank {n : ℕ} (z : Fin n → ℂ) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun j => w (z j))) = ratRank z := sorry

/-- Theorem `diff`, second sentence. -/
theorem reading_realization (f : ℂ →+ ℂ) :
    ∃ δ : Derivation ℚ ℂ ℂ, ∀ z : ℂ,
      δ z - δ (Complex.exp z) / Complex.exp z = f z := sorry

/-
Choices and ambiguities.

* Ω¹_{ℂ/ℚ}: Mathlib's `KaehlerDifferential ℚ ℂ` (= Ω[ℂ⁄ℚ]), with its ℂ-module structure and
  universal derivation `KaehlerDifferential.D ℚ ℂ`. This is exactly the source's object; no
  weakening. The base is ℚ (as in the source); it equals the Kähler module over ℤ.
* w(z) = dz - (e^z)⁻¹ • d(e^z). Division by e^z is scalar multiplication by the inverse in ℂ;
  e^z ≠ 0 always, so no junk-value issue.
* rk_ℚ z: `Module.finrank ℚ (span ℚ (range z))`, a natural number. The span is finite-dimensional
  (finite generating set), so finrank is the true dimension, not a junk 0.
* "Finite tuple": indexed by `Fin n`, n arbitrary. Every finite tuple (any finite index type) is
  one of these up to reindexing, which changes neither the span nor ranks. Repetitions allowed
  (range handles them; the claim holds with repeats since both sides count the span).
* "Dimension" of the ℂ-span: `Module.finrank ℂ` of the ℂ-submodule of Ω¹ spanned by the w(z_j).
  Finite generated, so finrank is the genuine dimension.
* "additive" f : ℂ → ℂ: `ℂ →+ ℂ` (map_add; map_zero is automatic). Not required ℂ-linear or continuous.
* "field derivation on ℂ": `Derivation ℚ ℂ ℂ`: ℚ-linear with Leibniz. Additive + Leibniz maps
  ℂ → ℂ are automatically ℚ-linear (additive maps are ℚ-linear, and δ 1 = 0 from Leibniz), so this
  is the same class as the source's "additive and satisfy the product rule". δ is not required
  continuous or to satisfy a chain rule, matching the source.
* Realization statement: ∀ z, δ z - δ(exp z)/exp z = f z, with f z the value; quantifier order
  ∃ δ ∀ z as in the source. Division in ℂ; exp z ≠ 0 so harmless.
* The source says "Equivalently" for the two sentences; I state both separately and do not
  state the equivalence. The source's rank sentence does not say tuples must be rationally
  independent; the identity is for arbitrary tuples (rank, not length).
* Nothing here makes the claims easier: all objects are the standard Mathlib ones.
-/

end ReaderSDiffB
