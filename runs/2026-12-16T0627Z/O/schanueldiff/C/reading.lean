import Mathlib

/-!
Blind reading C of `Differential independence on the exponential graph`
(family 382, brief round 6, target O). Only `BRIEF.md` and `sources/excerpts.tex` were used,
plus Mathlib source for names.
-/

namespace ReaderSDiffC

open Complex

/-! ## Definitions -/

/-- The universal derivation `d : ℂ → Ω¹_{ℂ/ℚ}` into the Kähler differentials of `ℂ` over `ℚ`.
Mathlib: `KaehlerDifferential.D ℚ ℂ : Derivation ℚ ℂ Ω[ℂ⁄ℚ]`. -/
noncomputable def univD : Derivation ℚ ℂ Ω[ℂ⁄ℚ] :=
  KaehlerDifferential.D ℚ ℂ

/-- The field differential `w(z) = dz − d(e^z)/e^z` in `Ω¹_{ℂ/ℚ}`.
Division by `e^z` is multiplication by `(exp z)⁻¹` in `ℂ`, acting on `Ω[ℂ⁄ℚ]` through the
`ℂ`-module structure. This is a genuine division because `Complex.exp z ≠ 0`
(`Complex.exp_ne_zero`), so `(exp z)⁻¹ * exp z = 1`. -/
noncomputable def w (z : ℂ) : Ω[ℂ⁄ℚ] :=
  univD z - (Complex.exp z)⁻¹ • univD (Complex.exp z)

/-- `rk_ℚ z`: the dimension over `ℚ` of the `ℚ`-span of the entries of a tuple `z : ι → ℂ`,
as a natural number. `Module.finrank` is `0` in the infinite-dimensional case, but the span of a
finite family is finite-dimensional, so with `[Fintype ι]` this is the true rank. -/
noncomputable def rkQ {ι : Type} [Fintype ι] (z : ι → ℂ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range z))

/-- The dimension of the complex span of `w(z_j)`, over all `j : ι`, inside the `ℂ`-module
`Ω¹_{ℂ/ℚ}`. -/
noncomputable def wSpanDim {ι : Type} [Fintype ι] (z : ι → ℂ) : ℕ :=
  Module.finrank ℂ (Submodule.span ℂ (Set.range fun j => w (z j)))

/-- `f : ℂ → ℂ` is additive: `f (a + b) = f a + f b`. (Equivalently an `AddMonoidHom`
`ℂ →+ ℂ`; the predicate form is used so that the statement is literal.) -/
def IsAdditive (f : ℂ → ℂ) : Prop :=
  ∀ a b : ℂ, f (a + b) = f a + f b

/-- A field derivation on `ℂ`: a `ℚ`-linear derivation `ℂ → ℂ` (additive, Leibniz, `δ 1 = 0`).
Taken over the base `ℚ` (the prime field). Any additive map of `ℂ` is automatically `ℚ`-linear,
so `Derivation ℚ ℂ ℂ` is the same class as the derivations of `ℂ` over `ℤ` (the additive,
Leibniz maps). -/
abbrev FieldDeriv := Derivation ℚ ℂ ℂ

/-! ## Claims -/

/-- Theorem `diff`, first sentence: for any finite complex tuple `z`, the complex span of the
`w(z_j)` has dimension `rk_ℚ z`. -/
theorem reading_rank {ι : Type} [Fintype ι] (z : ι → ℂ) :
    wSpanDim z = rkQ z := by
  sorry

/-- Theorem `diff`, second sentence: for each additive `f : ℂ → ℂ` there is a field derivation
`δ` on `ℂ` with `δ z − δ(e^z)/e^z = f(z)` for every `z`. -/
theorem reading_realization (f : ℂ → ℂ) (hf : IsAdditive f) :
    ∃ δ : FieldDeriv, ∀ z : ℂ,
      δ z - (Complex.exp z)⁻¹ * δ (Complex.exp z) = f z := by
  sorry

end ReaderSDiffC

/-!
## Comment block: ambiguities, choices, and what the source leaves open

1. Universal derivation and Ω¹_{ℂ/ℚ}. I use Mathlib's `KaehlerDifferential.D ℚ ℂ` and
   `Ω[ℂ⁄ℚ] = KaehlerDifferential ℚ ℂ`, which is a `ℂ`-module (the `Module ℂ` instance comes from
   the `ℂ`-action on the Kähler module). The source says "the universal derivation into the space
   of Kähler differentials", so this is the standard object. Choice of base `ℚ` is the source's
   `Ω¹_{ℂ/ℚ}`. Could a different universal object make the claim easier? Only if it were
   smaller (e.g. a quotient); the Kähler module over `ℚ` is the universal one, so no.

2. `w(z)`. The source writes `dz − d(e^z)/e^z`. I read `d(e^z)/e^z` as `(exp z)⁻¹ • d(exp z)`,
   i.e. scalar multiplication by the inverse of `exp z` in `ℂ`. Mathlib's `⁻¹` on `ℂ` is total;
   the division is legitimate because `exp z ≠ 0` for all `z`. A total inverse could in
   principle make a claim easier only when the argument can be `0`; here it cannot, so there is
   no slack.

3. `rk_ℚ z`. Taken as `Module.finrank ℚ (Submodule.span ℚ (Set.range z))`, the dimension of the
   `ℚ`-span of the entries of the tuple. Since `ℂ` is a `ℚ`-algebra, this span is a `ℚ`-submodule
   of `ℂ`. The source's `rk_ℚ z` is the rational rank of the tuple, which is this number.
   `Module.finrank` returns `0` in the infinite-dimensional case. That convention could make an
   equality easier to satisfy, but the span of a finite family is finite-dimensional, so with
   `[Fintype ι]` the value agrees with the true rank. The `Fintype` hypothesis is therefore
   needed for faithfulness, not for ease.

4. "Finite tuple". I index the tuple by an arbitrary `ι : Type` with `[Fintype ι]`, so `z : ι → ℂ`.
   This covers `Fin n → ℂ` (the usual reading) and any finite family. Using `Fin n` would be
   equally general up to reindexing, since span and finrank are invariant under reindexing.

5. "Dimension of a complex span". `Module.finrank ℂ (Submodule.span ℂ S)` with `S` the range of
   `j ↦ w(z_j)`. The span is over `ℂ` in the `ℂ`-module `Ω¹_{ℂ/ℚ}`. Since `S` is finite, the
   span is finite-dimensional and `finrank` is the true dimension. The source's "the complex span
   of the `w(z_j)`" matches this. `wSpanDim` is defined but not used by `reading_rank` beyond its
   unfolding; the statement is the equation `wSpanDim z = rkQ z`.

6. "Additive". I use the predicate `IsAdditive f : ∀ a b, f (a+b) = f a + f b` on `ℂ → ℂ`, not an
   `AddMonoidHom`. These are equivalent, and the predicate is the literal reading of "additive".
   The source does not say whether additivity means a group homomorphism of `(ℂ, +)`; it does.

7. "Field derivation on ℂ". I take `Derivation ℚ ℂ ℂ` (`FieldDeriv`): additive, Leibniz
   `δ(ab) = a δb + b δa`, and `δ 1 = 0`, over the base `ℚ`. Justification for the base:
   - Any additive map `ℂ → ℂ` is `ℚ`-linear, since it is additive on a `ℚ`-vector space. So
     `ℚ`-derivations and `ℤ`-derivations of `ℂ` are the same class of maps. The source says
     "additive and satisfy the product rule", which is exactly this class.
   - The source also says the derivation need not be continuous, which matches this class.
   Could the choice of base make the claim easier? No: a derivation over `ℚ` must be additive and
   Leibniz, and those are the only requirements the source imposes.

8. Equation in `reading_realization`. `δ z - (exp z)⁻¹ * δ (exp z) = f z`. Here `δ z` and
   `δ (exp z)` are values in `ℂ` of the derivation `δ`, and `δ(e^z)/e^z` is the division by
   `exp z` written as multiplication by its inverse. This matches "for every z" in the source.

9. Source ambiguities left open:
   - The source writes `d` for the universal derivation and `w(z)` for the field differential
     without fixing whether `d(e^z)/e^z` uses the `ℂ`-module structure on `Ω¹` or a different
     division. I take the `ℂ`-module structure, which is the only one that makes sense.
   - "Equivalently" in the theorem: the equivalence is argued in the source (choose a rational
     basis, prescribe values, extend). I did not formalize the equivalence and did not assume
     either direction beyond the two named theorems; they are stated separately as the brief asks.
   - The source does not say whether the tuple is a `Fin n`-indexed list or a finite set; with
     repeated entries the two readings agree on span and rank, so no ambiguity changes the claim.
   - The source's "complex linear functionals" gives derivations `ℂ → ℂ`; the realization
     statement quantifies over all `δ` in `Derivation ℚ ℂ ℂ`, which is the same class.

10. Names checked in Mathlib: `KaehlerDifferential.D` (Mathlib/RingTheory/Kaehler/Basic.lean,
    line 195, `Derivation R S Ω[S⁄R]`), `Ω[S⁄R]` notation (line 160), `Derivation` structure
    (Mathlib/RingTheory/Derivation/Basic.lean, line 45, arguments `R A M`),
    `Module.finrank` (Mathlib/LinearAlgebra/Dimension/Finrank.lean, line 62, arguments `R M`),
    `Complex.exp` and `Complex.exp_ne_zero`.
-/
