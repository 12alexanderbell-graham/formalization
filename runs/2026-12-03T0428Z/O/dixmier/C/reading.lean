import Mathlib

/-!
# Reader C, target O132: amenability and unitarizability of groups

Reading of the introduction excerpt `dixmier/sources/dixmier.tex`. Statements only;
all proofs are `sorry`.
-/

namespace ReaderC

open scoped ComplexOrder

universe u

/-- ℓ^∞(G): bounded complex-valued functions on `G`, as Mathlib's `lp` with exponent ∞. -/
abbrev LInf (G : Type u) : Type u := lp (fun _ : G => ℂ) ⊤

/-- The constant function `1` in ℓ^∞(G). -/
def oneInf (G : Type u) : LInf G :=
  ⟨fun _ => 1, memℓp_infty_iff.2 ⟨1, by rintro _ ⟨x, rfl⟩; simp⟩⟩

/-- Left translation `(L_g f)(x) = f(g⁻¹ x)` on ℓ^∞(G). -/
def leftTransl {G : Type u} [Group G] (g : G) (f : LInf G) : LInf G :=
  ⟨fun x => f.1 (g⁻¹ * x), by
    obtain ⟨C, hC⟩ := memℓp_infty_iff.1 f.2
    exact memℓp_infty_iff.2 ⟨C, by rintro _ ⟨x, rfl⟩; exact hC ⟨g⁻¹ * x, rfl⟩⟩⟩

/-- An invariant mean on a group `G`: a positive linear functional `m` on ℓ^∞(G)
with `m 1 = 1` and `m (L_g f) = m f` for all `g` and `f`. Positivity is the
`ComplexOrder` order on ℂ: a function with all values `≥ 0` (real, nonnegative)
is sent to a value `≥ 0`. -/
structure InvariantMean (G : Type u) [Group G] where
  m : LInf G →ₗ[ℂ] ℂ
  pos : ∀ f : LInf G, (∀ x, (0 : ℂ) ≤ f.1 x) → (0 : ℂ) ≤ m f
  one : m (oneInf G) = 1
  inv : ∀ (g : G) (f : LInf G), m (leftTransl g f) = m f

/-- A discrete group is amenable if it has an invariant mean. (Discreteness is the default:
`G` carries no topology.) -/
def IsAmenableGroup (G : Type u) [Group G] : Prop :=
  Nonempty (InvariantMean G)

/-! ### Representations

GL(K) is the group of units `(K →L[ℂ] K)ˣ`, i.e. bounded invertible operators.
A representation is a group homomorphism `G →* (K →L[ℂ] K)ˣ`. -/

/-- `π` is uniformly bounded with bound `c`: `‖π g‖ ≤ c` for all `g`.
Writing `|π| = sup_g ‖π g‖`, this says `|π| ≤ c`. Uniform boundedness of `π` is
`∃ c, UnifBddBy π c`, which is the same as `|π| < ∞`. -/
def UnifBddBy {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) (c : ℝ) : Prop :=
  ∀ g : G, ‖((π g : (K →L[ℂ] K)ˣ) : K →L[ℂ] K)‖ ≤ c

/-- Uniform boundedness: `∃ c, |π| ≤ c`. -/
def UniformlyBounded {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) : Prop :=
  ∃ c : ℝ, UnifBddBy π c

/-- `π` is unitarizable: there is a bounded invertible `S` (a unit of `K →L[ℂ] K`) such
that every `S (π g) S⁻¹` is unitary. "Unitary" is Mathlib's `unitary (K →L[ℂ] K)`, which
is `{U | star U * U = 1 ∧ U * star U = 1}` with `star` the Hilbert adjoint. -/
def IsSimilarToUnitary {G : Type u} [Group G] {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (π : G →* (K →L[ℂ] K)ˣ) : Prop :=
  ∃ S : (K →L[ℂ] K)ˣ, ∀ g : G,
    ((S * π g * S⁻¹ : (K →L[ℂ] K)ˣ) : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K)

/-- A group is unitarizable: every uniformly bounded representation on every complex
Hilbert space (here: every complete inner product space over ℂ in the universe `u`) is
similar to a unitary one. -/
def IsUnitarizableGroup (G : Type u) [Group G] : Prop :=
  ∀ (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : G →* (K →L[ℂ] K)ˣ), UniformlyBounded π → IsSimilarToUnitary π

/-! ### Theorems -/

/-- Amenable implies unitarizable (Day, Dixmier, Sz.-Nagy, as the excerpt states). -/
theorem reading_amenable_implies_unitarizable (G : Type u) [Group G] :
    IsAmenableGroup G → IsUnitarizableGroup G := sorry

/-- Unitarizable implies amenable (Dixmier's question, answered affirmatively). -/
theorem reading_unitarizable_implies_amenable (G : Type u) [Group G] :
    IsUnitarizableGroup G → IsAmenableGroup G := sorry

/-- The iff: a discrete group is amenable if and only if it is unitarizable. -/
theorem reading_iff (G : Type u) [Group G] :
    IsAmenableGroup G ↔ IsUnitarizableGroup G := sorry

/-- For every nonamenable group and every `ε > 0` there is a complex Hilbert space `K`
and a representation `π` with `|π| ≤ 1 + ε` that is not similar to a unitary one. -/
theorem reading_one_plus_eps_witness (G : Type u) [Group G] (hG : ¬ IsAmenableGroup G)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : G →* (K →L[ℂ] K)ˣ),
      UnifBddBy π (1 + ε) ∧ ¬ IsSimilarToUnitary π := sorry

/-- For a countable nonamenable group and every `ε > 0`, the witness of the previous
theorem can be chosen with `K` separable. -/
theorem reading_separable_witness (G : Type u) [Group G] [Countable G]
    (hG : ¬ IsAmenableGroup G) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (_ : TopologicalSpace.SeparableSpace K)
      (π : G →* (K →L[ℂ] K)ˣ),
      UnifBddBy π (1 + ε) ∧ ¬ IsSimilarToUnitary π := sorry

end ReaderC

/-!
## Ambiguities and choices (Reader C, O132)

1. Discrete group: `G` is a Mathlib `Group` with no topology, so it is discrete by default.
2. ℓ^∞(G) is `lp (fun _ : G => ℂ) ⊤`. Its elements are bounded functions; the constant `1`
   is `oneInf`, and left translation `leftTransl` is defined by hand. The proof that the
   translate is bounded is included, so no junk element is used.
3. Positivity of a functional on complex ℓ^∞ is read with Mathlib's `ComplexOrder`
   (`0 ≤ z` iff `z.re ≥ 0` and `z.im = 0`). Only nonnegative-valued `f` are constrained.
4. GL(H) is `(H →L[ℂ] H)ˣ`, which is exactly the bounded invertible operators. A
   representation is a `MonoidHom` `G →* GL(H)`, so it is a group homomorphism by
   construction.
5. `|π| = sup_g ‖π g‖`: Mathlib's `iSup` in ℝ is junk on an unbounded range, so I do not
   use it. `UnifBddBy π c` says `|π| ≤ c`, and `UniformlyBounded π` (`∃ c`) says `|π| < ∞`.
   The theorem with `1 + ε` uses `UnifBddBy`, which is the same as `|π| ≤ 1 + ε`.
6. "Unitary": `unitary (K →L[ℂ] K)` (Mathlib), with `star` the Hilbert adjoint, which
   exists because `K` is complete. "Similar": there is a unit `S` with `S π(g) S⁻¹` unitary
   for every `g`. The condition number `‖S‖ ‖S⁻¹‖` is unconstrained, as the excerpt requires.
7. Hilbert spaces: `K` is a `NormedAddCommGroup` with `InnerProductSpace ℂ K` and
   `CompleteSpace K`. "Every complex Hilbert space" is quantified over `Type u`, one fixed
   universe `u`, the universe of `G`. Loss: Hilbert spaces in a different universe are not
   quantified over. For `IsUnitarizableGroup` this is a restriction on the quantifier, not on
   the witnesses. The statements `reading_one_plus_eps_witness` and
   `reading_separable_witness` also use `K : Type u`.
8. Separable: `TopologicalSpace.SeparableSpace K` for the norm topology. The excerpt's
   "if `G` is countable" is `[Countable G]`.
9. "The excerpt allows an uncountable group to have a nonseparable witness": that is only the
   absence of the separable clause, so no hypothesis on `G` is added to the first witness.
10. The equality `1 + ε` is stated with `UnifBddBy` (a `≤` bound) and `ε > 0` real.
11. Abstract's sentence "A discrete group is amenable if and only if every uniformly bounded
    representation on a complex Hilbert space is similar to a unitary representation" is
    `reading_iff`.
-/
