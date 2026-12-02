import Mathlib

namespace ReaderC

open scoped Classical

/-! # Thompson's group F, amenability, and the claims O115

Reading of `thompson/sources/thompson.tex` (abstract and first paragraph of the introduction,
plus the forward Folner implication and the main theorem).

Representation choices.
* Elements of F are permutations of `ℝ` (`Equiv.Perm ℝ`) that are the identity outside `[0,1]`.
  This is the usual extension of a homeomorphism of `[0,1]` by the identity; it makes equality of
  elements unambiguous (no values outside `[0,1]` are left free).
* The group law is Mathlib's `Equiv.Perm` multiplication, which satisfies `(f * g) x = f (g x)`,
  i.e. `hg = h ∘ g` as the text requires.
* The group F is a `Subgroup (Equiv.Perm ℝ)` whose members are exactly the elements satisfying
  `IsFElement`. The hypothesis `hF` is the only link; the existence of such a subgroup (closure of
  the defining class under composition and inverse) is not proved here, and is taken as part of
  reading the text's sentence "F is a group". Every theorem below is stated for an arbitrary such
  subgroup `F`, so it is faithful to the text as long as such an `F` exists.
* "Piecewise linear with finitely many pieces, dyadic rational breakpoints, slopes in 2^ℤ" is written
  as: there is a finite partition `0 = p 0 < p 1 < ... < p n = 1` of `[0,1]` by dyadic rationals
  (numbers of the form m times 2 to the power minus k, with `m : ℤ`, `k : ℕ`), and integers `k i` such that on `[p i, p (i+1)]` the map
  has slope `2^(k i)`. The affine relation is written as
  `e x - e (p i) = 2^(k i) * (x - p i)` for `x` in the piece, which also forces continuity at the
  breakpoints and makes `e (p (i+1))` consistent. Dyadicity of the image breakpoints is automatic
  from this (the values are `1` plus or minus dyadic combinations), so it is not stated separately.
* Strict increase is automatic since all slopes are positive; `e` is a bijection of `ℝ` by
  `Equiv.Perm`, so no separate surjectivity condition is needed.

Amenability (text: a linear functional `M` on bounded real functions, `M 1 = 1`, positive, left
invariant) is written with `M : (G → ℝ) → ℝ`, where only the values on bounded functions are
constrained (linearity, normalization, positivity, invariance are required for bounded arguments).
The bounded functions are `{φ | ∃ C, ∀ g, |φ g| ≤ C}`; the values of `M` on unbounded functions
are unconstrained and do not affect the statement. Mathlib does not contain a notion of amenability
of a discrete group (checked: no `Amenable` declaration in `Mathlib`), so it is defined here.

Folner condition (forward implication used by the text): for every finite `S ⊆ G` and every
`ε > 0` there is a nonempty finite `A ⊆ G` with the symmetric difference of `hA` and `A` having cardinality below `ε` times `|A|`, for all `h ∈ S`.
Here the cardinality of `hA Δ A` is the sum of the cardinalities of `hA \ A` and `A \ hA`; `A` is nonempty, so the comparison is with a positive number.
The text does not claim the converse (Følner ⇒ amenable) and does not claim the negation of the
Folner condition for `F`; that negation would follow from `¬ amenable` only via the converse,
so it is NOT stated as a reading theorem.
-/

/-- A real number is a dyadic rational: `x = m / 2^k` with `m : ℤ` and `k : ℕ`. -/
def IsDyadic (x : ℝ) : Prop :=
  ∃ (m : ℤ) (k : ℕ), x = (m : ℝ) / 2 ^ k

/-- A permutation `e` of `ℝ` belongs to Thompson's group class: it is the identity outside `[0,1]`,
and on `[0,1]` it is increasing piecewise linear with finitely many pieces, dyadic breakpoints and
slopes in `2^ℤ`. -/
def IsFElement (e : Equiv.Perm ℝ) : Prop :=
  (∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → e x = x) ∧
  ∃ (n : ℕ) (p : Fin (n + 1) → ℝ) (k : Fin n → ℤ),
    (∀ i, IsDyadic (p i)) ∧ p 0 = 0 ∧ p (Fin.last n) = 1 ∧ StrictMono p ∧
    ∀ i : Fin n, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
      e x - e (p i.castSucc) = (2 : ℝ) ^ (k i) * (x - p i.castSucc)

/-- Bounded real functions on `G`. -/
def IsBoundedFun {G : Type} (φ : G → ℝ) : Prop :=
  ∃ C : ℝ, ∀ g, |φ g| ≤ C

/-- An invariant mean on a group `G`: a linear functional `M` on bounded real functions with
`M 1 = 1`, `M φ ≥ 0` for `φ ≥ 0`, and `M (g ↦ φ (h g)) = M φ` for every `h`. -/
def IsInvariantMean (G : Type) [Group G] (M : (G → ℝ) → ℝ) : Prop :=
  (∀ φ ψ : G → ℝ, IsBoundedFun φ → IsBoundedFun ψ → ∀ a b : ℝ,
      M (fun g => a * φ g + b * ψ g) = a * M φ + b * M ψ) ∧
  M (fun _ => 1) = 1 ∧
  (∀ φ : G → ℝ, IsBoundedFun φ → (∀ g, 0 ≤ φ g) → 0 ≤ M φ) ∧
  (∀ φ : G → ℝ, IsBoundedFun φ → ∀ h : G, M (fun g => φ (h * g)) = M φ)

/-- A discrete group is amenable if it has an invariant mean. -/
def IsAmenableGroup (G : Type) [Group G] : Prop :=
  ∃ M : (G → ℝ) → ℝ, IsInvariantMean G M

/-- The Folner condition (forward form used in the text): for every finite `S` and `ε > 0`
there is a nonempty finite `A` with `|hA Δ A| / |A| < ε` for every `h ∈ S`. -/
def FolnerCondition (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε →
    ∃ A : Finset G, A.Nonempty ∧ ∀ h ∈ S,
      (((A.image (fun a => h * a)) \ A).card + (A \ A.image (fun a => h * a)).card : ℝ)
        / (A.card : ℝ) < ε

/-- Geoghegan's 1979 conjecture, as recorded in the text: `F` is nonamenable. -/
def GeogheganConjecture (F : Subgroup (Equiv.Perm ℝ)) : Prop :=
  ¬ IsAmenableGroup F

/-- Main theorem: Thompson's group `F` is not amenable. -/
theorem reading_main_theorem (F : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F ↔ IsFElement e) :
    ¬ IsAmenableGroup F := by
  sorry

/-- Abstract, first sentence: `F` is nonamenable (the same statement as the main theorem). -/
theorem reading_abstract_nonamenable (F : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F ↔ IsFElement e) :
    ¬ IsAmenableGroup F := by
  sorry

/-- Abstract, second sentence: the result confirms Geoghegan's conjecture. -/
theorem reading_geoghegan_conjecture (F : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F ↔ IsFElement e) :
    GeogheganConjecture F := by
  sorry

/-- The forward Folner implication holds for every group (a theorem of the literature,
Folner 1955; the text cites it for amenable groups). -/
theorem reading_folner_forward (G : Type) [Group G] :
    IsAmenableGroup G → FolnerCondition G := by
  sorry

/-- The text's use of the forward Folner implication, specialised to `F`:
if `F` is amenable then the Folner condition holds for `F`. -/
theorem reading_folner_forward_F (F : Subgroup (Equiv.Perm ℝ))
    (hF : ∀ e : Equiv.Perm ℝ, e ∈ F ↔ IsFElement e) :
    IsAmenableGroup F → FolnerCondition F := by
  sorry

end ReaderC
