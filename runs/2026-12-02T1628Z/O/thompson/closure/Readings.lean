import Mathlib

/-! Target O, run 2026-12-02T1628Z: readers A, B, C of thompson, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/thompson/A/reading.lean

/-!
# Blind reading (reader A): Thompson's group F is nonamenable

Source: `thompson/sources/thompson.tex` (abstract and introduction).

* Thompson's group `F` is read as a set of homeomorphisms of the unit interval
  `Set.Icc (0:ℝ) 1`, sitting inside Mathlib's group `I ≃ₜ I`, whose multiplication is
  composition: `(h * g) x = h (g x)` (`Homeomorph.mul_apply`), i.e. `hg = h ∘ g`.
* Amenability of a discrete group is the invariant-mean definition of the text, written
  with `ℓ^∞(G; ℝ)` as the submodule of bounded functions in `G → ℝ`.
* The Følner condition is a separate definition.
-/

namespace ReaderA

open scoped symmDiff

/-! ## Thompson's group F -/

/-- The closed unit interval `[0, 1]`. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

/-- A real number is a dyadic rational: of the form `k / 2 ^ n` with `k ∈ ℤ`, `n ∈ ℕ`. -/
def IsDyadic (x : ℝ) : Prop :=
  ∃ (k : ℤ) (n : ℕ), x = (k : ℝ) / (2 : ℝ) ^ n

/-- `h` is piecewise linear with finitely many pieces, dyadic rational breakpoints and slopes
in `2 ^ ℤ`: there is a finite subdivision `0 = x 0 < x 1 < ⋯ < x n = 1` by dyadic rationals
and integer exponents `s i` such that on each piece `[x i, x (i+1)]` the map `h` is affine with
slope `2 ^ (s i)`. -/
def IsDyadicPL (h : I → I) : Prop :=
  ∃ (n : ℕ) (x : Fin (n + 1) → ℝ) (s : Fin n → ℤ),
    StrictMono x ∧ x 0 = 0 ∧ x (Fin.last n) = 1 ∧ (∀ i, IsDyadic (x i)) ∧
    ∀ i : Fin n, ∀ y z : I,
      x i.castSucc ≤ (y : ℝ) → (y : ℝ) ≤ x i.succ →
      x i.castSucc ≤ (z : ℝ) → (z : ℝ) ≤ x i.succ →
      ((h z : ℝ) - (h y : ℝ)) = (2 : ℝ) ^ (s i) * ((z : ℝ) - (y : ℝ))

/-- The underlying set of Thompson's group `F`: increasing piecewise linear homeomorphisms of
`[0, 1]` with finitely many pieces, dyadic rational breakpoints and slopes in `2 ^ ℤ`. -/
def thompsonSet : Set (I ≃ₜ I) :=
  {h | StrictMono (h : I → I) ∧ IsDyadicPL (h : I → I)}

/-- Reading of the (implicit) claim that `F` is a group under composition: the set
`thompsonSet` is the carrier of a subgroup of `I ≃ₜ I` (whose multiplication is
`(h * g) x = h (g x)`). Such a subgroup is unique when it exists (`Subgroup.ext`). -/
theorem reading_F_isSubgroup :
    ∃ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet := sorry

/-- Sanity check of the multiplication convention `hg = h ∘ g` in `I ≃ₜ I`. -/
example (h g : I ≃ₜ I) : ⇑(h * g) = ⇑h ∘ ⇑g := rfl

/-! ## Amenability of a discrete group -/

/-- `ℓ^∞(G; ℝ)`: the bounded real-valued functions on `G`, as a submodule of `G → ℝ`.
(No topology on `G` is used, so `G` is treated as discrete.) -/
def ellInf (G : Type*) : Submodule ℝ (G → ℝ) where
  carrier := {φ | ∃ C : ℝ, ∀ g, |φ g| ≤ C}
  zero_mem' := ⟨0, fun g => by simp⟩
  add_mem' := by
    rintro φ ψ ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun g => (abs_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  smul_mem' := by
    rintro c φ ⟨C, hC⟩
    refine ⟨|c| * C, fun g => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC g) (abs_nonneg c)

/-- The constant function `1` in `ℓ^∞(G; ℝ)`. -/
def ellInfOne (G : Type*) : ellInf G :=
  ⟨fun _ => 1, ⟨1, fun _ => by simp⟩⟩

/-- The left translate `g ↦ φ (h g)` of a bounded function `φ`. -/
def leftTranslate {G : Type*} [Group G] (h : G) (φ : ellInf G) : ellInf G :=
  ⟨fun g => (φ : G → ℝ) (h * g), by
    obtain ⟨C, hC⟩ := φ.2
    exact ⟨C, fun g => hC (h * g)⟩⟩

/-- A discrete group `G` is amenable if there is a linear functional
`M : ℓ^∞(G; ℝ) → ℝ` with `M 1 = 1`, `M φ ≥ 0` whenever `φ ≥ 0`, and
`M (g ↦ φ (h g)) = M φ` for every `h ∈ G`. -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ M : ellInf G →ₗ[ℝ] ℝ,
    M (ellInfOne G) = 1 ∧
    (∀ φ : ellInf G, (∀ g, 0 ≤ (φ : G → ℝ) g) → 0 ≤ M φ) ∧
    ∀ (h : G) (φ : ellInf G), M (leftTranslate h φ) = M φ

/-! ## The Følner condition -/

open Classical in
/-- The Følner condition (left-translation form of the text, display `eq:folner`):
for every finite `S ⊆ G` and every `ε > 0` there is a nonempty finite `A ⊆ G` with
`|hA ∆ A| / |A| < ε` for all `h ∈ S`. -/
def FolnerCondition (G : Type*) [Group G] : Prop :=
  ∀ S : Finset G, ∀ ε : ℝ, 0 < ε →
    ∃ A : Finset G, A.Nonempty ∧
      ∀ h ∈ S, ((((A.image (fun a => h * a)) ∆ A).card : ℝ) / (A.card : ℝ)) < ε

/-! ## The claims -/

/-- The forward Følner implication used by the text (a theorem of the literature,
Følner 1955): every amenable (discrete) group satisfies the Følner condition. -/
theorem reading_folner_forward (G : Type*) [Group G] :
    IsAmenable G → FolnerCondition G := sorry

/-- Theorem `thm:main`: Thompson's group `F` is not amenable.
Stated for any subgroup of `I ≃ₜ I` whose carrier is `thompsonSet`
(there is one, by `reading_F_isSubgroup`, and it is unique). -/
theorem reading_main (F : Subgroup (I ≃ₜ I)) (hF : (F : Set (I ≃ₜ I)) = thompsonSet) :
    ¬ IsAmenable F := sorry

/-- Combined form of the main theorem, not relying on `reading_F_isSubgroup`. -/
theorem reading_main_exists :
    ∃ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet ∧ ¬ IsAmenable F := sorry

/-- What the text implies via the forward Følner implication: `F` fails the Følner
condition. -/
theorem reading_not_folner (F : Subgroup (I ≃ₜ I)) (hF : (F : Set (I ≃ₜ I)) = thompsonSet) :
    ¬ FolnerCondition F := sorry

/-- Geoghegan's (1979) conjecture: Thompson's group `F` is nonamenable. -/
def GeogheganConjecture : Prop :=
  ∀ F : Subgroup (I ≃ₜ I), (F : Set (I ≃ₜ I)) = thompsonSet → ¬ IsAmenable F

/-- Abstract: "This confirms Geoghegan's conjecture". -/
theorem reading_geoghegan : GeogheganConjecture := sorry

end ReaderA

/-
## Ambiguities and choices (reader A)

1. Ambient group. `F` is read as a subset of Mathlib's group `Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1`,
   whose multiplication is `(h * g) x = h (g x)` (checked by the `example` above), matching the
   text's convention `hg = h ∘ g`. I did not prove that `thompsonSet` is closed under composition
   and inverse (it requires refining subdivisions); instead the closure is a separate reading
   theorem `reading_F_isSubgroup` (the text's implicit claim "F is a group"), and the main
   theorem is stated for every subgroup with carrier `thompsonSet` plus a combined existential
   form `reading_main_exists`, so the main statement is not vacuous if that closure fails.
   The topology of `I ≃ₜ I` plays no role: amenability is defined purely algebraically, so `F`
   is "regarded as a discrete group".

2. "Piecewise linear with finitely many pieces, dyadic rational breakpoints": encoded by a finite
   subdivision `x : Fin (n+1) → ℝ`, strictly increasing, from `0` to `1`, all points dyadic, with
   `h` affine on each closed piece with slope `2 ^ (s i)`, `s i ∈ ℤ` (real `zpow`, never `0 ^ _`).
   The subdivision may contain points that are not genuine breakpoints (equal slopes on both
   sides); this does not change the set, since the genuine breakpoints are a subset of the
   subdivision points and conversely the genuine breakpoints together with `0, 1` form such a
   subdivision. "Dyadic rational" is `k / 2 ^ n` with `k ∈ ℤ`, `n ∈ ℕ` (denominator never zero).
   Dyadic images of breakpoints are not required: they follow (h 0 = 0 and the slope data).
   "Increasing" is written as `StrictMono` on `I`; it also follows from positive slopes.

3. `ℓ^∞(G; ℝ)` is the submodule of bounded functions in `G → ℝ` (bound `|φ g| ≤ C`), not
   `BoundedContinuousFunction` (that would need a discrete topology synonym on `F`). The mean is
   an `ℝ`-linear map on that submodule; continuity is not demanded (the text does not demand it;
   positivity plus `M 1 = 1` implies it anyway). Positivity is pointwise `φ ≥ 0 → M φ ≥ 0`.
   Left invariance is `M (g ↦ φ (h g)) = M φ` exactly as written.

4. Mathlib: there is no definition of an amenable discrete group by invariant means. The file
   `Mathlib/MeasureTheory/Group/FoelnerFilter.lean` has Følner filters for measure-preserving
   actions and a lemma named `IsFoelner.amenable`, whose conclusion is existence of a
   `G`-invariant finitely additive probability measure on the acting space; it is not the
   text's definition, so I wrote my own.

5. Følner condition: `hA` is the image of `A` under left multiplication by `h`; `∆` is `Finset`
   symmetric difference; the ratio is in `ℝ` with `A` nonempty, so the denominator is nonzero
   (no `x / 0` junk). Cardinalities are of finite sets only. Decidable equality is classical
   (the Prop does not depend on the instance). The text says the forward implication follows
   from Moore's sum bound by shrinking the tolerance; I state only the individual strict bound
   form the text uses, for all groups (`reading_folner_forward`).

6. "Resolves the amenability problem for F" is not given a separate statement: it is the same
   content as `reading_main` / `reading_geoghegan`. Geoghegan's conjecture is stated as a
   `def … : Prop` with the same content as the main theorem.

7. `reading_not_folner` is my reading of "Thus amenability requires finite sets whose relative
   boundaries are simultaneously small": combined with the main theorem the text's approach is
   to show the Følner condition fails for `F`; I state that failure. (By the converse of
   Følner's theorem it is equivalent to non-amenability, but the text only uses the forward
   direction.)
-/

-- ===== reader B: runs/2026-12-02T1628Z/O/thompson/B/reading.lean

open Classical
open scoped symmDiff

namespace ReaderB

/-- `f` is increasing PL with finitely many pieces, dyadic breakpoints, slopes in 2^ℤ:
a breakpoint list `b 0 = 0 < b 1 < … < b n = 1` of dyadic rationals such that on each
`[b i, b (i+1)]` the map is `x ↦ 2^s * x + c`. (Monotonicity makes it increasing.) -/
def IsThompson (f : Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1) : Prop :=
  Monotone f ∧
  ∃ (n : ℕ) (b : Fin (n + 1) → ℝ), b 0 = 0 ∧ b (Fin.last n) = 1 ∧ StrictMono b ∧
    (∀ i, ∃ (m : ℤ) (k : ℕ), b i = (m : ℝ) / 2 ^ k) ∧
    ∀ i : Fin n, ∃ (s : ℤ) (c : ℝ), ∀ x : Set.Icc (0:ℝ) 1,
      b i.castSucc ≤ x → (x : ℝ) ≤ b i.succ → (f x : ℝ) = (2:ℝ) ^ s * x + c

/-- The set of elements of Thompson's group F inside the homeomorphism group. -/
def thompsonSet : Set (Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1) := {f | IsThompson f}

/-- F is a subgroup of the homeomorphism group (multiplication = composition). -/
theorem readingThompsonIsSubgroup :
    ∃ H : Subgroup (Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1), (H : Set _) = thompsonSet := sorry

/-- Multiplication in the homeomorphism group is composition: `h * g = h ∘ g`. -/
theorem readingMulIsComp (h g : Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1) :
    ⇑(h * g) = h ∘ g := sorry

/-- Bounded real functions on a (discrete) group, as a subspace of `G → ℝ`. -/
def bddFunctions (G : Type*) : Submodule ℝ (G → ℝ) where
  carrier := {φ | ∃ C : ℝ, ∀ g, |φ g| ≤ C}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun g => (abs_add_le _ _).trans (add_le_add (hC g) (hD g))⟩
  smul_mem' := by
    rintro c a ⟨C, hC⟩
    exact ⟨|c| * C, fun g => by
      simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC g) (abs_nonneg c)⟩

/-- Amenability as in the text: a positive normalized left-invariant mean on ℓ^∞(G;ℝ). -/
def IsAmenable (G : Type*) [Group G] : Prop :=
  ∃ M : bddFunctions G →ₗ[ℝ] ℝ,
    (∀ one : bddFunctions G, (∀ g, (one : G → ℝ) g = 1) → M one = 1) ∧
    (∀ φ : bddFunctions G, (∀ g, 0 ≤ (φ : G → ℝ) g) → 0 ≤ M φ) ∧
    ∀ (h : G) (φ ψ : bddFunctions G), (∀ g, (ψ : G → ℝ) g = (φ : G → ℝ) (h * g)) → M ψ = M φ

/-- The Følner condition (forward form used by the text), strict bound, left translates. -/
def FolnerCondition (G : Type*) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ A : Finset G, A.Nonempty ∧
    ∀ h ∈ S, ((A.image (fun a => h * a) ∆ A).card : ℝ) / (A.card : ℝ) < ε

/-- Geoghegan's conjecture: (any subgroup realizing) F is not amenable. -/
def GeogheganConjecture : Prop :=
  ∀ H : Subgroup (Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1), (H : Set _) = thompsonSet →
    ¬ IsAmenable H

/-- Main Theorem. -/
theorem readingMainTheorem
    (H : Subgroup (Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1)) (hH : (H : Set _) = thompsonSet) :
    ¬ IsAmenable H := sorry

/-- Abstract: the conjecture holds. -/
theorem readingGeoghegan : GeogheganConjecture := sorry

/-- The forward Følner implication, for every group. -/
theorem readingFolnerForward (G : Type*) [Group G] : IsAmenable G → FolnerCondition G := sorry

/-- Consequence: F fails the Følner condition. -/
theorem readingNotFolner
    (H : Subgroup (Set.Icc (0:ℝ) 1 ≃ₜ Set.Icc (0:ℝ) 1)) (hH : (H : Set _) = thompsonSet) :
    ¬ FolnerCondition H := sorry

/-!
Ambiguities and choices.
* F is the subset `thompsonSet` of the Mathlib group `Set.Icc 0 1 ≃ₜ Set.Icc 0 1`
  (Mathlib `Homeomorph` group, where `h * g` is `h ∘ g`; see `readingMulIsComp`). Since
  proving closure is not the point, F as a group is any subgroup `H` with carrier
  `thompsonSet` (existence in `readingThompsonIsSubgroup`); theorems quantify over such H.
* PL with finitely many pieces: breakpoints `b 0 = 0 < … < b n = 1` (n ≥ 1 forced by
  strictness), each dyadic `m / 2^k`, with `f x = 2^s x + c` on each closed piece, `s : ℤ`
  (`zpow`, base 2 ≠ 0, so no junk). Slope exactly in 2^ℤ. Increasing: `Monotone`
  (homeomorphism fixing endpoints then). Values read as real numbers via coercion; no
  `deriv` used.
* ℓ^∞(G;ℝ): submodule `bddFunctions G` of `G → ℝ` (G discrete, no topology needed). The
  mean is a linear map on it; M(1)=1 and positivity are phrased through elements of the
  subspace; left invariance via `ψ g = φ (h * g)` for h ∈ G (avoids needing to prove
  that translates stay bounded). Mathlib has no amenability notion matching this for
  groups that I used (there are `IsAmenable`-like notions for monoid actions in newer
  Mathlib; I did not rely on them).
* Følner: for finite S, ε > 0 a nonempty finite A with |hA ∆ A| / |A| < ε for h ∈ S, as real
  division; |A| ≠ 0 by nonemptiness, so no x/0 junk. `Finset.card`, finite sets only.
  Symmetric difference `∆` via classical decidability.
* Geoghegan's conjecture is stated as nonamenability of F, same content as the main theorem.
* `readingNotFolner` is the contrapositive composition of the main theorem and the forward
  implication.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T1628Z/O/thompson/C/reading.lean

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
