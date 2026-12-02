import Mathlib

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
