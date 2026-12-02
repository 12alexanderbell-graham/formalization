import Mathlib

/-!
# Reader A: symplectic ball packing in higher dimensions (O112)

Blind reading of the abstract and the introduction excerpt of
"Symplectic Ball Packings in Higher Dimensions". Statements only; theorems are `sorry`.
-/

namespace ReaderA

open Set
open scoped ContDiff

noncomputable section

/-- `ℂⁿ`, viewed as a real normed space. -/
abbrev Cn (n : ℕ) := Fin n → ℂ

/-- The standard symplectic form `ω₀ = ∑ dx_j ∧ dy_j` on `ℂⁿ` (with `z_j = x_j + i y_j`),
evaluated on two tangent vectors `u v`. -/
def omega0 {n : ℕ} (u v : Cn n) : ℝ :=
  ∑ j, ((u j).re * (v j).im - (u j).im * (v j).re)

/-- The closed ball `B^{2n}(R) = {z : π ∑ |z_j|² ≤ R}` of capacity `R`. -/
def ballCap (n : ℕ) (R : ℝ) : Set (Cn n) :=
  {z | Real.pi * ∑ j, ‖z j‖ ^ 2 ≤ R}

/-- A symplectic embedding of the closed set `B` into the set `T`, defined on an open
neighborhood `U` of `B`: `f` is smooth on `U`, injective on `U`, its derivative preserves
`ω₀` at every point of `U`, and `f` maps `U` into `T`. -/
def IsSymplecticEmbeddingOn {n : ℕ} (f : Cn n → Cn n) (U B T : Set (Cn n)) : Prop :=
  IsOpen U ∧ B ⊆ U ∧ ContDiffOn ℝ ∞ f U ∧ InjOn f U ∧
    (∀ z ∈ U, ∀ u v : Cn n, omega0 (fderiv ℝ f z u) (fderiv ℝ f z v) = omega0 u v) ∧
    MapsTo f U T

/-- There is a symplectic embedding `⊔_{i<k} B^{2n}(R_i) ↪ Int B^{2n}(R)`: one embedding per
ball (indexed by `Fin k`), each defined on an open neighborhood of its closed ball and landing
in the interior of the target, with the compact images of the closed balls pairwise disjoint. -/
def SymplecticPacking (n k : ℕ) (R : ℝ) (Rs : Fin k → ℝ) : Prop :=
  ∃ (U : Fin k → Set (Cn n)) (f : Fin k → Cn n → Cn n),
    (∀ i, IsSymplecticEmbeddingOn (f i) (U i) (ballCap n (Rs i)) (interior (ballCap n R))) ∧
    (∀ i j, i ≠ j → Disjoint (f i '' ballCap n (Rs i)) (f j '' ballCap n (Rs j)))

/-- The Theorem, both directions (pairwise condition for `i < j`, as in the Theorem). -/
theorem reading_main (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R : ℝ) (hR : 0 < R)
    (Rs : Fin k → ℝ) (hRs : ∀ i, 0 < Rs i) :
    SymplecticPacking n k R Rs ↔
      (∑ i, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → Rs i + Rs j < R) := sorry

/-- The "only if" direction alone (necessity). -/
theorem reading_only_if (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R : ℝ) (hR : 0 < R)
    (Rs : Fin k → ℝ) (hRs : ∀ i, 0 < Rs i) :
    SymplecticPacking n k R Rs →
      (∑ i, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → Rs i + Rs j < R) := sorry

/-- The abstract's sentence (pairwise condition for `i ≠ j`, as in the abstract). -/
theorem reading_abstract :
    ∀ n k : ℕ, 3 ≤ n → 1 ≤ k → ∀ (Rs : Fin k → ℝ), (∀ i, 0 < Rs i) → ∀ R : ℝ, 0 < R →
      (SymplecticPacking n k R Rs ↔
        (∑ i, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i ≠ j → Rs i + Rs j < R)) := sorry

/-- "For one ball the pairwise condition is vacuous." -/
theorem reading_one_ball_vacuous (R : ℝ) (Rs : Fin 1 → ℝ) :
    ∀ i j : Fin 1, i < j → Rs i + Rs j < R := sorry

/-- The Theorem specialized to one ball: only the volume condition remains. -/
theorem reading_one_ball (n : ℕ) (hn : 3 ≤ n) (R R₁ : ℝ) (hR : 0 < R) (hR₁ : 0 < R₁) :
    SymplecticPacking n 1 R (fun _ => R₁) ↔ R₁ ^ n < R ^ n := sorry

end

end ReaderA

/-
Ambiguities and choices.

* Space: `ℂⁿ` as `Fin n → ℂ`, a real normed space; smoothness and derivatives are over `ℝ`.
  `ω₀(u, v) = ∑ (Re u_j · Im v_j − Im u_j · Re v_j)`, i.e. `∑ dx_j ∧ dy_j` with `z = x + i y`.
* Ball of capacity `R`: `{z | π ∑ ‖z_j‖² ≤ R}` (closed). The target is `interior` of the closed
  ball of capacity `R` (Mathlib's topological interior, the literal `Int`; it equals the set
  with strict inequality since `R > 0`).
* Symplectic embedding of a closed ball: an open set `U ⊇ B`, a map `f` that is `C^∞` on `U`
  (`ContDiffOn ℝ ∞`, with `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, i.e. smooth, not analytic),
  injective on `U`, and with `ω₀(Df u, Df v) = ω₀(u, v)` at every point of `U` (equivalently
  `Dfᵀ J Df = J`). Because `f` is smooth on the open set `U`, `fderiv ℝ f z` is the genuine
  derivative for `z ∈ U` (no junk zero). I do not separately require the derivative to be
  invertible or `f` to be an open embedding: `ω₀` is nondegenerate, so a derivative preserving
  it is injective, hence invertible (equal finite dimensions); then an injective local
  diffeomorphism on an open set is an open embedding onto its image.
* Target containment: I require `f` to map all of `U` into `Int B(R)` (the embedding is a map
  into the target). The text only speaks of the compact images; since `f(B)` is a compact
  subset of the open target and `f` is continuous, `U` can always be shrunk so that `f(U)`
  lies in the target, so the two readings agree.
* Disjointness: only the images of the closed balls are required pairwise disjoint, as the
  text says ("the compact images of the closed balls must be pairwise disjoint"); the
  neighborhoods' images need not be disjoint (by compactness one could shrink them to be).
* Indexing: `k` balls are indexed by `Fin k`, capacities `Rs : Fin k → ℝ`. The Theorem states
  the pairwise condition for `1 ≤ i < j ≤ k` (here `i < j` in `Fin k`); the abstract uses
  `i ≠ j`; these are equivalent by symmetry, and each is stated where it appears.
* Powers `R_i^n` use natural-number exponents (`Monoid.npow`), no `rpow`.
* Quantifiers: integers `n ≥ 3`, `k ≥ 1` are natural numbers with these bounds; `R > 0` and
  every `R_i > 0`.
* The "only if" direction is stated with the same hypotheses as the Theorem (the necessity
  argument in the text does not seem to use `n ≥ 3`, but I keep the stated hypotheses).
* One ball: the vacuity of the pairwise condition for `k = 1` is stated literally, plus the
  specialization of the Theorem to `k = 1`.
* Junk values: no division, no ℕ subtraction, no `deriv` of non-differentiable functions
  (derivatives only at points of the open set where `f` is smooth).
-/
