import Mathlib

open Set

namespace ReaderB

/-- `ℂⁿ = ℝ^{2n}` with coordinates `(x, y)`, `z_j = x_j + i y_j`. -/
abbrev XY (n : ℕ) : Type := (Fin n → ℝ) × (Fin n → ℝ)

/-- The standard symplectic form `ω₀ = ∑ dx_j ∧ dy_j` as a bilinear expression on vectors:
`ω₀(u, v) = ∑_j (u_x_j v_y_j - u_y_j v_x_j)`. -/
def omega0 {n : ℕ} (u v : XY n) : ℝ :=
  ∑ j : Fin n, (u.1 j * v.2 j - u.2 j * v.1 j)

/-- The closed ball `B^{2n}(R) = {z : π ∑ |z_j|² ≤ R}` of capacity `R`. -/
def ballCap (n : ℕ) (R : ℝ) : Set (XY n) :=
  {p | Real.pi * ∑ j : Fin n, ((p.1 j) ^ 2 + (p.2 j) ^ 2) ≤ R}

/-- A symplectic embedding of the closed ball of capacity `R₁` into the interior of the ball of
capacity `R₂`, defined on an open neighborhood `U` of the source: `f` smooth (C^∞) on the open `U ⊇ ball`,
injective on `U`, `Df(p)` preserves `ω₀` at every `p ∈ U`, and the image of the closed ball lies in the
interior of the target ball. -/
def SympEmbedsBall (n : ℕ) (R₁ R₂ : ℝ) : Prop :=
  ∃ (U : Set (XY n)) (f : XY n → XY n), IsOpen U ∧ ballCap n R₁ ⊆ U ∧
    ContDiffOn ℝ ⊤ f U ∧ InjOn f U ∧
    (∀ p ∈ U, ∀ u v : XY n, omega0 (fderiv ℝ f p u) (fderiv ℝ f p v) = omega0 u v) ∧
    f '' ballCap n R₁ ⊆ interior (ballCap n R₂)

/-- A symplectic embedding of the disjoint union of the closed balls of capacities `R i`
(`i : Fin k`) into the interior of the ball of capacity `R₀`: one embedding (with its own open
neighborhood) per ball, all images of the closed balls inside the open target, and the images of the
closed balls pairwise disjoint (`i ≠ j`). Disjointness of the neighborhoods' images is not required. -/
def SympEmbedsUnion (n k : ℕ) (R₀ : ℝ) (R : Fin k → ℝ) : Prop :=
  ∃ (U : Fin k → Set (XY n)) (f : Fin k → XY n → XY n),
    (∀ i, IsOpen (U i) ∧ ballCap n (R i) ⊆ U i ∧ ContDiffOn ℝ ⊤ (f i) (U i) ∧ InjOn (f i) (U i) ∧
      (∀ p ∈ U i, ∀ u v : XY n,
        omega0 (fderiv ℝ (f i) p u) (fderiv ℝ (f i) p v) = omega0 u v) ∧
      f i '' ballCap n (R i) ⊆ interior (ballCap n R₀)) ∧
    ∀ i j, i ≠ j → Disjoint (f i '' ballCap n (R i)) (f j '' ballCap n (R j))

/-- The two obstructions: volume and pairwise (`i < j`). -/
def PackingInequalities (n k : ℕ) (R₀ : ℝ) (R : Fin k → ℝ) : Prop :=
  (∑ i, (R i) ^ n < R₀ ^ n) ∧ ∀ i j : Fin k, i < j → R i + R j < R₀

/-- The Theorem (both directions). -/
theorem readingMain (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R₀ : ℝ) (R : Fin k → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) :
    SympEmbedsUnion n k R₀ R ↔ PackingInequalities n k R₀ R := sorry

/-- The "only if" direction alone. -/
theorem readingOnlyIf (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R₀ : ℝ) (R : Fin k → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) :
    SympEmbedsUnion n k R₀ R → PackingInequalities n k R₀ R := sorry

/-- The abstract's sentence, with the pairwise condition written for `i ≠ j`. -/
theorem readingAbstract (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R₀ : ℝ) (R : Fin k → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) :
    SympEmbedsUnion n k R₀ R ↔
      ((∑ i, (R i) ^ n < R₀ ^ n) ∧ ∀ i j : Fin k, i ≠ j → R i + R j < R₀) := sorry

/-- For one ball the pairwise condition is vacuous. -/
theorem readingOneBallVacuous (R₀ : ℝ) (R : Fin 1 → ℝ) :
    ∀ i j : Fin 1, i < j → R i + R j < R₀ := by
  intro i j h
  exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- Hence for one ball the theorem says: embeds iff `R₁ⁿ < Rⁿ`. -/
theorem readingOneBall (n : ℕ) (hn : 3 ≤ n) (R₀ : ℝ) (R : Fin 1 → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) :
    SympEmbedsUnion n 1 R₀ R ↔ (R 0) ^ n < R₀ ^ n := sorry

/-!
Ambiguities and choices.
* `ℂⁿ` is `(Fin n → ℝ) × (Fin n → ℝ)` with coordinates `(x, y)`; `ω₀(u,v)` is `∑ (u_x v_y - u_y v_x)`.
  The sup norm on the product plays no role (all norms equivalent); `fderiv` is the real Fréchet
  derivative, junk only where `f` is not differentiable, but `f` is `C^∞` on the open set `U` where
  the derivative condition is asked, so `fderiv` is the true derivative.
* Capacity is `π ∑ |z_j|²`, ball is closed; "interior" is Mathlib's `interior` of the closed target.
* Embedding of a closed ball: smooth `ContDiffOn ℝ ⊤` on an open `U ⊇ ball`, injective on `U`
  (not only on the ball), `Df` preserves `ω₀` on all of `U`. I do not ask separately for invertible
  `Df` or open embedding: `ω₀` nondegenerate and `Dfᵀ J Df = J` already forces `Df` invertible, so
  `f` is a local diffeo, and with injectivity an open embedding of `U`.
* Union: `Fin k` index, one `U i` and `f i` per ball; only the images of the closed balls are required
  disjoint (as the text states: "the compact images of the closed balls must be pairwise disjoint");
  the neighborhoods' images need not be.
* Pairwise condition: `i < j` in the Theorem and the `PackingInequalities`, `i ≠ j` in the abstract;
  equivalent by symmetry (stated as given). Disjointness uses `i ≠ j`.
* The statement quantifies `n ≥ 3`, `k ≥ 1`, all positive reals; the `Fin k` family `R` is positive,
  `R₀ > 0`. Real powers are natural-number powers `R i ^ n`, no `rpow`.
-/

end ReaderB
