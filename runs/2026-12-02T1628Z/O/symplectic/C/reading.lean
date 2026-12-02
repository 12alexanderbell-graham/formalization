import Mathlib

open MeasureTheory Filter Topology

namespace ReaderC

noncomputable section

/-! Reading statements for the symplectic ball-packing family (O112).
The ambient space ℂⁿ ≅ ℝ²ⁿ is E n = (Fin n → ℝ) × (Fin n → ℝ), with z_j = x_j + i y_j and
point (x, y) = (p.1, p.2). Notes on choices are at the end. -/

/-- The real space ℝ²ⁿ with coordinates (x, y), x = p.1, y = p.2, z_j = x_j + i y_j. -/
abbrev E (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ)

/-- The standard symplectic form ω₀ = Σ_j dx_j ∧ dy_j, evaluated on vectors u, v:
ω₀(u, v) = Σ_j (u_{x_j} v_{y_j} - u_{y_j} v_{x_j}). -/
def omega (n : ℕ) (u v : E n) : ℝ :=
  ∑ j : Fin n, (u.1 j * v.2 j - u.2 j * v.1 j)

/-- The closed ball B^{2n}(R) of capacity R: π Σ_j |z_j|² ≤ R. -/
def ballR (n : ℕ) (R : ℝ) : Set (E n) :=
  {p | Real.pi * ∑ j : Fin n, (p.1 j ^ 2 + p.2 j ^ 2) ≤ R}

/-- A symplectic embedding of a closed ball (or of a set) is an injective smooth map on an
open set U with derivative preserving ω₀ at every point of U. -/
def IsSymplecticEmbeddingOn (n : ℕ) (U : Set (E n)) (f : E n → E n) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ (⊤ : ℕ∞) f U ∧ Set.InjOn f U ∧
  ∀ p ∈ U, ∀ u v : E n, omega n (fderiv ℝ f p u) (fderiv ℝ f p v) = omega n u v

/-- Symplectic embedding of a finite disjoint union of closed balls B(R_i), i : Fin k, into the
interior of B(R): one embedding f i per ball, each defined on an open neighbourhood U i of its
closed source ball, mapping that closed ball into the interior of the target ball, with the
compact images of the closed balls pairwise disjoint. -/
def PackingEmbeds (n k : ℕ) (Rs : Fin k → ℝ) (R : ℝ) : Prop :=
  ∃ (U : Fin k → Set (E n)) (f : Fin k → E n → E n),
    (∀ i, IsSymplecticEmbeddingOn n (U i) (f i)) ∧
    (∀ i, ballR n (Rs i) ⊆ U i) ∧
    (∀ i, Set.MapsTo (f i) (ballR n (Rs i)) (interior (ballR n R))) ∧
    (∀ i j : Fin k, i ≠ j →
      Disjoint (f i '' ballR n (Rs i)) (f j '' ballR n (Rs j)))

/-- Theorem (both directions): for n ≥ 3, k ≥ 1 and positive R, R_1, …, R_k, the disjoint union
embeds symplectically into Int B(R) iff Σ R_i^n < R^n and R_i + R_j < R for i < j. -/
theorem reading_symplectic_ball_packing :
    ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → ∀ (R : ℝ) (Rs : Fin k → ℝ), 0 < R → (∀ i, 0 < Rs i) →
      (PackingEmbeds n k Rs R ↔
        (∑ i : Fin k, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → Rs i + Rs j < R)) := sorry

/-- The "only if" direction alone. -/
theorem reading_symplectic_packing_only_if :
    ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → ∀ (R : ℝ) (Rs : Fin k → ℝ), 0 < R → (∀ i, 0 < Rs i) →
      PackingEmbeds n k Rs R →
        (∑ i : Fin k, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → Rs i + Rs j < R) := sorry

/-- The abstract's first sentence: for n ≥ 3, k ≥ 1 and positive capacities R_1, …, R_k, the
closed balls embed disjointly into the interior of a ball of capacity R iff the two inequalities
hold. It restates the Theorem's content with the same quantifiers. -/
theorem reading_symplectic_abstract_sentence :
    ∀ (n k : ℕ), 3 ≤ n → 1 ≤ k → ∀ (R : ℝ) (Rs : Fin k → ℝ), 0 < R → (∀ i, 0 < Rs i) →
      (PackingEmbeds n k Rs R ↔
        (∑ i : Fin k, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → Rs i + Rs j < R)) := sorry

/-- For one ball the pairwise condition is vacuous: a single closed ball of capacity R_1 embeds
into Int B(R) iff R_1^n < R^n. -/
theorem reading_symplectic_one_ball :
    ∀ (n : ℕ), 3 ≤ n → ∀ (R1 R : ℝ), 0 < R1 → 0 < R →
      (PackingEmbeds n 1 (fun _ : Fin 1 => R1) R ↔ R1 ^ n < R ^ n) := sorry

/-
Choices and ambiguities (symplectic family, O112)

1. Ambient space: ℂⁿ is identified with ℝ²ⁿ = (Fin n → ℝ) × (Fin n → ℝ), with z_j = x_j + i y_j
   and point (x, y) = (p.1, p.2). Only real coordinates are used, so no complex structure enters
   the statements except through ω₀.
2. Standard symplectic form ω₀ = Σ dx_j ∧ dy_j, written as the bilinear form omega on vectors
   (no matrix J is used). Pullback preservation is the equation
   ω₀(Df_p u, Df_p v) = ω₀(u, v) for all p ∈ U and all u, v.
3. Closed ball B^{2n}(R): {z : π Σ |z_j|² ≤ R}, as the text writes it (capacity R, radius
   sqrt(R/π)). "Interior" is Mathlib's topological interior (interior (ballR n R)), which equals
   the strict set {π Σ |z_j|² < R}.
4. Symplectic embedding of a closed ball: an injective, C^∞ (ContDiffOn with ⊤ : ℕ∞) map on an
   open set U containing the closed ball, with derivative preserving ω₀ at every point of U.
   Invertibility of Df is not assumed separately: a derivative that preserves a nondegenerate
   form is injective (if Du = 0 then ω₀(u, v) = 0 for all v, so u = 0), hence invertible, and
   the inverse function theorem makes f an open embedding onto an open image. So the stated
   conditions give an open embedding, and the open-embedding version is not needed as an extra
   hypothesis. The derivative is Mathlib's fderiv ℝ f p (junk-free: f is differentiable on U).
5. Finite disjoint union: one embedding f i per ball, indexed by Fin k. Each has its own open
   domain U i ⊇ ballR n (Rs i). Each closed source ball maps into interior (ballR n R), the open
   target. The compact images of the closed balls are pairwise disjoint: for i ≠ j,
   Disjoint (f i '' closed ball i) (f j '' closed ball j). The text says the compact images of the
   closed balls must be pairwise disjoint; it does not require the open neighbourhoods' images
   to be disjoint, so the statement does not require that.
6. Pairwise condition: indices are Fin k, the inequality R_i + R_j < R is for i < j (as the text
   writes it, 1 ≤ i < j ≤ k), while disjointness of images is written as i ≠ j (symmetric). The
   two are equivalent to the text's conditions.
7. Strict inequalities Σ R_i^n < R^n and R_i + R_j < R (open target, closed source), as in the
   text. Powers are Monoid powers with exponent n : ℕ.
8. Capacities are positive reals (0 < R, 0 < R_i) as in the text. Dimension hypothesis n ≥ 3 and
   k ≥ 1 are explicit.
9. The abstract's first sentence has the same quantifiers and conditions as the Theorem; it is
   stated as a separate theorem with identical content.
10. The volume-preservation remark is not formalized; the Theorem is a statement about symplectic
    embeddings only.
-/

end

end ReaderC
