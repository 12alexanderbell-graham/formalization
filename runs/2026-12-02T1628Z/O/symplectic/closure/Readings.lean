import Mathlib

/-! Target O, run 2026-12-02T1628Z: readers A, B, C of symplectic, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/symplectic/A/reading.lean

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

-- ===== reader B: runs/2026-12-02T1628Z/O/symplectic/B/reading.lean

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

-- ===== reader C: runs/2026-12-02T1628Z/O/symplectic/C/reading.lean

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
