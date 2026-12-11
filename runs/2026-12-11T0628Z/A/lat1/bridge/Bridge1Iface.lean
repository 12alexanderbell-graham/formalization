import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1): definitional bridges between Anthropic's frozen definitions and readers A and B

Run 2026-12-11T0628Z (auditor). Each statement says that a frozen notion (`PaperDefs/P01/Notions.lean`,
`PaperDefs/Common/Lattices.lean` at Anthropic's pin 6bb031d7) is the same as the blind reader's notion of the same
printed object (Theorems 1.1, 1.4 (a)-(d), Corollary 1.5 of paper 1). A false statement here would be a meaning
gap between the frozen statement and the paper as read blind.

Conventions: the frozen side writes a dual vector by the integers `n = b(y, e_i)`; `dualVector G n = G⁻¹ n` gives
the readers' rational coordinates. The frozen input size is `κ` words of 64 bits; the readers' is `β` bits. -/

open QL QL.P01 Matrix

namespace Bridge1

/-! ## 1. The Gram matrix of an integral lattice -/

theorem gram_A {m : ℕ} (G : Square m) : IsGramMatrix G ↔ ReaderLat1A.IsPosDefQ (ReaderLat1A.Gq G) := by
  sorry

theorem gram_B {m : ℕ} (G : Square m) : IsGramMatrix G ↔ ReaderLat1B.IntGram G := by
  sorry

/-! ## 2. Theorem 1.1: a lattice isometric to `ℤ^m`, and an orthonormal basis -/

theorem iso_A {m : ℕ} (G : Square m) :
    (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) ↔ ∃ U : Square m, IsUnit U.det ∧ Uᵀ * G * U = 1 := by
  sorry

theorem iso_B {m : ℕ} (G : Square m) :
    (∃ B : Square m, IsUnit B ∧ G = Bᵀ * B) ↔ ∃ V : Square m, IsUnit V ∧ Vᵀ * G * V = 1 := by
  sorry

theorem isoOut_A {m : ℕ} (G U : Square m) :
    (IsUnit U ∧ Uᵀ * G * U = 1) ↔ (IsUnit U.det ∧ Uᵀ * G * U = 1) := by
  sorry

/-! ## 3. Dual vectors, and the integers `b(y, e_i)` -/

theorem dual_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    y ∈ ReaderLat1A.dualSet (ReaderLat1A.Gq G) ↔ ∃ n, dualVector G n = y := by
  sorry

theorem dual_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (y : Fin m → ℚ) :
    ReaderLat1B.InDual G y ↔ ∃ n, dualVector G n = y := by
  sorry

theorem dualInj {m : ℕ} (G : Square m) (hG : IsGramMatrix G) : Function.Injective (dualVector G) := by
  sorry

theorem coords_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (n : Fin m → ℤ) :
    ReaderLat1A.dualCoords (ReaderLat1A.Gq G) (dualVector G n) = n := by
  sorry

theorem decPairing_B {m : ℕ} (G : Square m) (l : List ℕ) :
    ReaderLat1B.decPairing G l = (ReaderLat1B.decIntVec m l).map (dualVector G) := by
  sorry

/-! ## 4. Theorem 1.4 (a): a full-rank set in the dual lattice of norm at most `12 m` -/

theorem short_A {m : ℕ} (hm : 1 ≤ m) (G X : Square m) (hG : IsGramMatrix G) :
    IsShortDualSet G X ↔
      ReaderLat1A.IsFullRankIn (ReaderLat1A.dualSet (ReaderLat1A.Gq G)) (fun i => dualVector G (X i)) ∧
        ReaderLat1A.famNorm (ReaderLat1A.Gq G) (fun i => dualVector G (X i)) ≤ 12 * m := by
  sorry

theorem short_B {m : ℕ} (hm : 1 ≤ m) (G X : Square m) (hG : IsGramMatrix G) :
    IsShortDualSet G X ↔
      ReaderLat1B.FullRankDual G (fun i => dualVector G (X i)) ∧
        ReaderLat1B.famNorm G (fun i => dualVector G (X i)) ≤ 12 * (m : ℝ) := by
  sorry

/-! ## 5. Theorem 1.4 (b): distance less than `1/2` -/

theorem dist_A {m : ℕ} (G : Square m) (t : Fin m → ℚ) (v : Fin m → ℤ) :
    squaredDistance G t v < 1 / 4 ↔ ReaderLat1A.nrm (ReaderLat1A.Gq G) (ReaderLat1A.zq v - t) < 1 / 2 := by
  sorry

theorem dist_B {m : ℕ} (G : Square m) (t : Fin m → ℚ) (v : Fin m → ℤ) :
    squaredDistance G t v < 1 / 4 ↔ ReaderLat1B.vnorm G ((fun i => (v i : ℚ)) - t) < 1 / 2 := by
  sorry

/-! ## 6. Theorem 1.4 (c), Corollary 1.5: the condition (Width) on `Σ` -/

theorem width_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ) (ε : ℚ) :
    IsWideEnough G Sigma ε ↔ ReaderLat1A.IsSigma (ReaderLat1A.Gq G) Sigma ∧ ReaderLat1A.WidthCond Sigma ε := by
  sorry

theorem width_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ) (ε : ℚ) :
    IsWideEnough G Sigma ε ↔ ReaderLat1B.SigmaOK G Sigma ∧ ReaderLat1B.Width G Sigma ε := by
  sorry

/-! ## 7. Theorem 1.4 (c), Corollary 1.5: a sample within statistical distance `ε` of the discrete Gaussian -/

theorem samples_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ)
    (hS : (G.map Int.cast * Sigma).PosDef) (c : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε)
    (p : (Fin m → ℤ) → ENNReal) (hp : ∑' n, p n = 1) :
    Samples (gaussian G Sigma c) ε (probOf p) ↔
      ReaderLat1A.statDist (pushA G p) (ReaderLat1A.discGauss (ReaderLat1A.Gq G) Sigma c) ≤ ENNReal.ofReal ε := by
  sorry

theorem samples_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ)
    (hS : (G.map Int.cast * Sigma).PosDef) (c : Fin m → ℚ) (ε : ℚ) (hε : 0 < ε)
    (p : (Fin m → ℤ) → ENNReal) (hp : ∑' n, p n = 1) :
    Samples (gaussian G Sigma c) ε (probOf p) ↔
      ReaderLat1B.tvd (pushB G p) (ReaderLat1B.gaussLaw G Sigma c) ≤ ENNReal.ofReal ε := by
  sorry

/-! ## 8. Theorem 1.4 (d): unimodular summands -/

theorem summands_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreUnimodularSummands G l ↔
      (∀ vs ∈ l, ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (ReaderLat1A.latSub m) (ReaderLat1A.spanOf vs) ∧
          ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) (ReaderLat1A.spanOf vs)) ∧
        l.Pairwise fun vs ws => ∀ u ∈ ReaderLat1A.spanOf vs, ∀ w ∈ ReaderLat1A.spanOf ws,
          ReaderLat1A.bil (ReaderLat1A.Gq G) u w = 0 := by
  sorry

theorem allSummands_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreAllUnimodularSummands G l ↔
      {P : AddSubgroup (Fin m → ℚ) | ∃ vs ∈ l, P = ReaderLat1A.spanOf vs} =
        {P | ReaderLat1A.orthSummand (ReaderLat1A.Gq G) (ReaderLat1A.latSub m) P ∧
          ReaderLat1A.IsUnimodularLat (ReaderLat1A.Gq G) P ∧ ReaderLat1A.IsIndecomposable (ReaderLat1A.Gq G) P} := by
  sorry

theorem summands_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreUnimodularSummands G l ↔
      ∀ i j (hi : i < l.length) (hj : j < l.length), ReaderLat1B.IsUnimodSummand G (ReaderLat1B.spanOf l[i]) ∧
        (i ≠ j → ReaderLat1B.OrthSubs G (ReaderLat1B.spanOf l[i]) (ReaderLat1B.spanOf l[j])) := by
  sorry

theorem allSummands_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (l : List (List (Fin m → ℤ))) :
    AreAllUnimodularSummands G l ↔
      {P | ∃ B ∈ l, P = ReaderLat1B.spanOf B} = {P | ReaderLat1B.IsIndecUnimodSummand G P} := by
  sorry

/-! ## 9. The bound `T(m, β)` of (1.1), for `β = 64 κ` -/

theorem time_A (C m κ : ℕ) : runningTime C m κ = ReaderLat1A.TT C m (64 * κ) := by
  sorry

theorem time_B (C m κ : ℕ) : runningTime C m κ = ReaderLat1B.Tfun C m (64 * κ) := by
  sorry

end Bridge1
