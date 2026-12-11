import Closure.Bridge1Defs

/-! # A5 paper 1 (Part 1) bridges, writer W3: the condition (Width)

`width_A`, `width_B` (statements copied from `Bridge1Iface.lean`). Helpers are prefixed `W3_`. -/

open QL QL.P01 Matrix

namespace Bridge1

open scoped MatrixOrder

/-! ## Rational versus real positive definiteness -/

theorem W3_quad_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) (q : Fin m → ℚ) :
    star (fun i => (q i : ℝ)) ⬝ᵥ ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun i => (q i : ℝ)) =
      ((star q ⬝ᵥ (M *ᵥ q) : ℚ) : ℝ) := by
  simp [dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul]

theorem W3_herm_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    (M.map (Rat.cast : ℚ → ℝ)).IsHermitian ↔ M.IsHermitian := by
  simp only [IsHermitian, conjTranspose_eq_transpose_of_trivial]
  constructor
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    simpa using this
  · intro h
    ext i j
    have := congrFun (congrFun h i) j
    simp only [transpose_apply, map_apply] at this ⊢
    rw [this]

theorem W3_posDef_cast {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    M.PosDef ↔ (M.map (Rat.cast : ℚ → ℝ)).PosDef := by
  constructor
  · intro h
    have hH : (M.map (Rat.cast : ℚ → ℝ)).IsHermitian := (W3_herm_cast M).2 h.isHermitian
    have hsemi : (M.map (Rat.cast : ℚ → ℝ)).PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg hH fun x => ?_
      have hd : DenseRange (Pi.map fun (_ : Fin m) => (Rat.cast : ℚ → ℝ)) :=
        DenseRange.piMap fun _ => Rat.denseRange_cast
      refine hd.induction_on (p := fun x => 0 ≤ star x ⬝ᵥ ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ x)) x ?_ ?_
      · refine isClosed_le continuous_const ?_
        exact continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id)
      · intro q
        change 0 ≤ star (fun i => (q i : ℝ)) ⬝ᵥ ((M.map (Rat.cast : ℚ → ℝ)) *ᵥ fun i => (q i : ℝ))
        rw [W3_quad_cast]
        exact_mod_cast h.posSemidef.dotProduct_mulVec_nonneg q
    rw [hsemi.posDef_iff_det_ne_zero]
    have hdet : M.det ≠ 0 := ((isUnit_iff_isUnit_det M).mp h.isUnit).ne_zero
    have : (M.map (Rat.cast : ℚ → ℝ)).det = ((M.det : ℚ) : ℝ) := by
      rw [show (M.map (Rat.cast : ℚ → ℝ)) = (Rat.castHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]
      rfl
    rw [this]
    exact_mod_cast hdet
  · intro h
    refine PosDef.of_dotProduct_mulVec_pos ((W3_herm_cast M).1 h.isHermitian) fun q hq => ?_
    have hq' : (fun i => (q i : ℝ)) ≠ 0 := by
      intro h0
      apply hq
      funext i
      have := congrFun h0 i
      simpa using this
    have := h.dotProduct_mulVec_pos hq'
    rw [W3_quad_cast] at this
    exact_mod_cast this

/-! ## The real spectrum of a real matrix -/

theorem W3_spectrum {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) :
    spectrum ℝ A = {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} := by
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [Algebra.algebraMap_eq_smul_one, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

/-! ## The `G`-Rayleigh quotient of a `G`-self-adjoint matrix -/

theorem W3_quadB {m : ℕ} (B H : Matrix (Fin m) (Fin m) ℝ) (x : Fin m → ℝ) :
    (B *ᵥ x) ⬝ᵥ (H *ᵥ (B *ᵥ x)) = x ⬝ᵥ ((Bᵀ * H * B) *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x Bᵀ, vecMul_transpose]

theorem W3_rayleigh {m : ℕ} (G A : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosDef)
    (hGA : (G * A)ᵀ = G * A) :
    sSup {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G * A) *ᵥ x) / (x ⬝ᵥ G *ᵥ x)} =
      sSup {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} := by
  have hpos : ∀ x : Fin m → ℝ, x ≠ 0 → 0 < x ⬝ᵥ G *ᵥ x := fun x hx => by
    simpa using hG.dotProduct_mulVec_pos hx
  have hER : {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} ⊆
      {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G * A) *ᵥ x) / (x ⬝ᵥ G *ᵥ x)} := by
    rintro μ ⟨v, hv, hAv⟩
    refine ⟨v, hv, ?_⟩
    rw [← mulVec_mulVec, hAv, mulVec_smul, dotProduct_smul, smul_eq_mul, mul_div_assoc,
      div_self (hpos v hv).ne', mul_one]
  by_cases hm : ∃ x : Fin m → ℝ, x ≠ 0
  · obtain ⟨s, hsE, hsR⟩ : ∃ s ∈ {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v},
        ∀ r ∈ {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G * A) *ᵥ x) / (x ⬝ᵥ G *ᵥ x)}, r ≤ s := by
      obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hB
      have hGu : IsUnit G.det := (isUnit_iff_isUnit_det G).mp hG.isUnit
      have hBu : IsUnit B.det := by
        have := hGu
        rw [hB, det_mul, det_transpose] at this
        exact (IsUnit.mul_iff.mp this).2
      have hBiB : B⁻¹ * B = 1 := nonsing_inv_mul B hBu
      have hBBi : B * B⁻¹ = 1 := mul_nonsing_inv B hBu
      have hHh : (B⁻¹ᵀ * (G * A) * B⁻¹).IsHermitian := by
        rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul,
          transpose_transpose, hGA]
        simp only [Matrix.mul_assoc]
      have hHB : Bᵀ * (B⁻¹ᵀ * (G * A) * B⁻¹) * B = G * A := by
        calc Bᵀ * (B⁻¹ᵀ * (G * A) * B⁻¹) * B = (B⁻¹ * B)ᵀ * (G * A) * (B⁻¹ * B) := by
              simp only [transpose_mul, Matrix.mul_assoc]
          _ = G * A := by rw [hBiB, transpose_one, Matrix.one_mul, Matrix.mul_one]
      set H := B⁻¹ᵀ * (G * A) * B⁻¹ with hH
      let T := toEuclideanLin H
      have hT : T.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hHh
      obtain ⟨x0, hx0⟩ := hm
      have : Nontrivial (EuclideanSpace ℝ (Fin m)) := ⟨⟨WithLp.toLp 2 x0, 0, by
        intro h
        apply hx0
        simpa using congrArg WithLp.ofLp h⟩⟩
      have hev := hT.hasEigenvalue_iSup_of_finiteDimensional
      set s := ⨆ y : { y : EuclideanSpace ℝ (Fin m) // y ≠ 0 },
        RCLike.re (inner ℝ (T y) y) / ‖(y : EuclideanSpace ℝ (Fin m))‖ ^ 2 with hs
      obtain ⟨w, hw⟩ := hev.exists_hasEigenvector
      have hTw : T w = s • w := Module.End.mem_eigenspace_iff.mp hw.1
      have hw0 : w ≠ 0 := hw.2
      have hHw : H *ᵥ WithLp.ofLp w = s • WithLp.ofLp w := by
        have := congrArg WithLp.ofLp hTw
        simpa [T, toLpLin_apply] using this
      obtain ⟨v, hv⟩ : ∃ v, v = B⁻¹ *ᵥ WithLp.ofLp w := ⟨_, rfl⟩
      have hBv : B *ᵥ v = WithLp.ofLp w := by
        rw [hv, mulVec_mulVec, hBBi, one_mulVec]
      refine ⟨s, ⟨v, ?_, ?_⟩, ?_⟩
      · intro h0
        apply hw0
        rw [h0, mulVec_zero] at hBv
        have : w = WithLp.toLp 2 (WithLp.ofLp w) := rfl
        rw [this, ← hBv]
        rfl
      · have hGv' : G *ᵥ v = Bᵀ *ᵥ WithLp.ofLp w := by
          rw [hB, ← mulVec_mulVec, hBv]
        have hGv : G *ᵥ (A *ᵥ v) = s • (G *ᵥ v) := by
          have : G *ᵥ (A *ᵥ v) = Bᵀ *ᵥ (H *ᵥ (B *ᵥ v)) := by
            rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, hHB]
          rw [this, hBv, hHw, mulVec_smul, hGv']
        have hGi : G⁻¹ * G = 1 := nonsing_inv_mul G hGu
        calc A *ᵥ v = G⁻¹ *ᵥ (G *ᵥ (A *ᵥ v)) := by rw [mulVec_mulVec, hGi, one_mulVec]
          _ = s • v := by rw [hGv, mulVec_smul, mulVec_mulVec, hGi, one_mulVec]
      · rintro r ⟨x, hx, rfl⟩
        have hbdd : BddAbove (Set.range fun y : { y : EuclideanSpace ℝ (Fin m) // y ≠ 0 } =>
            RCLike.re (inner ℝ (T y) y) / ‖(y : EuclideanSpace ℝ (Fin m))‖ ^ 2) := by
          refine ⟨‖LinearMap.toContinuousLinearMap T‖, ?_⟩
          rintro _ ⟨y, rfl⟩
          exact (le_abs_self _).trans
            ((LinearMap.toContinuousLinearMap T).rayleighQuotient_le_norm (y : EuclideanSpace ℝ (Fin m)))
        have hy : (WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ (Fin m)) ≠ 0 := by
          intro h0
          apply hx
          have h1 : B *ᵥ x = 0 := by simpa using congrArg WithLp.ofLp h0
          have : B⁻¹ *ᵥ (B *ᵥ x) = x := by rw [mulVec_mulVec, hBiB, one_mulVec]
          rw [← this, h1, mulVec_zero]
        have hle := le_ciSup hbdd ⟨_, hy⟩
        have e1 : RCLike.re (inner ℝ (T (WithLp.toLp 2 (B *ᵥ x))) (WithLp.toLp 2 (B *ᵥ x))) =
            x ⬝ᵥ (G * A) *ᵥ x := by
          rw [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [T, toLpLin_apply, star_trivial]
          rw [W3_quadB, hHB]
        have e2 : ‖(WithLp.toLp 2 (B *ᵥ x) : EuclideanSpace ℝ (Fin m))‖ ^ 2 = x ⬝ᵥ G *ᵥ x := by
          rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [star_trivial]
          have := W3_quadB B 1 x
          rw [one_mulVec, Matrix.mul_one, ← hB] at this
          exact this
        simp only [e1, e2] at hle
        exact hle
    have h1 : IsGreatest {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G * A) *ᵥ x) / (x ⬝ᵥ G *ᵥ x)} s :=
      ⟨hER hsE, hsR⟩
    have h2 : IsGreatest {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} s :=
      ⟨hsE, fun r hr => hsR r (hER hr)⟩
    rw [h1.csSup_eq, h2.csSup_eq]
  · push Not at hm
    have h1 : {r | ∃ x : Fin m → ℝ, x ≠ 0 ∧ r = (x ⬝ᵥ (G * A) *ᵥ x) / (x ⬝ᵥ G *ᵥ x)} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact hx (hm x)
    have h2 : {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ A *ᵥ v = μ • v} = ∅ := by
      ext r
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨x, hx, -⟩
      exact hx (hm x)
    rw [h1, h2]

/-! ## The real matrices of `G` and `Σ` -/

theorem W3_Gr {m : ℕ} (G : Square m) (hG : IsGramMatrix G) : (G.map (Int.cast : ℤ → ℝ)).PosDef := by
  have h := (W3_posDef_cast _).mp hG
  have e : (G.map (Int.cast : ℤ → ℚ)).map (Rat.cast : ℚ → ℝ) = G.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp
  rwa [e] at h

theorem W3_GS_map {m : ℕ} (G : Square m) (S : Square m ℚ) :
    ((G.map (Int.cast : ℤ → ℚ)) * S).map (Rat.cast : ℚ → ℝ) =
      G.map (Int.cast : ℤ → ℝ) * S.map (Rat.cast : ℚ → ℝ) := by
  ext i j
  simp [mul_apply, Rat.cast_sum]

/-- The frozen positivity clause, over `ℝ`. -/
theorem W3_frozen_posDef {m : ℕ} (G : Square m) (S : Square m ℚ) :
    (G.map Int.cast * S).PosDef ↔ (G.map (Int.cast : ℤ → ℝ) * S.map (Rat.cast : ℚ → ℝ)).PosDef := by
  rw [W3_posDef_cast, W3_GS_map]

theorem W3_Gt {m : ℕ} (G : Square m) (hG : IsGramMatrix G) :
    (G.map (Int.cast : ℤ → ℝ))ᵀ = G.map (Int.cast : ℤ → ℝ) := by
  have := (W3_Gr G hG).isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this

/-- `b`-symmetry of `S` is symmetry of `G S`. -/
theorem W3_sym_iff {m : ℕ} (Gr Sr : Matrix (Fin m) (Fin m) ℝ) (hGt : Grᵀ = Gr) :
    (∀ x y : Fin m → ℝ, (Sr *ᵥ x) ⬝ᵥ Gr *ᵥ y = x ⬝ᵥ Gr *ᵥ (Sr *ᵥ y)) ↔ (Gr * Sr).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, hGt]
  have e : ∀ x y : Fin m → ℝ, (Sr *ᵥ x) ⬝ᵥ Gr *ᵥ y = x ⬝ᵥ (Srᵀ * Gr) *ᵥ y := by
    intro x y
    rw [← mulVec_mulVec, dotProduct_mulVec x Srᵀ, vecMul_transpose]
  simp only [e, mulVec_mulVec]
  constructor
  · intro h
    ext i j
    have := h (Pi.single i 1) (Pi.single j 1)
    simpa using this
  · intro h x y
    rw [h]

theorem W3_isSigma {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (S : Square m ℚ) :
    ReaderLat1A.IsSigma (ReaderLat1A.Gq G) S ↔
      (G.map (Int.cast : ℤ → ℝ) * S.map (Rat.cast : ℚ → ℝ)).PosDef := by
  have hGt := W3_Gt G hG
  have e1 : ReaderLat1A.toR (ReaderLat1A.Gq G) = G.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [ReaderLat1A.toR, ReaderLat1A.Gq]
  have e2 : ReaderLat1A.toR S = S.map (Rat.cast : ℚ → ℝ) := rfl
  have eb : ∀ (M : Matrix (Fin m) (Fin m) ℝ) (x y : Fin m → ℝ), ReaderLat1A.bilR M x y = x ⬝ᵥ M *ᵥ y := by
    intro M x y
    simp [ReaderLat1A.bilR, dotProduct, mulVec, Finset.mul_sum, mul_assoc]
  unfold ReaderLat1A.IsSigma
  simp only [e1, e2, eb]
  rw [W3_sym_iff _ _ hGt, posDef_iff_dotProduct_mulVec]
  refine and_congr_right fun _ => ?_
  simp only [star_trivial, mulVec_mulVec]

theorem W3_sigmaOK {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (S : Square m ℚ) :
    ReaderLat1B.SigmaOK G S ↔ (G.map (Int.cast : ℤ → ℝ) * S.map (Rat.cast : ℚ → ℝ)).PosDef := by
  have e : ((ReaderLat1B.Gq G) * S).map (Rat.cast : ℚ → ℝ) =
      G.map (Int.cast : ℤ → ℝ) * S.map (Rat.cast : ℚ → ℝ) := W3_GS_map G S
  unfold ReaderLat1B.SigmaOK
  rw [e]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hq := ((W3_frozen_posDef G S).mpr h).isHermitian
  have hGq := hG.isHermitian
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial] at hq hGq
  rw [transpose_mul, hGq] at hq
  exact hq

/-- Under the positivity clause, `G Σ⁻¹` is symmetric. -/
theorem W3_GSinv_symm {m : ℕ} (Gr Sr : Matrix (Fin m) (Fin m) ℝ) (hGt : Grᵀ = Gr)
    (hP : (Gr * Sr).PosDef) : (Gr * Sr⁻¹)ᵀ = Gr * Sr⁻¹ := by
  have hsym : Srᵀ * Gr = Gr * Sr := by
    have := hP.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, hGt] at this
  have hu : IsUnit (Gr * Sr).det := (isUnit_iff_isUnit_det _).mp hP.isUnit
  rw [det_mul] at hu
  have hS : IsUnit Sr.det := (IsUnit.mul_iff.mp hu).2
  calc (Gr * Sr⁻¹)ᵀ = Sr⁻¹ᵀ * Gr * (Sr * Sr⁻¹) := by
        rw [transpose_mul, hGt, mul_nonsing_inv _ hS, Matrix.mul_one]
    _ = (Sr * Sr⁻¹)ᵀ * Gr * Sr⁻¹ := by
        rw [transpose_mul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Gr Sr, ← hsym]
        simp only [Matrix.mul_assoc]
    _ = Gr * Sr⁻¹ := by rw [mul_nonsing_inv _ hS, transpose_one, Matrix.one_mul]

/-! ## The bridges -/

theorem width_A {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ) (ε : ℚ) :
    IsWideEnough G Sigma ε ↔ ReaderLat1A.IsSigma (ReaderLat1A.Gq G) Sigma ∧ ReaderLat1A.WidthCond Sigma ε := by
  rw [W3_isSigma G hG]
  unfold IsWideEnough IsWide ReaderLat1A.WidthCond ReaderLat1A.maxEig
  dsimp only
  rw [W3_frozen_posDef, W3_spectrum]
  rfl

theorem width_B {m : ℕ} (G : Square m) (hG : IsGramMatrix G) (Sigma : Square m ℚ) (ε : ℚ) :
    IsWideEnough G Sigma ε ↔ ReaderLat1B.SigmaOK G Sigma ∧ ReaderLat1B.Width G Sigma ε := by
  rw [W3_sigmaOK G hG]
  unfold IsWideEnough IsWide ReaderLat1B.Width
  dsimp only
  rw [W3_frozen_posDef, W3_spectrum]
  refine and_congr_right fun hP => ?_
  have hL : ReaderLat1B.lamMax G (ReaderLat1B.SigInv Sigma) =
      sSup {μ : ℝ | ∃ v : Fin m → ℝ, v ≠ 0 ∧ (Sigma.map (Rat.cast : ℚ → ℝ))⁻¹ *ᵥ v = μ • v} :=
    W3_rayleigh _ _ (W3_Gr G hG) (W3_GSinv_symm _ _ (W3_Gt G hG) hP)
  rw [hL]
  rfl

end Bridge1

#print axioms Bridge1.width_A
#print axioms Bridge1.width_B
