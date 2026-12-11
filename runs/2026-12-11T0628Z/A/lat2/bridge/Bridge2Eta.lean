import Closure.Bridge2Defs

/-! # A5 paper 2 bridges: the smoothing parameter and the vectors of Theorems A and C

Writer V3 of run 2026-12-11T0628Z: `eta_A`, `eta_B`, `cover_A`, `cover_B`. -/

open QL QL.Common QL.P02 QL.Euclid Matrix

namespace Bridge2

variable {n : ℕ}

/-! ## `ev` as a linear equivalence -/

/-- `ev` as an `ℝ`-linear equivalence. -/
def V3_evR (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)

/-- `ev` as a `ℤ`-linear equivalence. -/
def V3_evZ (n : ℕ) : EuclideanSpace ℝ (Fin n) ≃ₗ[ℤ] (Fin n → ℝ) := WithLp.linearEquiv 2 ℤ (Fin n → ℝ)

lemma V3_evR_coe : ⇑(V3_evR n) = (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := rfl

lemma V3_evZ_coe : ⇑(V3_evZ n) = (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := rfl

lemma V3_evR_apply (x : EuclideanSpace ℝ (Fin n)) : V3_evR n x = ev x := rfl

lemma V3_evZ_apply (x : EuclideanSpace ℝ (Fin n)) : V3_evZ n x = ev x := rfl

lemma V3_ev_inj : Function.Injective (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
  (V3_evR n).injective

lemma V3_ev_surj : Function.Surjective (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) :=
  (V3_evR n).surjective

lemma V3_eucl_ev (x : EuclideanSpace ℝ (Fin n)) : ReaderLat2A.eucl (ev x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [ReaderLat2A.eucl, ev, Real.norm_eq_abs, sq_abs]

lemma V3_vnorm_ev (x : EuclideanSpace ℝ (Fin n)) : ReaderLat2B.vnorm (ev x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [ReaderLat2B.vnorm, ReaderLat2B.vdot, ev, Real.norm_eq_abs, sq_abs, ← pow_two]

lemma V3_dot_ev (x y : EuclideanSpace ℝ (Fin n)) : ReaderLat2A.dot (ev x) (ev y) = inner ℝ x y := by
  rw [PiLp.inner_apply]
  simp [ReaderLat2A.dot, ev, RCLike.inner_apply, mul_comm]

lemma V3_vdot_eq_dot (x y : Fin n → ℝ) : ReaderLat2B.vdot x y = ReaderLat2A.dot x y := rfl

lemma V3_evRL_coe : ⇑(V3_evR n).toLinearMap = (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := rfl

lemma V3_evZL_coe : ⇑(V3_evZ n).toLinearMap = (ev : EuclideanSpace ℝ (Fin n) → Fin n → ℝ) := rfl

lemma V3_mem_span_ev {s : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)} :
    ev y ∈ Submodule.span ℝ (ev '' s) ↔ y ∈ Submodule.span ℝ s := by
  rw [← V3_evRL_coe, ← Submodule.map_span, Submodule.mem_map_equiv]
  simp [V3_evR]

lemma V3_subB_map (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    subB L = L.map (V3_evZ n).toLinearMap := by
  rw [subB, ← V3_evZL_coe, ← Submodule.map_span, Submodule.span_eq]

lemma V3_subB_coe (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    (subB L : Set (Fin n → ℝ)) = ev '' (L : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [V3_subB_map]
  simp [V3_evZ_coe]

lemma V3_mem_dual {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {L : Submodule ℤ F} {y : F} :
    y ∈ dual L ↔ y ∈ Submodule.span ℝ (L : Set F) ∧
      ∀ x ∈ L, ∃ z : ℤ, inner ℝ y x = (z : ℝ) := by
  rw [dual, Submodule.mem_inf, Submodule.restrictScalars_mem,
    LinearMap.BilinForm.mem_dualSubmodule]
  refine and_congr Iff.rfl ⟨fun h x hx => ?_, fun h x hx => ?_⟩
  · obtain ⟨z, hz⟩ := Submodule.mem_one.1 (h x hx)
    exact ⟨z, by simpa using hz.symm⟩
  · obtain ⟨z, hz⟩ := h x hx
    exact Submodule.mem_one.2 ⟨z, by simpa using hz.symm⟩

/-! ## The dual set, transported -/

lemma V3_dualSet_image (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) =
      ev '' (dual L : Set (EuclideanSpace ℝ (Fin n))) := by
  ext w
  obtain ⟨y, rfl⟩ := V3_ev_surj w
  simp only [ReaderLat2A.dualSet, Set.mem_setOf_eq, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨hs, hp⟩
    refine ⟨y, ?_, rfl⟩
    rw [V3_mem_dual]
    refine ⟨V3_mem_span_ev.1 hs, fun x hx => ?_⟩
    obtain ⟨z, hz⟩ := hp (ev x) ⟨x, hx, rfl⟩
    exact ⟨z, by rwa [← V3_dot_ev]⟩
  · rintro ⟨y', hy', hw⟩
    obtain rfl := V3_ev_inj hw
    rw [V3_mem_dual] at hy'
    refine ⟨V3_mem_span_ev.2 hy'.1, ?_⟩
    rintro x ⟨x', hx', rfl⟩
    obtain ⟨z, hz⟩ := hy'.2 x' hx'
    exact ⟨z, by rwa [V3_dot_ev]⟩

/-! ## Discreteness -/

lemma V3_discrete_of_le {F : Type*} [NormedAddCommGroup F] {L M : Submodule ℤ F}
    (h : L ≤ M) (hM : DiscreteTopology M) : DiscreteTopology L := by
  have := hM
  exact DiscreteTopology.of_continuous_injective (f := fun x : L => (⟨(x : F), h x.2⟩ : M))
    (continuous_subtype_val.subtype_mk _)
    (fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab))

lemma V3_indep_iff {k : ℕ} (v : Fin k → RatVector n) :
    LinearIndependent ℝ (rvs v) ↔ LinearIndependent ℚ v := by
  have : rvs v = fun i => (algebraMap ℚ ℝ) ∘ v i := by
    funext i j; simp [rvs, rv]
  rw [this, linearIndependent_algebraMap_comp_iff]

lemma V3_ev_toSpace (v : RatVector n) : ev (toSpace v) = rv v := rfl

lemma V3_toSpace_eq (v : RatVector n) : toSpace v = (V3_evR n).symm (rv v) := rfl

lemma V3_indep_space {k : ℕ} {v : Fin k → RatVector n} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℝ (fun i => toSpace (v i) : Fin k → EuclideanSpace ℝ (Fin n)) := by
  have h := ((V3_indep_iff v).2 hv).map' (V3_evR n).symm.toLinearMap
    (LinearMap.ker_eq_bot.2 (V3_evR n).symm.injective)
  exact h

lemma V3_discrete_latticeOf (B : RatMatrix n n) (hB : HasIndependentColumns B) :
    DiscreteTopology (latticeOf B) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
    have : Subsingleton (latticeOf B) := inferInstance
    infer_instance
  · haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    have hli : LinearIndependent ℝ
        (fun j => toSpace (B.col j) : Fin n → EuclideanSpace ℝ (Fin n)) := V3_indep_space hB
    let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
    have hbr : ⇑b = fun j => toSpace (B.col j) :=
      coe_basisOfLinearIndependentOfCardEqFinrank hli _
    have hlat : latticeOf B = Submodule.span ℤ (Set.range b) := by rw [hbr]; rfl
    rw [hlat]
    infer_instance

lemma V3_inner_eq_zero {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {s : Set F} {y : F} (hy : y ∈ Submodule.span ℝ s) (h : ∀ z ∈ s, inner ℝ y z = (0 : ℝ)) :
    y = 0 := by
  have key : ∀ w ∈ Submodule.span ℝ s, inner ℝ y w = (0 : ℝ) := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem z hz => exact h z hz
    | zero => simp
    | add a b _ _ ha hb => simp [inner_add_right, ha, hb]
    | smul c a _ ha => simp [inner_smul_right, ha]
  exact inner_self_eq_zero (𝕜 := ℝ).1 (key y hy)

lemma V3_discrete_dual {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (L : Submodule ℤ F) (hL : DiscreteTopology L) :
    DiscreteTopology (dual L) := by
  have := hL
  classical
  let ι := Module.Free.ChooseBasisIndex ℤ L
  let bb : Module.Basis ι ℤ L := Module.Free.chooseBasis ℤ L
  haveI : Fintype ι := inferInstance
  set x : ι → F := fun i => (bb i : F) with hx
  have hspan : Submodule.span ℤ (Set.range x) = L := by
    have h0 := congrArg (Submodule.map L.subtype) bb.span_eq
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at h0
    rw [← h0, hx]
    congr 1
    rw [← Set.range_comp]
    rfl
  set T : F →ₗ[ℝ] (ι → ℝ) := LinearMap.pi fun i => (innerₗ F).flip (x i) with hT
  have hTa : ∀ y : F, T y = fun i => inner ℝ y (x i) := fun y => rfl
  have hmem : ∀ y ∈ dual L, T y ∈ Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
    intro y hy
    rw [V3_mem_dual] at hy
    choose z hz using fun i => hy.2 (x i) (hspan ▸ Submodule.subset_span (Set.mem_range_self i))
    rw [Submodule.mem_span_range_iff_exists_fun ℤ]
    refine ⟨z, ?_⟩
    funext j
    rw [hTa, Finset.sum_apply]
    show _ = inner ℝ y (x j)
    rw [hz j]
    simp [Pi.single_apply]
  have hinj : Function.Injective (fun y : dual L => (⟨T y, hmem y y.2⟩ :
      Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)))) := by
    intro a b hab
    have h1 : T (a : F) = T (b : F) := congrArg Subtype.val hab
    have hsp : Submodule.span ℝ (L : Set F) = Submodule.span ℝ (Set.range x) := by
      rw [← hspan]
      exact Submodule.span_span_of_tower ℤ ℝ _
    have h2 : (a : F) - (b : F) ∈ Submodule.span ℝ (Set.range x) := by
      rw [← hsp]
      have ha := (V3_mem_dual.1 a.2).1
      have hb := (V3_mem_dual.1 b.2).1
      exact sub_mem ha hb
    refine Subtype.ext (sub_eq_zero.1 (V3_inner_eq_zero h2 ?_))
    rintro z ⟨i, rfl⟩
    have : (T (a : F)) i = (T (b : F)) i := by rw [h1]
    rw [hTa, hTa] at this
    simp only [inner_sub_left]
    simpa using sub_eq_zero.2 this
  exact DiscreteTopology.of_continuous_injective
    ((T.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _) hinj

/-! ## Gaussian sums over the dual converge -/

lemma V3_exp_le_pow {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    Real.exp (-u) ≤ ((k : ℝ) / u) ^ k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : (u / k) ^ k ≤ Real.exp u := by
    calc (u / k) ^ k ≤ (u / k + 1) ^ k := by
          gcongr
          linarith
      _ ≤ (Real.exp (u / k)) ^ k := by
          gcongr
          exact Real.add_one_le_exp _
      _ = Real.exp u := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
  have h2 : (0 : ℝ) < (u / k) ^ k := by positivity
  rw [Real.exp_neg]
  calc (Real.exp u)⁻¹ ≤ ((u / k) ^ k)⁻¹ := by
        exact inv_anti₀ h2 h1
    _ = ((k : ℝ) / u) ^ k := by rw [← inv_pow, inv_div]

lemma V3_exp_neg_sq_le {a t : ℝ} (ha : 0 < a) (ht : 0 < t) {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-(a * t ^ 2)) ≤ ((k : ℝ) / a) ^ k * (t⁻¹) ^ (2 * k) := by
  refine (V3_exp_le_pow hk (u := a * t ^ 2) (by positivity)).trans_eq ?_
  have h : (k : ℝ) / (a * t ^ 2) = ((k : ℝ) / a) * (t⁻¹) ^ 2 := by
    field_simp
  rw [h, mul_pow, ← pow_mul]

lemma V3_summable_exp {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (D : Submodule ℤ F) (hD : DiscreteTopology D) {a : ℝ} (ha : 0 < a) :
    Summable (fun y : ((D : Set F) \ {0} : Set F) => Real.exp (-(a * ‖(y : F)‖ ^ 2))) := by
  have := hD
  set k := Module.finrank ℤ D + 1 with hk
  have hlt : Module.finrank ℤ D < 2 * k := by omega
  have hs := ZLattice.summable_norm_pow_inv D (2 * k) hlt
  have hinj : Function.Injective
      (fun y : ((D : Set F) \ {0} : Set F) => (⟨(y : F), y.2.1⟩ : D)) :=
    fun p q hpq => Subtype.ext (by simpa using congrArg (fun z : D => (z : F)) hpq)
  have h2 := (hs.mul_left (((k : ℝ) / a) ^ k)).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ => Real.exp_nonneg _) (fun y => ?_) h2
  have ht : 0 < ‖(y : F)‖ := by
    have hne : (y : F) ≠ 0 := by simpa using y.2.2
    simpa using hne
  exact V3_exp_neg_sq_le ha ht (by omega)

/-! ## The smoothing parameter -/

lemma V3_ev_eq_zero {y : EuclideanSpace ℝ (Fin n)} : ev y = 0 ↔ y = 0 := by
  rw [← V3_evR_apply]
  exact map_eq_zero_iff _ (V3_evR n).injective

lemma V3_vnorm_eq_eucl (x : Fin n → ℝ) : ReaderLat2B.vnorm x = ReaderLat2A.eucl x := by
  simp [ReaderLat2B.vnorm, ReaderLat2B.vdot, ReaderLat2A.eucl, pow_two]

/-- The dual of `L` without `0`, transported to reader A's index type. -/
noncomputable def V3_eqv (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    (((dual L : Set (EuclideanSpace ℝ (Fin n))) \ {0} : Set (EuclideanSpace ℝ (Fin n)))) ≃
      {w : Fin n → ℝ //
        w ∈ ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) ∧ w ≠ 0} :=
  Equiv.subtypeEquiv (V3_evR n).toEquiv (fun y => by
    rw [V3_dualSet_image]
    simp only [Set.mem_diff, Set.mem_singleton_iff, SetLike.mem_coe, LinearEquiv.coe_toEquiv,
      V3_evR_apply, Set.mem_image, ne_eq, V3_ev_eq_zero]
    refine and_congr ⟨fun h => ⟨y, h, rfl⟩, ?_⟩ Iff.rfl
    rintro ⟨y', hy', hyy⟩
    obtain rfl := V3_ev_inj hyy
    exact hy')

lemma V3_flatness_eq (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL : DiscreteTopology L)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal (flatness L s) =
      ReaderLat2A.dualMass (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) s := by
  have hD := V3_discrete_dual L hL
  have hw : ∀ y : EuclideanSpace ℝ (Fin n),
      gaussianWeight (1 / s) y = Real.exp (-(Real.pi * s ^ 2 * ‖y‖ ^ 2)) := by
    intro y
    rw [gaussianWeight]
    congr 1
    have : s ≠ 0 := hs.ne'
    field_simp
  have hsum : Summable (fun y : ((dual L : Set (EuclideanSpace ℝ (Fin n))) \ {0} :
      Set (EuclideanSpace ℝ (Fin n))) => gaussianWeight (1 / s) (y : EuclideanSpace ℝ (Fin n))) := by
    simp only [hw]
    exact V3_summable_exp (dual L) hD (by positivity)
  have htr := Equiv.tsum_eq (V3_eqv L)
    (fun w : {w : Fin n → ℝ //
        w ∈ ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) ∧ w ≠ 0} =>
      ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * ReaderLat2A.eucl w.1 ^ 2)))
  rw [flatness, gaussianMass,
    ENNReal.ofReal_tsum_of_nonneg (fun y => by rw [hw]; exact Real.exp_nonneg _) hsum,
    ReaderLat2A.dualMass, ← htr]
  refine tsum_congr fun y => ?_
  congr 1
  rw [hw]
  have he : ReaderLat2A.eucl (((V3_eqv L) y : Fin n → ℝ)) =
      ‖(y : EuclideanSpace ℝ (Fin n))‖ := by
    show ReaderLat2A.eucl (ev _) = _
    rw [V3_eucl_ev]
  rw [he]
  ring_nf

theorem eta_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL : L ≤ latticeOf B) (ε : ℝ) (hε : 0 < ε) :
    smoothingParameter ε L = ReaderLat2A.smoothing ε (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by
  have hLd : DiscreteTopology L := V3_discrete_of_le hL (V3_discrete_latticeOf B hB)
  rw [smoothingParameter, ReaderLat2A.smoothing]
  refine congrArg sInf (Set.ext fun s => ?_)
  simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← V3_flatness_eq L hLd h1]
    exact ENNReal.ofReal_le_ofReal h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [← V3_flatness_eq L hLd h1] at h2
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 h2

lemma V3_dualIn_eq (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) :
    ReaderLat2B.dualIn (subB L) =
      ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) := by
  have h := V3_subB_coe L
  ext w
  simp only [ReaderLat2B.dualIn, ReaderLat2A.dualSet, Set.mem_setOf_eq, V3_vdot_eq_dot,
    ← SetLike.mem_coe, h]

theorem eta_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B)
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (hL : L ≤ latticeOf B) (ε : ℝ) (hε : 0 < ε) :
    smoothingParameter ε L = ReaderLat2B.eta ε (subB L) := by
  rw [eta_A B hB L hL ε hε, ReaderLat2A.smoothing, ReaderLat2B.eta]
  refine congrArg sInf (Set.ext fun s => ?_)
  simp only [Set.mem_setOf_eq]
  refine and_congr Iff.rfl ?_
  have htr := Equiv.tsum_eq
    (Equiv.subtypeEquivRight (fun w : Fin n → ℝ => by rw [V3_dualIn_eq] :
      ∀ w : Fin n → ℝ, (w ∈ ReaderLat2B.dualIn (subB L) ∧ w ≠ 0) ↔
        (w ∈ ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) ∧ w ≠ 0)))
    (fun w : {w : Fin n → ℝ //
        w ∈ ReaderLat2A.dualSet (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) ∧ w ≠ 0} =>
      ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * ReaderLat2A.eucl w.1 ^ 2)))
  have key : (∑' w : {w : Fin n → ℝ // w ∈ ReaderLat2B.dualIn (subB L) ∧ w ≠ 0},
      ENNReal.ofReal (Real.exp (-Real.pi * s ^ 2 * ReaderLat2B.vnorm w.1 ^ 2)))
      = ReaderLat2A.dualMass (ev '' (L : Set (EuclideanSpace ℝ (Fin n)))) s := by
    rw [ReaderLat2A.dualMass, ← htr]
    refine tsum_congr fun w => ?_
    rw [V3_vnorm_eq_eucl]
    rfl
  rw [key]

/-! ## Transport of the lattice of a basis and of the spans of short vectors -/

lemma V3_evZ_symm_ev (x : EuclideanSpace ℝ (Fin n)) : (V3_evZ n).symm (ev x) = x := rfl

lemma V3_mem_subB {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} :
    ev x ∈ subB L ↔ x ∈ L := by
  rw [V3_subB_map, Submodule.mem_map_equiv, V3_evZ_symm_ev]

lemma V3_subB_mono {L M : Submodule ℤ (EuclideanSpace ℝ (Fin n))} (h : L ≤ M) :
    subB L ≤ subB M := by
  rw [V3_subB_map, V3_subB_map]
  exact Submodule.map_mono h

/-- The pullback of a submodule of the readers' space. -/
noncomputable def V3_pull (N : Submodule ℤ (Fin n → ℝ)) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  N.comap (V3_evZ n).toLinearMap

lemma V3_mem_pull {N : Submodule ℤ (Fin n → ℝ)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ V3_pull N ↔ ev x ∈ N := Iff.rfl

lemma V3_subB_pull (N : Submodule ℤ (Fin n → ℝ)) : subB (V3_pull N) = N := by
  rw [V3_subB_map, V3_pull]
  exact Submodule.map_comap_eq_of_surjective (V3_evZ n).surjective N

lemma V3_mem_latOf {B : RatMatrix n n} {x : EuclideanSpace ℝ (Fin n)} :
    ev x ∈ ReaderLat2A.latOf B ↔ x ∈ latticeOf B := by
  have key : ∀ (z : Fin n → ℤ) (i : Fin n),
      ev (∑ j, z j • toSpace (B.col j)) i = ∑ j, (B i j : ℝ) * (z j : ℝ) := by
    intro z i
    have h1 : ev (∑ j, z j • toSpace (B.col j)) = ∑ j, z j • (rv (B.col j)) := by
      rw [← V3_evZ_apply, map_sum]
      simp [V3_evZ_apply, V3_ev_toSpace]
    rw [h1, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [rv, zsmul_eq_mul, mul_comm]
  rw [latticeOf, spannedLattice, Submodule.mem_span_range_iff_exists_fun ℤ]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨z, ?_⟩
    apply V3_ev_inj
    funext i
    rw [key z i]
    exact (hz i).symm
  · rintro ⟨z, hz⟩
    exact ⟨z, fun i => by rw [← hz, key z i]⟩

lemma V3_latt_eq (B : RatMatrix n n) : ReaderLat2B.latt B = subB (latticeOf B) := by
  rw [ReaderLat2B.latt, V3_subB_map, latticeOf, spannedLattice, Submodule.map_span]
  congr 1
  rw [← Set.range_comp]
  rfl

lemma V3_mem_latt {B : RatMatrix n n} {x : EuclideanSpace ℝ (Fin n)} :
    ev x ∈ ReaderLat2B.latt B ↔ x ∈ latticeOf B := by
  rw [V3_latt_eq, V3_mem_subB]

lemma V3_rvs_ev {k : ℕ} (v : Fin k → RatVector n) (i : Fin k) : rvs v i = ev (toSpace (v i)) := rfl

lemma V3_eucl_rvs {k : ℕ} (v : Fin k → RatVector n) (i : Fin k) :
    ReaderLat2A.eucl (rvs v i) = ‖toSpace (v i)‖ := by
  rw [V3_rvs_ev, V3_eucl_ev]

lemma V3_mem_spanOfShort {v : Fin n → RatVector n} {r : ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) r ↔
      ev x ∈ Submodule.span ℝ (rvs v '' {i | ReaderLat2A.eucl (rvs v i) ≤ r}) := by
  have hs : {i | ReaderLat2A.eucl (rvs v i) ≤ r} = {i | ‖toSpace (v i)‖ ≤ r} := by
    ext i; rw [Set.mem_setOf_eq, Set.mem_setOf_eq, V3_eucl_rvs]
  rw [Euclid.spanOfShort, hs, show rvs v = ev ∘ (fun i => toSpace (v i)) from rfl,
    Set.image_comp, V3_mem_span_ev]

lemma V3_setB_eq (v : Fin n → RatVector n) (r : ℝ) :
    {y : Fin n → ℝ | ∃ i, rvs v i = y ∧ ReaderLat2B.vnorm (rvs v i) ≤ r}
      = rvs v '' {i | ReaderLat2A.eucl (rvs v i) ≤ r} := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_image, V3_vnorm_eq_eucl]
  exact ⟨fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩, fun ⟨i, h1, h2⟩ => ⟨i, h2, h1⟩⟩

/-! ## The filtration by minima (Definition 1.2) -/

lemma V3_filt_A (B : RatMatrix n n) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔
      ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) (rvs v) γ := by
  constructor
  · rintro ⟨⟨hmem, hind⟩, hsp⟩
    refine ⟨(V3_indep_iff v).2 hind, fun i => ?_, fun x hx => ?_⟩
    · rw [V3_rvs_ev]
      exact V3_mem_latOf.2 (hmem i)
    · obtain ⟨y, rfl⟩ := V3_ev_surj x
      have h := hsp y (V3_mem_latOf.1 hx)
      rw [V3_mem_spanOfShort] at h
      rwa [V3_eucl_ev]
  · rintro ⟨hind, hmem, hsp⟩
    refine ⟨⟨fun i => ?_, (V3_indep_iff v).1 hind⟩, fun x hx => ?_⟩
    · exact V3_mem_latOf.1 (by rw [← V3_rvs_ev]; exact hmem i)
    · rw [V3_mem_spanOfShort]
      have h := hsp (ev x) (V3_mem_latOf.2 hx)
      rwa [V3_eucl_ev] at h

lemma V3_filt_B (B : RatMatrix n n) (γ : ℝ) (v : Fin n → RatVector n) :
    (MinimaFiltration n γ).IsSolution B v ↔
      ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) (rvs v) γ := by
  constructor
  · rintro ⟨⟨hmem, hind⟩, hsp⟩
    refine ⟨(V3_indep_iff v).2 hind, fun i => ?_, fun x hx => ?_⟩
    · rw [V3_rvs_ev]
      exact V3_mem_latt.2 (hmem i)
    · obtain ⟨y, rfl⟩ := V3_ev_surj x
      have h := hsp y (V3_mem_latt.1 hx)
      rw [V3_mem_spanOfShort] at h
      rw [V3_setB_eq, V3_vnorm_ev]
      exact h
  · rintro ⟨hind, hmem, hsp⟩
    refine ⟨⟨fun i => ?_, (V3_indep_iff v).1 hind⟩, fun x hx => ?_⟩
    · exact V3_mem_latt.1 (by rw [← V3_rvs_ev]; exact hmem i)
    · rw [V3_mem_spanOfShort]
      have h := hsp (ev x) (V3_mem_latt.2 hx)
      rwa [V3_setB_eq, V3_vnorm_ev] at h

/-! ## Every sublattice lies in the span of the short vectors -/

lemma V3_cover_clause_A {B : RatMatrix n n} (hB : HasIndependentColumns B) (c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (∀ L' ≤ latticeOf B, L' ≠ ⊥ → ∀ x ∈ L',
        x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * smoothingParameter ε L')) ↔
      ReaderLat2A.SmoothCover (ReaderLat2A.latOf B) (rvs v)
        (fun L' => c * ReaderLat2A.smoothing ε L') := by
  constructor
  · intro h A' hsub hne w hw
    set L' : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
      V3_pull (AddSubgroup.toIntSubmodule A') with hL'
    have hmemL : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ L' ↔ ev y ∈ A' := fun y => Iff.rfl
    have hle : L' ≤ latticeOf B := fun y hy =>
      V3_mem_latOf.1 (hsub ((hmemL y).1 hy))
    have himg : ev '' (L' : Set (EuclideanSpace ℝ (Fin n))) = (A' : Set (Fin n → ℝ)) := by
      ext t
      refine ⟨?_, fun ht => ?_⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hmemL y).1 hy
      · obtain ⟨y, rfl⟩ := V3_ev_surj t
        exact ⟨y, (hmemL y).2 ht, rfl⟩
    have hbot : L' ≠ ⊥ := by
      obtain ⟨t, ht, ht0⟩ : ∃ t ∈ A', t ≠ 0 := by
        by_contra hc
        refine hne ((AddSubgroup.eq_bot_iff_forall A').2 fun x hx => ?_)
        by_contra hx0
        exact hc ⟨x, hx, hx0⟩
      obtain ⟨y, rfl⟩ := V3_ev_surj t
      exact (Submodule.ne_bot_iff L').2
        ⟨y, (hmemL y).2 ht, fun h => ht0 (V3_ev_eq_zero.2 h)⟩
    obtain ⟨y, rfl⟩ := V3_ev_surj w
    have h2 := h L' hle hbot y ((hmemL y).2 hw)
    rw [V3_mem_spanOfShort, eta_A B hB L' hle ε hε, himg] at h2
    exact h2
  · intro h L' hle hbot y hy
    rw [V3_mem_spanOfShort, eta_A B hB L' hle ε hε]
    have hcoe : ((subB L').toAddSubgroup : Set (Fin n → ℝ))
        = ev '' (L' : Set (EuclideanSpace ℝ (Fin n))) := by
      rw [Submodule.coe_toAddSubgroup, V3_subB_coe]
    have hsub : ((subB L').toAddSubgroup : Set (Fin n → ℝ)) ⊆ ReaderLat2A.latOf B := by
      rw [hcoe]
      rintro t ⟨u, hu, rfl⟩
      exact V3_mem_latOf.2 (hle hu)
    have hne : (subB L').toAddSubgroup ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff L').1 hbot
      intro hc
      have h3 := (AddSubgroup.eq_bot_iff_forall _).1 hc (ev u)
        ((Submodule.mem_toAddSubgroup _).2 (V3_mem_subB.2 hu))
      exact hu0 (V3_ev_eq_zero.1 h3)
    have h2 := h (subB L').toAddSubgroup hsub hne
      ((Submodule.mem_toAddSubgroup _).2 (V3_mem_subB.2 hy))
    rwa [hcoe] at h2

lemma V3_cover_clause_B {B : RatMatrix n n} (hB : HasIndependentColumns B) (c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (∀ L' ≤ latticeOf B, L' ≠ ⊥ → ∀ x ∈ L',
        x ∈ Euclid.spanOfShort (fun i => toSpace (v i)) (c * smoothingParameter ε L')) ↔
      (∀ N ≤ ReaderLat2B.latt B, N ≠ ⊥ → ∀ t ∈ N, t ∈ Submodule.span ℝ
        {y : Fin n → ℝ | ∃ i, rvs v i = y ∧
          ReaderLat2B.vnorm (rvs v i) ≤ c * ReaderLat2B.eta ε N}) := by
  constructor
  · intro h N hsub hne t ht
    set L' : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := V3_pull N with hL'
    have hmemL : ∀ y : EuclideanSpace ℝ (Fin n), y ∈ L' ↔ ev y ∈ N := fun y => Iff.rfl
    have hle : L' ≤ latticeOf B := fun y hy =>
      V3_mem_latt.1 (hsub ((hmemL y).1 hy))
    have hbot : L' ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff N).1 hne
      obtain ⟨y, rfl⟩ := V3_ev_surj u
      exact (Submodule.ne_bot_iff L').2
        ⟨y, (hmemL y).2 hu, fun hc => hu0 (V3_ev_eq_zero.2 hc)⟩
    have hNeq : subB L' = N := V3_subB_pull N
    obtain ⟨y, rfl⟩ := V3_ev_surj t
    have h2 := h L' hle hbot y ((hmemL y).2 ht)
    rw [V3_mem_spanOfShort, eta_B B hB L' hle ε hε, hNeq] at h2
    rw [V3_setB_eq]
    exact h2
  · intro h L' hle hbot y hy
    rw [V3_mem_spanOfShort, eta_B B hB L' hle ε hε]
    have hsub : subB L' ≤ ReaderLat2B.latt B := by
      rw [V3_latt_eq]
      exact V3_subB_mono hle
    have hne : subB L' ≠ ⊥ := by
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff L').1 hbot
      exact (Submodule.ne_bot_iff _).2
        ⟨ev u, V3_mem_subB.2 hu, fun hc => hu0 (V3_ev_eq_zero.1 hc)⟩
    have h2 := h (subB L') hsub hne (ev y) (V3_mem_subB.2 hy)
    rwa [V3_setB_eq] at h2

theorem cover_A {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (AllSublattices n γ c ε).IsSolution B v ↔
      ReaderLat2A.ApproxFiltration (ReaderLat2A.latOf B) (rvs v) γ ∧
        ReaderLat2A.SmoothCover (ReaderLat2A.latOf B) (rvs v)
          (fun L' => c * ReaderLat2A.smoothing ε L') :=
  and_congr (V3_filt_A B γ v) (V3_cover_clause_A hB c ε hε v)

theorem cover_B {n : ℕ} (B : RatMatrix n n) (hB : HasIndependentColumns B) (γ c ε : ℝ) (hε : 0 < ε)
    (v : Fin n → RatVector n) :
    (AllSublattices n γ c ε).IsSolution B v ↔
      ReaderLat2B.ApproxFilt (ReaderLat2B.latt B) (rvs v) γ ∧
        ReaderLat2B.SmoothCover (ReaderLat2B.latt B) (rvs v)
          (fun L' => c * ReaderLat2B.eta ε L') := by
  constructor
  · rintro ⟨hf, hc⟩
    have hf' := (V3_filt_B B γ v).1 hf
    exact ⟨hf', hf'.1, hf'.2.1, (V3_cover_clause_B hB c ε hε v).1 hc⟩
  · rintro ⟨hf, -, -, hc⟩
    exact ⟨(V3_filt_B B γ v).2 hf, (V3_cover_clause_B hB c ε hε v).2 hc⟩

end Bridge2

#print axioms Bridge2.eta_A
#print axioms Bridge2.eta_B
#print axioms Bridge2.cover_A
#print axioms Bridge2.cover_B
