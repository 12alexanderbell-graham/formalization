import Closure.Bridge3Defs

/-! # A5 paper 3 bridges, writer W4: reader A's LWE samples, solvers, distinguishers, and Theorem C failure

Run 2026-12-11T1028Z. Proves `lweAt_A`, `finds_A`, `advLWE_A`, `failC_A` of `Bridge3Iface.lean` (statements copied
verbatim). Helper lemmas are prefixed `W4_`. -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3
theorem W4_nu1_eq (α : ℝ) (hα : 0 < α) : ReaderLat3A.nu1 α = realGaussian α := by
  have hv : (α ^ 2 / (2 * Real.pi)).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]; positivity
  unfold ReaderLat3A.nu1 realGaussian
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hv]
  congr 1
  funext x
  rw [ProbabilityTheory.gaussianPDF, ProbabilityTheory.gaussianPDFReal,
    Real.coe_toNNReal _ (by positivity)]
  congr 1
  have h1 : 2 * Real.pi * (α ^ 2 / (2 * Real.pi)) = α ^ 2 := by field_simp
  rw [h1, Real.sqrt_sq hα.le]
  congr 2
  field_simp
  ring

theorem W4_scale (c α : ℝ) : realGaussian (c * α) = (realGaussian α).map (c * ·) := by
  unfold realGaussian
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  ext1
  simp only [NNReal.coe_mul, NNReal.coe_mk]
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
  ring

theorem W4_floor_mod (N : ℕ) (hN : 0 < N) (x : ℝ) (j : ℕ) (hj : j < N) :
    (((⌊(N : ℝ) * x⌋ : ℤ) : ZMod N) = ((j : ℕ) : ZMod N)) ↔ ⌊Int.fract x * N⌋₊ = j := by
  have hf0 : 0 ≤ Int.fract x * N := mul_nonneg (Int.fract_nonneg x) (Nat.cast_nonneg N)
  have hlt : ⌊Int.fract x * N⌋₊ < N := by
    rw [Nat.floor_lt hf0]
    have := Int.fract_lt_one x
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    nlinarith
  have hx : (N : ℝ) * x = ((N * ⌊x⌋ : ℤ) : ℝ) + Int.fract x * N := by
    push_cast; rw [← Int.self_sub_floor]; ring
  have hfl : ⌊(N : ℝ) * x⌋ = N * ⌊x⌋ + (⌊Int.fract x * N⌋₊ : ℤ) := by
    rw [hx, Int.floor_intCast_add, Int.natCast_floor_eq_floor hf0]
  rw [hfl]
  push_cast
  rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hj]

theorem W4_floorLaw_outer (s c : ℝ) (S : Set ℤ) :
    (floorLaw s c).toOuterMeasure S = realGaussian s {e | ⌊c + e⌋ ∈ S} := by
  have hm : Measurable fun e : ℝ => ⌊c + e⌋ := Int.measurable_floor.comp (measurable_const_add c)
  unfold floorLaw
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, Measure.toPMF_toMeasure,
    Measure.map_apply hm MeasurableSet.of_discrete]
  rfl

theorem W4_floorLaw_outer' (s c : ℝ) (N : ℕ) (S : Set (ZMod N)) :
    (do let a ← floorLaw s c; pure (a : ZMod N) : PMF (ZMod N)).toOuterMeasure S =
      realGaussian s {e | ((⌊c + e⌋ : ℤ) : ZMod N) ∈ S} := by
  change (PMF.map (fun b : ℤ => (b : ZMod N)) (floorLaw s c)).toOuterMeasure S = _
  rw [PMF.toOuterMeasure_map_apply, W4_floorLaw_outer]
  rfl

theorem W4_meas (c : ℝ) (P : ℤ → Prop) : MeasurableSet {e : ℝ | P ⌊c + e⌋} :=
  (Int.measurable_floor.comp (measurable_const_add c)) (MeasurableSet.of_discrete (s := {n | P n}))

theorem W4_sample (q t k : ℕ) [NeZero q] (α : ℝ) (hα : 0 < α) (s a0 : Fin k → ZMod q) (j : ℕ) (hj : j < 2 ^ t) :
    ((uniformLaw (Fin k → ZMod q)).bind fun a =>
      (floorLaw (2 ^ t * α) (2 ^ t * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ t))))
        (a0, ((j : ℕ) : ZMod (2 ^ t))) =
      ((q : ℝ≥0∞) ^ k)⁻¹ * ReaderLat3A.nu1 α {e | ⌊Int.fract (((a0 ⬝ᵥ s).val : ℝ) / q + e) * 2 ^ t⌋₊ = j} := by
  rw [PMF.bind_apply, tsum_eq_single a0]
  · rw [PMF.uniformOfFintype_apply, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      W4_floorLaw_outer']
    congr 1
    · simp [ZMod.card]
    rw [W4_scale, Measure.map_apply (measurable_const_mul _), W4_nu1_eq α hα]
    · congr 1
      ext e
      simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_singleton_iff, Prod.mk.injEq, true_and]
      rw [← mul_add]
      have := W4_floor_mod (2 ^ t) (by positivity) (((a0 ⬝ᵥ s).val : ℝ) / q + e) j hj
      push_cast at this
      exact this
    · exact W4_meas _ (fun n : ℤ => ((n : ZMod (2 ^ t))) ∈ (fun b => (a0, b)) ⁻¹' {(a0, ((j : ℕ) : ZMod (2 ^ t)))})
  · intro a ha
    rw [← PMF.toOuterMeasure_apply_singleton (PMF.map _ _), PMF.toOuterMeasure_map_apply]
    have : ((fun b : ZMod (2 ^ t) => (a, b)) ⁻¹' {(a0, ((j : ℕ) : ZMod (2 ^ t)))}) = ∅ := by
      ext b; simp [ha]
    rw [this]; simp

theorem W4_lwe_prod {k m q t : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (x : Samples (ZMod q) (ZMod (2 ^ t)) m k) :
    lweTorusAt m q t α s x = ∏ i, ((uniformLaw (Fin k → ZMod q)).bind fun a =>
      (floorLaw (2 ^ t * α) (2 ^ t * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ t)))) (x.1 i, x.2 i) := by
  unfold lweTorusAt
  rw [PMF.map_apply, tsum_eq_single (fun i => (x.1 i, x.2 i))]
  · split_ifs with h
    · rfl
    · exact absurd rfl h
  · intro z hz
    rw [if_neg]
    rintro rfl
    exact hz rfl

theorem W4_inner {k q : ℕ} [NeZero q] (b s : Fin k → Fin q) :
    ReaderLat3A.innerModQ b s = ((((fun r => ((b r : ℕ) : ZMod q)) ⬝ᵥ toZMod s).val : ℕ) : ℝ) / q := by
  unfold ReaderLat3A.innerModQ
  congr 2
  rw [← ZMod.val_natCast]
  congr 1
  unfold dotProduct toZMod
  push_cast
  rfl

theorem W4_lweC {k N q t : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (s : Fin k → Fin q) (a : Fin N → Fin k → Fin q)
    (j : Fin N → Fin (2 ^ t)) :
    lweTorusAt N q t α (toZMod s) (toSamplesC a j) = ((q : ℝ≥0∞) ^ (k * N))⁻¹ *
      ∏ i, ReaderLat3A.nu1 α {e | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + e) * 2 ^ t⌋₊ = (j i : ℕ)} := by
  rw [W4_lwe_prod]
  calc _ = ∏ i : Fin N, ((q : ℝ≥0∞) ^ k)⁻¹ *
        ReaderLat3A.nu1 α {e | ⌊Int.fract (ReaderLat3A.innerModQ (a i) s + e) * 2 ^ t⌋₊ = (j i : ℕ)} :=
        Finset.prod_congr rfl fun i _ => by
          rw [W4_inner]
          exact W4_sample q t k α hα (toZMod s) (fun r => ((a i r : ℕ) : ZMod q)) (j i) (j i).isLt
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.inv_pow,
        ← pow_mul]

theorem lweAt_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (s : Fin k → Fin (2 ^ ℓq)) (a : Fin m → Fin k → Fin (2 ^ ℓq))
    (j : Fin m → Fin (2 ^ t)) :
    (lweTorusAt m (2 ^ ℓq) t α (toZMod s) (toSamplesA a j)).toReal =
      ((2 : ℝ) ^ (ℓq * k * m))⁻¹ * ∏ i, ReaderLat3A.truncProb α t (ReaderLat3A.innerModQ (a i) s) (j i) := by
  change (lweTorusAt m (2 ^ ℓq) t α (toZMod s) (toSamplesC a j)).toReal = _
  rw [W4_lweC α hα, ENNReal.toReal_mul, ENNReal.toReal_prod, ENNReal.toReal_inv, ENNReal.toReal_pow]
  congr 1
  rw [Nat.cast_pow, ENNReal.toReal_pow, Nat.cast_ofNat, ENNReal.toReal_ofNat, ← pow_mul, mul_assoc]

def W4_finZ (N : ℕ) [NeZero N] : Fin N ≃ ZMod N where
  toFun i := ((i : ℕ) : ZMod N)
  invFun z := ⟨z.val, ZMod.val_lt z⟩
  left_inv i := Fin.ext (by simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt])
  right_inv z := ZMod.natCast_zmod_val z

def W4_sampEquiv (m k q t : ℕ) [NeZero q] :
    (Fin m → Fin k → Fin q) × (Fin m → Fin (2 ^ t)) ≃ Samples (ZMod q) (ZMod (2 ^ t)) m k :=
  Equiv.prodCongr (Equiv.piCongrRight fun _ => Equiv.piCongrRight fun _ => W4_finZ q)
    (Equiv.piCongrRight fun _ => W4_finZ (2 ^ t))

theorem W4_sum_samples {β : Type} [AddCommMonoid β] {m k q t : ℕ} [NeZero q]
    (f : Samples (ZMod q) (ZMod (2 ^ t)) m k → β) : ∑ x, f x = ∑ a, ∑ j, f (toSamplesC a j) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (W4_sampEquiv m k q t) _ _ (fun p => rfl)).symm

theorem W4_sum_sec {β : Type} [AddCommMonoid β] {k N : ℕ} [NeZero N] (f : (Fin k → ZMod N) → β) :
    ∑ s, f s = ∑ s, f (toZMod s) :=
  (Fintype.sum_equiv (Equiv.piCongrRight fun _ => W4_finZ N) _ _ (fun _ => rfl)).symm

theorem W4_R {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α)
    (w : (Fin k → ZMod (2 ^ ℓq)) → Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k → ℝ≥0∞) (hw : ∀ s x, w s x ≠ ⊤) :
    (∑ s, uniformLaw (Fin k → ZMod (2 ^ ℓq)) s * ∑ x, lweTorusAt m (2 ^ ℓq) t α s x * w s x).toReal =
      solverSuccessA k m ℓq α t (fun a j s => (w (toZMod s) (toSamplesA a j)).toReal) := by
  rw [ENNReal.toReal_sum (fun s _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.2 fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hw _ _)))]
  rw [W4_sum_sec]
  unfold solverSuccessA
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hw _ _)),
    W4_sum_samples (m := m) (k := k) (q := 2 ^ ℓq) (t := t), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul]
  change _ * ((lweTorusAt m (2 ^ ℓq) t α (toZMod s) (toSamplesA a j)).toReal * _) = _
  rw [lweAt_A α hα, PMF.uniformOfFintype_apply]
  have hc : ((Fintype.card (Fin k → ZMod (2 ^ ℓq)) : ℝ≥0∞)⁻¹).toReal = ((2 : ℝ) ^ (ℓq * k))⁻¹ := by
    rw [ENNReal.toReal_inv]
    simp [ZMod.card, ← pow_mul]
  have e : toSamplesA a j = toSamplesC a j := rfl
  beta_reduce
  rw [hc, e]
  ring

theorem W4_U {k m ℓq t : ℕ} (w : Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k → ℝ≥0∞) (hw : ∀ x, w x ≠ ⊤) :
    (∑ x, uniformLaw (Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k) x * w x).toReal =
      uniformAcceptA k m ℓq t (fun a j => (w (toSamplesA a j)).toReal) := by
  rw [ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (hw _)),
    W4_sum_samples (m := m) (k := k) (q := 2 ^ ℓq) (t := t)]
  unfold uniformAcceptA
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.toReal_mul, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  have hc : (Fintype.card (Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k) : ℝ) = 2 ^ (ℓq * k * m) * 2 ^ (t * m) := by
    rw [Fintype.card_prod, show Fintype.card (Matrix (Fin m) (Fin k) (ZMod (2 ^ ℓq))) =
      Fintype.card (Fin m → Fin k → ZMod (2 ^ ℓq)) from Fintype.card_congr (Equiv.refl _)]
    simp [ZMod.card, ← pow_mul]
  rw [hc, mul_inv]
  rfl

theorem W4_pre {S : Type} (s : S) :
    (fun o : Option S => (s, o)) ⁻¹' {z : S × Option S | z.2 = some z.1} = {some s} := by
  ext o; simp

theorem finds_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α)
    (W : RandomFunction (Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k) fun _ => Fin k → ZMod (2 ^ ℓq)) :
    W.finds (uniformLaw _) (lweTorusAt m (2 ^ ℓq) t α) =
      solverSuccessA k m ℓq α t (fun a j s => (W (toSamplesA a j) (some (toZMod s))).toReal) := by
  unfold RandomFunction.finds PMF.prob
  rw [PMF.toOuterMeasure_bind_apply]
  simp only [PMF.toOuterMeasure_map_apply, W4_pre, PMF.toOuterMeasure_apply_singleton, PMF.bind_apply,
    tsum_fintype]
  exact W4_R α hα (fun s x => W x (some s)) (fun _ _ => PMF.apply_ne_top _ _)

theorem advLWE_A {k m ℓq t : ℕ} (α : ℝ) (hα : 0 < α) (T : Samples (ZMod (2 ^ ℓq)) (ZMod (2 ^ t)) m k → PMF Bool) :
    Cryptography.testAdvantage T (lweTorus k m (2 ^ ℓq) t α) (uniformLaw _) =
      |lweAcceptA k m ℓq α t (fun a j => (T (toSamplesA a j) true).toReal) -
        uniformAcceptA k m ℓq t (fun a j => (T (toSamplesA a j) true).toReal)| := by
  unfold Cryptography.testAdvantage Cryptography.signedAdvantage Cryptography.acceptProbability PMF.prob lweTorus
  rw [PMF.bind_bind, PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton]
  simp only [PMF.bind_apply, tsum_fintype]
  rw [W4_R α hα (fun _ x => T x true) (fun _ _ => PMF.apply_ne_top _ _),
    W4_U (fun x => T x true) (fun _ => PMF.apply_ne_top _ _)]
  rfl

theorem W4_mapval {Z Y : Type} [DecidableEq Y] (p : PMF Z) (f : Z → Y) (y : Y) :
    (p.map f) y = ∑' z, p z * (if f z = y then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun z => ?_
  by_cases h : f z = y
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h, mul_zero]

theorem W4_total {X Z : Type} [Fintype X] (P : PMF X) (K : X → PMF Z) (h : X → Z → Prop) [∀ x z, Decidable (h x z)] :
    (∑ x, P x * ∑' z, K x z * (if h x z then 0 else 1)) + (∑ x, P x * ∑' z, K x z * (if h x z then 1 else 0)) = 1 := by
  have key : ∀ x, ∑' z, K x z * (if h x z then 0 else 1) + ∑' z, K x z * (if h x z then 1 else 0) = 1 := by
    intro x
    rw [← ENNReal.tsum_add, ← (K x).tsum_coe]
    refine tsum_congr fun z => ?_
    split_ifs <;> simp
  rw [← Finset.sum_add_distrib]
  simp only [← mul_add, key, mul_one]
  have := P.tsum_coe
  rwa [tsum_fintype] at this

theorem W4_cols {k N q t : ℕ} [NeZero q] (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) :
    colsOf (toSamplesC a j).1ᵀ = a := by
  funext i r
  apply Fin.ext
  simp [colsOf, toSamplesC, ZMod.val_natCast, Nat.mod_eq_of_lt (a i r).isLt]

theorem failC_A {k N q t : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (s : Fin k → Fin q)
    (κ : (Fin N → Fin k → Fin q) → PMF (Fin N → Fin N → ℤ))
    (g : Samples (ZMod q) (ZMod (2 ^ t)) N k × (Fin N → RatVector N) → Fin k → ZMod q) :
    ENNReal.ofReal (1 - ((lweTorusAt N q t α (toZMod s)).bind fun x =>
        (ZofA κ x.1ᵀ).map fun z => g (x, z)).prob {toZMod s}) =
      failA k N q t α s κ (fun a j z =>
        if g (toSamplesC a j, fun i l => (z i l : ℚ)) = toZMod s then 0 else 1) := by
  have hF : failA k N q t α s κ (fun a j z =>
        if g (toSamplesC a j, fun i l => (z i l : ℚ)) = toZMod s then 0 else 1) =
      ∑ x, lweTorusAt N q t α (toZMod s) x * ∑' z, κ (colsOf x.1ᵀ) z *
        (if g (x, fun i l => (z i l : ℚ)) = toZMod s then 0 else 1) := by
    rw [W4_sum_samples (m := N) (k := k) (q := q) (t := t)]
    unfold failA
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
    rw [W4_lweC α hα, W4_cols]
  have hQ : ((lweTorusAt N q t α (toZMod s)).bind fun x =>
        (ZofA κ x.1ᵀ).map fun z => g (x, z)) (toZMod s) =
      ∑ x, lweTorusAt N q t α (toZMod s) x * ∑' z, κ (colsOf x.1ᵀ) z *
        (if g (x, fun i l => (z i l : ℚ)) = toZMod s then 1 else 0) := by
    rw [PMF.bind_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold ZofA
    rw [PMF.map_comp, W4_mapval]
    rfl
  unfold PMF.prob
  rw [PMF.toOuterMeasure_apply_singleton, ← ENNReal.toReal_one,
    ← ENNReal.toReal_sub_of_le (PMF.coe_le_one _ _) ENNReal.one_ne_top,
    ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top), hF]
  refine (ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) ?_).symm
  rw [hQ]
  exact W4_total (lweTorusAt N q t α (toZMod s)) (fun x => κ (colsOf x.1ᵀ))
    (fun x z => g (x, fun i l => (z i l : ℚ)) = toZMod s)

end Bridge3

#print axioms Bridge3.lweAt_A
#print axioms Bridge3.finds_A
#print axioms Bridge3.advLWE_A
#print axioms Bridge3.failC_A
