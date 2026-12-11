import Closure.Bridge3Defs

/-! # A5 paper 3 bridges, writer W6: Theorem C's conditional independence, frozen vs reader B

`failC_B` and `condSIVP_B`, copied verbatim from `Bridge3Iface.lean`. -/

open QL QL.Common QL.P03 Matrix MeasureTheory
open scoped ENNReal

namespace Bridge3

instance CondB.noiseProb (α : ℝ) : IsProbabilityMeasure (ReaderLat3B.noiseMeasure α) := by
  unfold ReaderLat3B.noiseMeasure; infer_instance

/-- `⌊2^d x⌋ ≡ ⌊2^d fract x⌋₊ (mod 2^d)`. -/
lemma CondB.castFloor (d : ℕ) (x : ℝ) :
    (((⌊(2 : ℝ) ^ d * x⌋ : ℤ)) : ZMod (2 ^ d)) = ((ReaderLat3B.lweTrunc d x : ℕ) : ZMod (2 ^ d)) := by
  unfold ReaderLat3B.lweTrunc
  have hx : (2 : ℝ) ^ d * x = (2 : ℝ) ^ d * Int.fract x + (((2 ^ d * ⌊x⌋ : ℤ)) : ℝ) := by
    have := Int.fract_add_floor x
    push_cast
    linear_combination (-(2 : ℝ) ^ d) * this
  have h0 : 0 ≤ (2 : ℝ) ^ d * Int.fract x := mul_nonneg (by positivity) (Int.fract_nonneg x)
  rw [hx, Int.floor_add_intCast, ← Int.natCast_floor_eq_floor h0]
  push_cast
  have h2 : (2 : ZMod (2 ^ d)) ^ d = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ d)
  rw [h2, zero_mul, add_zero]

/-- The width-`2^d α` Gaussian is the image of `noiseMeasure α` under `e ↦ 2^d e`. -/
lemma CondB.gaussScale (d : ℕ) (α : ℝ) :
    realGaussian (2 ^ d * α) = (ReaderLat3B.noiseMeasure α).map (fun e => (2 : ℝ) ^ d * e) := by
  unfold realGaussian ReaderLat3B.noiseMeasure
  rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
  congr 1
  have h1 : ((2 : ℝ) ^ d * α) ^ 2 / (2 * Real.pi) = ((2 : ℝ) ^ d) ^ 2 * (α ^ 2 / (2 * Real.pi)) := by ring
  rw [h1, Real.toNNReal_mul (by positivity), Real.toNNReal_of_nonneg (by positivity)]

/-- The law of one frozen sample `(a, b)`. -/
lemma CondB.coord {k q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (a : Fin k → ZMod q) (b : ZMod (2 ^ d)) :
    ((uniformLaw (Fin k → ZMod q)).bind fun a =>
      (floorLaw (2 ^ d * α) (2 ^ d * ((a ⬝ᵥ s).val / q))).map fun b => (a, (b : ZMod (2 ^ d)))) (a, b) =
      ((q : ℝ≥0∞) ^ k)⁻¹ * ReaderLat3B.noiseMeasure α
        {e | ((ReaderLat3B.lweTrunc d ((((a ⬝ᵥ s).val : ℕ) : ℝ) / q + e) : ℕ) : ZMod (2 ^ d)) = b} := by
  classical
  rw [PMF.bind_apply, tsum_eq_single a]
  swap
  · intro a' ha'
    rw [PMF.map_apply]
    simp [Ne.symm ha']
  rw [PMF.uniformOfFintype_apply, PMF.map_apply]
  congr 1
  · simp [ZMod.card]
  simp only [Prod.mk.injEq, true_and]
  rw [tsum_eq_single b (fun b' hb' => if_neg (Ne.symm hb')), if_pos rfl]
  change (PMF.bind _ fun n : ℤ => PMF.pure (n : ZMod (2 ^ d))) b = _
  rw [PMF.bind_apply]
  simp only [PMF.pure_apply]
  have hf : Measurable fun e : ℝ => ⌊(2 ^ d * ((a ⬝ᵥ s).val / q) : ℝ) + e⌋ :=
    Int.measurable_floor.comp (measurable_const_add _)
  have hS : MeasurableSet {n : ℤ | b = (n : ZMod (2 ^ d))} := MeasurableSet.of_discrete
  have hL : (∑' n : ℤ, floorLaw (2 ^ d * α) (2 ^ d * ((a ⬝ᵥ s).val / q)) n *
        (if b = (n : ZMod (2 ^ d)) then 1 else 0)) =
      ((realGaussian (2 ^ d * α)).map fun e => ⌊(2 ^ d * ((a ⬝ᵥ s).val / q) : ℝ) + e⌋)
        {n : ℤ | b = (n : ZMod (2 ^ d))} := by
    rw [← Measure.tsum_indicator_apply_singleton _ _ hS]
    refine tsum_congr fun n => ?_
    by_cases hn : b = (n : ZMod (2 ^ d)) <;> simp [hn, floorLaw, Measure.toPMF_apply]
  refine Eq.trans (b := ∑' n : ℤ, floorLaw (2 ^ d * α) (2 ^ d * ((a ⬝ᵥ s).val / q)) n *
    (if b = (n : ZMod (2 ^ d)) then 1 else 0)) (tsum_congr fun n => by congr) ?_
  rw [hL, Measure.map_apply hf hS, CondB.gaussScale, Measure.map_apply (measurable_const_mul _) (hf hS)]
  congr 1
  ext e
  simp only [Set.mem_preimage, Set.mem_setOf_eq]
  rw [← CondB.castFloor, eq_comm]
  ring_nf

lemma CondB.pi_apply {ι : Type} [Fintype ι] {X : ι → Type} (μ : ∀ i, PMF (X i)) (x : ∀ i, X i) :
    PMF.pi μ x = ∏ i, μ i (x i) := rfl

lemma CondB.tsum_map {X Y : Type} (p : PMF X) (f : X → Y) (H : Y → ℝ≥0∞) :
    ∑' y, p.map f y * H y = ∑' x, p x * H (f x) := by
  classical
  simp_rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1
  ext x
  rw [tsum_eq_single (f x)]
  · simp
  · intro y hy
    simp [hy]

/-- Reader B's truncated `b` depends measurably on the errors. -/
lemma CondB.measB {N k q : ℕ} [NeZero q] (d : ℕ) (s : Fin k → ZMod q) (A0 : Fin N → Fin k → ZMod q) :
    Measurable fun e0 : Fin N → ℝ => (sampleB d s A0 e0).2 := by
  refine measurable_pi_iff.mpr fun j => ?_
  have h : Measurable fun x : ℝ => ReaderLat3B.lweTrunc d x :=
    Nat.measurable_floor.comp ((measurable_const_mul _).comp measurable_fract)
  exact (measurable_from_nat (f := fun n : ℕ => (n : ZMod (2 ^ d)))).comp
    (h.comp ((measurable_const_add _).comp (measurable_pi_apply j)))

/-- The frozen samples, summed against `H`. -/
lemma CondB.tsum_lwe {N k q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q)
    (H : Samples (ZMod q) (ZMod (2 ^ d)) N k → ℝ≥0∞) :
    ∑' x, lweTorusAt N q d α s x * H x = ∑' A0 : Fin N → Fin k → ZMod q, ∑' b : Fin N → ZMod (2 ^ d),
      (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α)
        {e0 | (sampleB d s A0 e0).2 = b} * H (Matrix.of fun i r => A0 i r, b) := by
  unfold lweTorusAt
  rw [CondB.tsum_map]
  rw [← (Equiv.arrowProdEquivProdArrow _ _ _).symm.tsum_eq, ENNReal.tsum_prod']
  congr 1; ext A0; congr 1; ext b
  rw [CondB.pi_apply]
  congr 1
  refine (Finset.prod_congr rfl fun i _ => CondB.coord α s (A0 i) (b i)).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Measure.pi_pi]
  congr 1
  · exact ENNReal.inv_pow.symm
  congr 1
  ext e0
  simp [sampleB, funext_iff, Set.mem_pi]

lemma CondB.tsum_b {N k q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) (A0 : Fin N → Fin k → ZMod q)
    (Q : (Fin N → ZMod (2 ^ d)) → Prop) [DecidablePred Q] :
    ∑' b, (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) {e0 | (sampleB d s A0 e0).2 = b} *
        (if Q b then 1 else 0) =
      (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) {e0 | Q (sampleB d s A0 e0).2} := by
  have hm := CondB.measB d s A0
  have := tsum_measure_preimage_singleton (μ := Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α)
    (Set.to_countable {b | Q b}) (f := fun e0 => (sampleB d s A0 e0).2)
    (fun y _ => hm (measurableSet_singleton y))
  rw [tsum_subtype {b | Q b} fun b => (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α)
    ((fun e0 => (sampleB d s A0 e0).2) ⁻¹' {b})] at this
  refine Eq.trans ?_ this
  congr 1
  ext b
  by_cases hb : Q b <;> simp [hb, Set.preimage]

/-- Each value of `a` has probability `q^(-kN)`. -/
lemma CondB.PA {N k q : ℕ} (α : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ)
    (hae : ∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S)
    (a0 : Fin N → Fin k → ZMod q) : P (a ⁻¹' {a0}) = (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ := by
  have := hae a0 Set.univ MeasurableSet.univ
  rwa [Set.preimage_univ, Set.inter_univ, measure_univ, mul_one] at this

lemma CondB.sumAZ {N k q : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → Fin N → Fin k → ZMod q) (z : Ω → Fin N → Fin N → ℤ) (ha : Measurable a) (hz : Measurable z)
    (a0 : Fin N → Fin k → ZMod q) : ∑' t, P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) = P (a ⁻¹' {a0}) := by
  rw [← measure_iUnion]
  · congr 1
    ext ω
    simp
  · intro t t' htt'
    exact Set.disjoint_left.2 fun ω h1 h2 => htt' ((h1.2 : z ω = t).symm.trans h2.2)
  · intro t
    exact (ha (measurableSet_singleton _)).inter (hz (measurableSet_singleton _))

lemma CondB.condApply {N k q : ℕ} {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (a : Ω → Fin N → Fin k → ZMod q) (z : Ω → Fin N → Fin N → ℤ) (ha : Measurable a) (hz : Measurable z)
    (a0 : Fin N → Fin k → ZMod q) (h0 : P (a ⁻¹' {a0}) ≠ 0) (ht : P (a ⁻¹' {a0}) ≠ ∞) :
    condLawB P a z a0 = PMF.normalize (fun t => P (a ⁻¹' {a0} ∩ z ⁻¹' {t}))
      (by rw [CondB.sumAZ P a z ha hz]; exact h0) (by rw [CondB.sumAZ P a z ha hz]; exact ht) := by
  unfold condLawB PMF.weighted
  rw [dif_pos]
  exact ⟨by rw [CondB.sumAZ P a z ha hz]; exact h0, by rw [CondB.sumAZ P a z ha hz]; exact ht⟩

theorem failC_B {N k q d : ℕ} [NeZero q] (α : ℝ) (s : Fin k → ZMod q) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ)
    (ha : Measurable a) (he : Measurable e) (hz : Measurable z)
    (hae : ∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S)
    (hci : ∀ (a0 : Fin N → Fin k → ZMod q) (T : Set (Fin N → Fin N → ℤ)) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ z ⁻¹' T ∩ e ⁻¹' S) * P (a ⁻¹' {a0}) =
        P (a ⁻¹' {a0} ∩ z ⁻¹' T) * P (a ⁻¹' {a0} ∩ e ⁻¹' S))
    (g : Samples (ZMod q) (ZMod (2 ^ d)) N k × (Fin N → Fin N → ℤ) → Fin k → ZMod q) :
    P {ω | g (sampleB d s (a ω) (e ω), z ω) ≠ s} =
      ENNReal.ofReal (1 - ((lweTorusAt N q d α s).bind fun x =>
        (condLawB P a z (fun i => x.1 i)).map fun t => g (x, t)).prob {s}) := by
  classical
  set ν := (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) with hν
  set c : ℝ≥0∞ := (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ with hc
  have hc0 : c ≠ 0 := by simp [hc]
  have hctop : c ≠ ∞ := by simp [hc, NeZero.ne q]
  have hA : ∀ a0, P (a ⁻¹' {a0}) = c := CondB.PA α P a e hae
  have hAZ : ∀ a0 t S, MeasurableSet S →
      P (a ⁻¹' {a0} ∩ z ⁻¹' {t} ∩ e ⁻¹' S) = P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * ν S := by
    intro a0 t S hS
    have h := hci a0 {t} S hS
    rw [hA, hae a0 S hS] at h
    calc P (a ⁻¹' {a0} ∩ z ⁻¹' {t} ∩ e ⁻¹' S)
        = P (a ⁻¹' {a0} ∩ z ⁻¹' {t} ∩ e ⁻¹' S) * (c * c⁻¹) := by
          rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]
      _ = (P (a ⁻¹' {a0} ∩ z ⁻¹' {t} ∩ e ⁻¹' S) * c) * c⁻¹ := by ring
      _ = (P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * (c * ν S)) * c⁻¹ := by rw [h]
      _ = P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * ν S * (c * c⁻¹) := by ring
      _ = P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * ν S := by rw [ENNReal.mul_inv_cancel hc0 hctop, mul_one]
  have hcond : ∀ a0 t, c * condLawB P a z a0 t = P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) := by
    intro a0 t
    rw [CondB.condApply P a z ha hz a0 (by rw [hA]; exact hc0) (by rw [hA]; exact hctop),
      PMF.normalize_apply, CondB.sumAZ P a z ha hz, hA, mul_comm, mul_assoc,
      ENNReal.inv_mul_cancel hc0 hctop, mul_one]
  have hBm : ∀ a0 t, MeasurableSet {e0 : Fin N → ℝ | g (sampleB d s a0 e0, t) = s} := fun a0 t =>
    CondB.measB d s a0 ((Set.to_countable {b | g ((Matrix.of fun i r => a0 i r, b), t) = s}).measurableSet)
  set W := {ω | g (sampleB d s (a ω) (e ω), z ω) = s} with hWdef
  have hW : W = ⋃ p : (Fin N → Fin k → ZMod q) × (Fin N → Fin N → ℤ),
      a ⁻¹' {p.1} ∩ z ⁻¹' {p.2} ∩ e ⁻¹' {e0 | g (sampleB d s p.1 e0, p.2) = s} := by
    ext ω
    simp only [hWdef, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff]
    constructor
    · intro h; exact ⟨(a ω, z ω), ⟨rfl, rfl⟩, h⟩
    · rintro ⟨p, ⟨h1, h2⟩, h⟩; rw [h1, h2]; exact h
  have hdisj : Pairwise (Function.onFun Disjoint fun p : (Fin N → Fin k → ZMod q) × (Fin N → Fin N → ℤ) =>
      a ⁻¹' {p.1} ∩ z ⁻¹' {p.2} ∩ e ⁻¹' {e0 | g (sampleB d s p.1 e0, p.2) = s}) := by
    intro p p' hpp'
    refine Set.disjoint_left.2 fun ω h1 h2 => hpp' ?_
    exact Prod.ext ((h1.1.1 : a ω = p.1).symm.trans h2.1.1) ((h1.1.2 : z ω = p.2).symm.trans h2.1.2)
  have hmeas : ∀ p : (Fin N → Fin k → ZMod q) × (Fin N → Fin N → ℤ),
      MeasurableSet (a ⁻¹' {p.1} ∩ z ⁻¹' {p.2} ∩ e ⁻¹' {e0 | g (sampleB d s p.1 e0, p.2) = s}) := fun p =>
    ((ha (measurableSet_singleton _)).inter (hz (measurableSet_singleton _))).inter (he (hBm p.1 p.2))
  have hWm : MeasurableSet W := by rw [hW]; exact MeasurableSet.iUnion hmeas
  have hPW : P W = ∑' a0, ∑' t, P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * ν {e0 | g (sampleB d s a0 e0, t) = s} := by
    rw [hW, measure_iUnion hdisj hmeas, ENNReal.tsum_prod']
    congr 1; ext a0; congr 1; ext t
    exact hAZ a0 t _ (hBm a0 t)
  have hF : ((lweTorusAt N q d α s).bind fun x =>
        (condLawB P a z (fun i => x.1 i)).map fun t => g (x, t)) s =
      ∑' a0, ∑' t, P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * ν {e0 | g (sampleB d s a0 e0, t) = s} := by
    rw [PMF.bind_apply]
    have h1 : ∀ x : Samples (ZMod q) (ZMod (2 ^ d)) N k,
        ((condLawB P a z (fun i => x.1 i)).map fun t => g (x, t)) s =
          ∑' t, condLawB P a z (fun i => x.1 i) t * (if g (x, t) = s then 1 else 0) := by
      intro x
      rw [PMF.map_apply]
      refine tsum_congr fun t => ?_
      by_cases h : g (x, t) = s
      · rw [if_pos h.symm, if_pos h, mul_one]
      · rw [if_neg (Ne.symm h), if_neg h, mul_zero]
    simp_rw [h1]
    rw [CondB.tsum_lwe]
    refine tsum_congr fun a0 => ?_
    have key : ∀ (b : Fin N → ZMod (2 ^ d)) (t : Fin N → Fin N → ℤ),
        c * ν {e0 | (sampleB d s a0 e0).2 = b} *
          (condLawB P a z a0 t * (if g ((Matrix.of fun i r => a0 i r, b), t) = s then 1 else 0)) =
        P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) * (ν {e0 | (sampleB d s a0 e0).2 = b} *
          (if g ((Matrix.of fun i r => a0 i r, b), t) = s then 1 else 0)) := by
      intro b t; rw [← hcond]; ring
    calc _ = ∑' (b : Fin N → ZMod (2 ^ d)) (t : Fin N → Fin N → ℤ), P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) *
          (ν {e0 | (sampleB d s a0 e0).2 = b} *
            (if g ((Matrix.of fun i r => a0 i r, b), t) = s then 1 else 0)) :=
          tsum_congr fun b => ENNReal.tsum_mul_left.symm.trans (tsum_congr fun t => key b t)
      _ = ∑' (t : Fin N → Fin N → ℤ) (b : Fin N → ZMod (2 ^ d)), P (a ⁻¹' {a0} ∩ z ⁻¹' {t}) *
          (ν {e0 | (sampleB d s a0 e0).2 = b} *
            (if g ((Matrix.of fun i r => a0 i r, b), t) = s then 1 else 0)) := ENNReal.tsum_comm
      _ = _ := tsum_congr fun t => by
          rw [ENNReal.tsum_mul_left,
            CondB.tsum_b α s a0 (fun b => g ((Matrix.of fun i r => a0 i r, b), t) = s)]
          rfl
  have hcompl : {ω | g (sampleB d s (a ω) (e ω), z ω) ≠ s} = Wᶜ := rfl
  rw [hcompl, prob_compl_eq_one_sub hWm, hPW, ← hF, PMF.prob, PMF.toOuterMeasure_apply_singleton,
    ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
    ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]

/-- Reader B's "almost surely a solution" gives the frozen hypothesis on the support of the conditional law, for every
`A` (each value of `a` has probability `q^(-kN) > 0`). -/
theorem condSIVP_B {N k q : ℕ} [NeZero q] (α γ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (a : Ω → Fin N → Fin k → ZMod q) (e : Ω → Fin N → ℝ) (z : Ω → Fin N → Fin N → ℤ)
    (ha : Measurable a) (hz : Measurable z)
    (hae : ∀ (a0 : Fin N → Fin k → ZMod q) (S : Set (Fin N → ℝ)), MeasurableSet S →
      P (a ⁻¹' {a0} ∩ e ⁻¹' S) =
        (((q : ℝ≥0∞) ^ k) ^ N)⁻¹ * (Measure.pi fun _ : Fin N => ReaderLat3B.noiseMeasure α) S)
    (hs : ∀ᵐ ω ∂P, ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => a ω j r)) γ
      (fun i j => ((z ω i j : ℤ) : ℝ))) :
    ∀ a0, ∀ t ∈ (condLawB P a z a0).support,
      ReaderLat3B.IsSIVPSol (ReaderLat3B.qaryLattice (Matrix.of fun r j => a0 j r)) γ (fun i j => ((t i j : ℤ) : ℝ)) := by
  intro a0 t ht
  have hA := CondB.PA α P a e hae a0
  have h0 : P (a ⁻¹' {a0}) ≠ 0 := by rw [hA]; simp
  rw [CondB.condApply P a z ha hz a0 h0 (measure_ne_top _ _), PMF.support_normalize] at ht
  by_contra hn
  rw [ae_iff] at hs
  refine ht (measure_mono_null (fun ω hω => ?_) hs)
  obtain ⟨h1, h2⟩ := hω
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2
  simp only [Set.mem_setOf_eq]
  rw [h1, h2]
  exact hn

#print axioms failC_B
#print axioms condSIVP_B

end Bridge3
