import Readings.directional
import ComparatorChallenges.VelocityHemisphere

/-!
# Cylinder bridge `CylC_VH` of family `directional` (O151)

Run 2026-12-03T2228Z. Proves the named Prop `CylC_VH` of `closure/Closure2.lean`: the frozen
annealed law `OAI.DirectionalTransience.annealedLaw` of the `VelocityHemisphere` challenge (which
declares the same names as `DirectionalBallisticity`, hence a separate file) gives the
initial-segment cylinder `{X_0 = y_0, …, X_n = y_n}` the mass
`∫ 1{y_0 = 0} ∏_{k<n} ω(y_k, y_{k+1} - y_k) dℙ` (reader C's `stepProb`, `envLaw`).
The generic computation `traj_cyl_lintegral` / `traj_cyl` and the transience part are
`bridges/Cyl.lean` verbatim (same frozen kernels); `cylDT_gen` applies to
`DirectionalClosure2.rowDT` with `hrv := fun _ _ => rfl`, `cylC_VH` is the body of `CylC_VH`
verbatim against a local copy of `rowDT`.
-/

namespace DirectionalCyl2

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

/-! ## Generic joint chain -/

section Generic

variable {E : Type*} [MeasurableSpace E] {d : ℕ}

/-- The initial-segment cylinder of the site coordinates of the joint chain. -/
def jcyl (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) : Set (ℕ → E × (Fin d → ℤ)) :=
  {z | ∀ k : Fin (n + 1), (z k.1).2 = y k}

lemma measurableSet_jcyl (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    MeasurableSet (jcyl (E := E) n y) := by
  simp only [jcyl, Set.setOf_forall]
  exact MeasurableSet.iInter fun k =>
    (measurable_snd.comp (measurable_pi_apply k.1)) (measurableSet_singleton _)

/-- The site-indicator integrand `1{s.2 = x'} g(s.1)`. -/
noncomputable def siteInd (x' : Fin d → ℤ) (g : E → ℝ≥0∞) : E × (Fin d → ℤ) → ℝ≥0∞ :=
  {s : E × (Fin d → ℤ) | s.2 = x'}.indicator (fun s => g s.1)

lemma measurable_siteInd (x' : Fin d → ℤ) {g : E → ℝ≥0∞} (hg : Measurable g) :
    Measurable (siteInd x' g) :=
  (hg.comp measurable_fst).indicator (measurable_snd (measurableSet_singleton _))

theorem traj_cyl_lintegral
    (κ : (n : ℕ) → Kernel ((i : Iic n) → E × (Fin d → ℤ)) (E × (Fin d → ℤ)))
    [∀ n, IsMarkovKernel (κ n)]
    (W : E → (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞) (hW : ∀ x x', Measurable fun ω => W ω x x')
    (hκ : ∀ (n : ℕ) (h : (i : Iic n) → E × (Fin d → ℤ)) (x' : Fin d → ℤ) (g : E → ℝ≥0∞),
      Measurable g →
      ∫⁻ s, siteInd x' g s ∂(κ n h) =
        W (h ⟨n, mem_Iic.2 le_rfl⟩).1 (h ⟨n, mem_Iic.2 le_rfl⟩).2 x' *
          g (h ⟨n, mem_Iic.2 le_rfl⟩).1)
    (P : Measure E) [IsProbabilityMeasure P] :
    ∀ (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) (g : E → ℝ≥0∞), Measurable g →
      ∫⁻ z, (jcyl n y).indicator (fun z => g (z n).1) z
          ∂(Kernel.trajMeasure (X := fun _ => E × (Fin d → ℤ))
            (P.map fun ω => (ω, (0 : Fin d → ℤ))) κ) =
        ∫⁻ ω, (if y 0 = 0 then 1 else 0) * (∏ k : Fin n, W ω (y k.castSucc) (y k.succ)) * g ω
          ∂P := by
  set T := Kernel.trajMeasure (X := fun _ => E × (Fin d → ℤ))
    (P.map fun ω => (ω, (0 : Fin d → ℤ))) κ with hT
  intro n
  induction n with
  | zero =>
    intro y g hg
    have h0 : T.map (fun z => z 0) = P.map fun ω => (ω, (0 : Fin d → ℤ)) := by
      have h1 : T.map (fun z => z 0) =
          (T.map (Preorder.frestrictLe 0)).map (fun h => h ⟨0, mem_Iic.2 le_rfl⟩) := by
        rw [Measure.map_map (μ := T) (f := Preorder.frestrictLe (π := fun _ => E × (Fin d → ℤ)) 0)
          (g := fun h : (i : Iic 0) → E × (Fin d → ℤ) => h ⟨0, mem_Iic.2 le_rfl⟩)
          (measurable_pi_apply _) (Preorder.measurable_frestrictLe 0)]
        rfl
      rw [h1, hT, Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
        Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp,
        Measure.map_map (measurable_pi_apply _) (MeasurableEquiv.measurable _)]
      convert Measure.map_id
      funext x
      rfl
    have hF := measurable_siteInd (y 0) hg
    calc ∫⁻ z, (jcyl 0 y).indicator (fun z => g (z 0).1) z ∂T
        = ∫⁻ z, siteInd (y 0) g (z 0) ∂T := by
          congr 1; funext z
          have h01 : (∀ k : Fin (0 + 1), (z k.1).2 = y k) ↔ (z 0).2 = y 0 :=
            ⟨fun h => h 0, fun h k => by rw [Fin.fin_one_eq_zero k]; exact h⟩
          simp only [jcyl, siteInd, Set.indicator, Set.mem_setOf_eq, h01]
      _ = ∫⁻ s, siteInd (y 0) g s ∂(T.map fun z => z 0) := by
          rw [lintegral_map hF (measurable_pi_apply 0)]
      _ = _ := by
          rw [h0, lintegral_map hF (by fun_prop)]
          congr 1; funext ω
          by_cases hy : y 0 = 0
          · simp [siteInd, Set.indicator, hy]
          · simp [siteInd, Set.indicator, hy, Ne.symm hy]
  | succ n ih =>
    intro y g hg
    set yp : Fin (n + 1) → Fin d → ℤ := fun k => y k.castSucc with hyp
    set y' := y (Fin.last (n + 1)) with hy'
    let C : Set ((i : Iic n) → E × (Fin d → ℤ)) :=
      {h | ∀ k : Fin (n + 1), (h ⟨k.1, mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩).2 = yp k}
    have hC : MeasurableSet C := by
      simp only [C, Set.setOf_forall]
      exact MeasurableSet.iInter fun k =>
        (measurable_snd.comp (measurable_pi_apply _)) (measurableSet_singleton _)
    set F : ((i : Iic n) → E × (Fin d → ℤ)) × (E × (Fin d → ℤ)) → ℝ≥0∞ :=
      fun p => C.indicator 1 p.1 * siteInd y' g p.2 with hFdef
    have hF : Measurable F :=
      ((measurable_one.indicator hC).comp measurable_fst).mul
        ((measurable_siteInd y' hg).comp measurable_snd)
    have hmap : Measurable fun z : ℕ → E × (Fin d → ℤ) => (Preorder.frestrictLe n z, z (n + 1)) :=
      (Preorder.measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    set G : E → ℝ≥0∞ := fun ω => W ω (yp (Fin.last n)) y' * g ω with hGdef
    have hG : Measurable G := (hW _ _).mul hg
    have hlast : ∀ h : (i : Iic n) → E × (Fin d → ℤ), h ∈ C →
        (h ⟨n, mem_Iic.2 le_rfl⟩).2 = yp (Fin.last n) := fun h hh => hh (Fin.last n)
    calc ∫⁻ z, (jcyl (n + 1) y).indicator (fun z => g (z (n + 1)).1) z ∂T
        = ∫⁻ z, F (Preorder.frestrictLe n z, z (n + 1)) ∂T := by
          congr 1; funext z
          have hmem : z ∈ jcyl (n + 1) y ↔
              Preorder.frestrictLe n z ∈ C ∧ (z (n + 1)).2 = y' := by
            constructor
            · intro h
              exact ⟨fun k => h k.castSucc, h (Fin.last _)⟩
            · rintro ⟨h1, h2⟩ k
              refine Fin.lastCases ?_ (fun k => ?_) k
              · exact h2
              · exact h1 k
          by_cases h1 : Preorder.frestrictLe n z ∈ C <;>
            by_cases h2 : (z (n + 1)).2 = y' <;>
              simp [hFdef, siteInd, Set.indicator, hmem, h1, h2]
      _ = ∫⁻ p, F p ∂(T.map fun z => (Preorder.frestrictLe n z, z (n + 1))) := by
          rw [lintegral_map hF hmap]
      _ = ∫⁻ p, F p ∂(T.map (Preorder.frestrictLe n) ⊗ₘ κ n) := by
          rw [hT, Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure]
      _ = ∫⁻ h, C.indicator 1 h * G (h ⟨n, mem_Iic.2 le_rfl⟩).1
            ∂(T.map (Preorder.frestrictLe n)) := by
          rw [Measure.lintegral_compProd hF]
          congr 1; funext h
          simp only [hFdef]
          rw [lintegral_const_mul _ (measurable_siteInd y' hg), hκ n h y' g hg]
          by_cases hh : h ∈ C
          · rw [hlast h hh]
          · simp [hh]
      _ = ∫⁻ z, C.indicator 1 (Preorder.frestrictLe n z) * G (z n).1 ∂T := by
          rw [lintegral_map _ (Preorder.measurable_frestrictLe n)]
          · rfl
          · exact (measurable_one.indicator hC).mul
              (hG.comp (measurable_fst.comp (measurable_pi_apply _)))
      _ = ∫⁻ z, (jcyl n yp).indicator (fun z => G (z n).1) z ∂T := by
          congr 1; funext z
          by_cases hh : z ∈ jcyl n yp
          · have hh' : Preorder.frestrictLe n z ∈ C := hh
            simp [hh, hh']
          · have hh' : Preorder.frestrictLe n z ∉ C := hh
            simp [hh, hh']
      _ = ∫⁻ ω, (if yp 0 = 0 then 1 else 0) *
            (∏ k : Fin n, W ω (yp k.castSucc) (yp k.succ)) * G ω ∂P := ih yp G hG
      _ = _ := by
          congr 1; funext ω
          rw [Fin.prod_univ_castSucc]
          simp only [hyp, hGdef, hy', Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
          ring

/-- The cylinder mass of the joint chain. -/
theorem traj_cyl
    (κ : (n : ℕ) → Kernel ((i : Iic n) → E × (Fin d → ℤ)) (E × (Fin d → ℤ)))
    [∀ n, IsMarkovKernel (κ n)]
    (W : E → (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞) (hW : ∀ x x', Measurable fun ω => W ω x x')
    (hκ : ∀ (n : ℕ) (h : (i : Iic n) → E × (Fin d → ℤ)) (x' : Fin d → ℤ) (g : E → ℝ≥0∞),
      Measurable g →
      ∫⁻ s, siteInd x' g s ∂(κ n h) =
        W (h ⟨n, mem_Iic.2 le_rfl⟩).1 (h ⟨n, mem_Iic.2 le_rfl⟩).2 x' *
          g (h ⟨n, mem_Iic.2 le_rfl⟩).1)
    (P : Measure E) [IsProbabilityMeasure P] (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    (Kernel.trajMeasure (X := fun _ => E × (Fin d → ℤ))
        (P.map fun ω => (ω, (0 : Fin d → ℤ))) κ).map (fun z m => (z m).2)
        {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, (if y 0 = 0 then 1 else 0) * (∏ k : Fin n, W ω (y k.castSucc) (y k.succ)) ∂P := by
  have hm : Measurable fun z : ℕ → E × (Fin d → ℤ) => fun m => (z m).2 :=
    measurable_pi_iff.mpr fun m => measurable_snd.comp (measurable_pi_apply m)
  have hS : MeasurableSet {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} := by
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply k.1) (measurableSet_singleton _)
  rw [Measure.map_apply hm hS]
  have h := traj_cyl_lintegral κ W hW hκ P n y (fun _ => 1) measurable_const
  have e1 : (fun z : ℕ → E × (Fin d → ℤ) => fun m => (z m).2) ⁻¹'
      {p : ℕ → Fin d → ℤ | ∀ k : Fin (n + 1), p k.1 = y k} = jcyl n y := rfl
  rw [e1, ← one_mul (Kernel.trajMeasure _ κ (jcyl n y)),
    ← lintegral_indicator_const (measurableSet_jcyl n y), h]
  simp only [mul_one]

end Generic

/-! ## Row values and weights -/

lemma stepProb_nonneg {d : ℕ} (ω : ReaderC.Env d) (z z' : Fin d → ℤ) :
    0 ≤ ReaderC.stepProb ω z z' := by
  unfold ReaderC.stepProb
  refine Finset.sum_nonneg fun e _ => ?_
  split_ifs
  · exact (ω z).2.1 e
  · exact le_rfl

lemma cyl_weight_nonneg {d n : ℕ} (ω : ReaderC.Env d) (y : Fin (n + 1) → Fin d → ℤ) :
    0 ≤ ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ) :=
  Finset.prod_nonneg fun k _ => stepProb_nonneg ω _ _

/-- Transport of the integrand: if `W (r ∘ ω) x x' = ofReal (stepProb ω x x')`, the frozen
cylinder integrand is reader C's. -/
lemma integrand_eq {d n : ℕ} {R : Type*} (r : ReaderC.Row d → R)
    (W : ((Fin d → ℤ) → R) → (Fin d → ℤ) → (Fin d → ℤ) → ℝ≥0∞)
    (hWr : ∀ (ω : ReaderC.Env d) x x', W (fun s => r (ω s)) x x' =
      ENNReal.ofReal (ReaderC.stepProb ω x x'))
    (ω : ReaderC.Env d) (y : Fin (n + 1) → Fin d → ℤ) :
    (if y 0 = 0 then 1 else 0) * ∏ k : Fin n, W (fun s => r (ω s)) (y k.castSucc) (y k.succ) =
      ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) := by
  rw [ENNReal.ofReal_mul (by split_ifs <;> norm_num),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => stepProb_nonneg ω _ _)]
  simp_rw [hWr]
  congr 1
  split_ifs <;> simp

/-! ## The transience chain (`VelocityHemisphere`) -/

section DT

open OAI.DirectionalTransience

/-- Frozen transience one-step weight from `x` to `x'`. -/
noncomputable def wDT {d : ℕ} (ω : Environment d) (x x' : Lattice d) : ℝ≥0∞ :=
  ∑ e : Direction d, if x' = x + step e then ((ω x).1 e : ℝ≥0∞) else 0

lemma measurable_wDT {d : ℕ} (x x' : Lattice d) :
    Measurable fun ω : Environment d => wDT ω x x' := by
  unfold wDT
  refine Finset.measurable_sum _ fun e _ => ?_
  split_ifs
  · exact ((measurable_pi_apply e).comp
      (measurable_subtype_coe.comp (measurable_pi_apply x))).coe_nnreal_ennreal
  · exact measurable_const

lemma historyTransition_siteInd {d : ℕ} (n : ℕ) (h : (i : Iic n) → State d) (x' : Lattice d)
    (g : Environment d → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ s, siteInd x' g s ∂(historyTransition (d := d) n h) =
      wDT (h ⟨n, mem_Iic.2 le_rfl⟩).1 (h ⟨n, mem_Iic.2 le_rfl⟩).2 x' *
        g (h ⟨n, mem_Iic.2 le_rfl⟩).1 := by
  have hF := measurable_siteInd x' hg
  set s := h ⟨n, mem_Iic.2 le_rfl⟩
  change ∫⁻ t, siteInd x' g t ∂(∑ e : Direction d,
    ((s.1 s.2).1 e : ℝ≥0∞) • Measure.dirac (s.1, s.2 + step e)) = _
  rw [lintegral_finset_sum_measure, wDT, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ hF, smul_eq_mul]
  by_cases he : x' = s.2 + step e
  · simp [siteInd, Set.indicator, he]
  · simp [siteInd, Set.indicator, he, Ne.symm he]

/-- `CylC_DT` for any measurable row map with the right values. -/
theorem cylDT_gen (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ]
    (r : ReaderC.Row d → Row d) (hr : Measurable r)
    (hrv : ∀ p e, (r p).1 e = Real.toNNReal (p.1 e))
    (n : ℕ) (y : Fin (n + 1) → Fin d → ℤ) :
    annealedLaw (μ.map r) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ) := by
  haveI : IsProbabilityMeasure (environmentLaw (μ.map r)) := by
    unfold environmentLaw; infer_instance
  have hT := traj_cyl (fun n => historyTransition (d := d) n) wDT measurable_wDT
    (fun n h x' g hg => historyTransition_siteInd n h x' g hg) (environmentLaw (μ.map r)) n y
  unfold annealedLaw initialLaw
  rw [hT]
  have hmapω : Measurable fun ω : ReaderC.Env d => fun s => r (ω s) :=
    measurable_pi_iff.mpr fun s => hr.comp (measurable_pi_apply s)
  have hEnv : environmentLaw (μ.map r) = (ReaderC.envLaw μ).map fun ω s => r (ω s) := by
    unfold environmentLaw ReaderC.envLaw
    exact (Measure.infinitePi_map_pi (fun _ => μ) (fun _ => hr)).symm
  rw [hEnv, lintegral_map _ hmapω]
  · refine lintegral_congr fun ω => integrand_eq r wDT (fun ω x x' => ?_) ω y
    unfold wDT ReaderC.stepProb
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => by split_ifs; exacts [(ω x).2.1 e, le_rfl])]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [hrv]
    have : ReaderC.stepVec e = step e := rfl
    rw [this]
    split_ifs
    · rfl
    · simp
  · exact measurable_const.mul (Finset.measurable_prod _ fun k _ => measurable_wDT _ _)

end DT

/-! ## The Props verbatim

Local copy of `DirectionalClosure2.rowDT` and its instance (definitions identical to
`closure/Closure2.lean`); `cylDT_gen` applies to the original with `hrv := fun _ _ => rfl`. -/

/-- The readers' common row subtype. -/
abbrev RRow (d : ℕ) := {p : Fin d × Bool → ℝ // (∀ e, 0 ≤ p e) ∧ ∑ e, p e = 1}

/-- Readers' row to the frozen transience row (`NNReal` entries). -/
def rowDT {d : ℕ} (p : RRow d) : OAI.DirectionalTransience.Row d :=
  ⟨fun e => Real.toNNReal (p.1 e), by
    rw [← Real.toNNReal_sum_of_nonneg (fun e _ => p.2.1 e), p.2.2, Real.toNNReal_one]⟩

lemma measurable_rowDT {d : ℕ} : Measurable (rowDT (d := d)) := by
  apply Measurable.subtype_mk
  exact measurable_pi_iff.mpr fun e =>
    measurable_real_toNNReal.comp ((measurable_pi_apply e).comp measurable_subtype_coe)

instance isProb_mapDT {d : ℕ} (μ : Measure (RRow d)) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.map (rowDT (d := d))) :=
  inferInstance

/-- Body of `DirectionalClosure2.CylC_VH`, verbatim. -/
theorem cylC_VH :
  ∀ (d : ℕ) (μ : Measure (ReaderC.Row d)) [IsProbabilityMeasure μ] (n : ℕ)
    (y : Fin (n + 1) → Fin d → ℤ),
    OAI.DirectionalTransience.annealedLaw (μ.map rowDT) {p | ∀ k : Fin (n + 1), p k.1 = y k} =
      ∫⁻ ω, ENNReal.ofReal ((if y 0 = 0 then (1 : ℝ) else 0) *
        ∏ k : Fin n, ReaderC.stepProb ω (y k.castSucc) (y k.succ)) ∂(ReaderC.envLaw μ) :=
  fun d μ _ n y => cylDT_gen d μ rowDT measurable_rowDT (fun _ _ => rfl) n y

end DirectionalCyl2

#print axioms DirectionalCyl2.cylC_VH
