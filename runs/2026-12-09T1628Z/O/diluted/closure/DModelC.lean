import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedC
import Closure.DJunk
import Closure.DModelB

/-!
# Closure.DModelC: reader C's model data and `F_N` versus the frozen statement

Reader C (`ReaderDC.reading_main`) states the diluted spin glass theorem for a marginal law `μθ`
of the interaction, a field law `μh`, a density `α : ℝ`, integrability `hint` (of `Bsup θ` and
`|h|`) and an existential coupling `hfac` on some probability space, in which the identity
`e^θ = a (1 + b ∏ f)` and `a > 0` hold for EVERY `ω`, independence of `b` from the `f_ℓ` is stated
on σ-algebras and identical distribution as equality of image measures. The frozen statement
(`OAI.DilutedSpinGlass`) packs the joint law of `(θ, a, b, f)` into `Model.disorder` and has the
identity and `a > 0` only almost surely.

* `HintC`, `CSpec`, `HFacC`: reader C's hypotheses `hint` and `hfac`, verbatim; the `example`
  after them checks they are definitionally the argument types of `ReaderDC.reading_main`.
* L1d (`comap_pi_eq_iSup`, `indepFun_iff_indep_iSup`): the σ-algebra form of independence is
  `IndepFun b (fun ω ℓ => f ℓ ω)`.
* D1 (`exists_rep_of_hfacC`, `readerC_data_to_frozen`): reader C's data give a reader-B
  representation (`ReaderDB.Representation`, positive), hence via `DModelB.modelOfRep` an
  admissible frozen model with θ-marginal `μθ`, field `μh`, density `α` and the same `F_N`.
* D2 (`thetaC`, `aC`, `bC`, `hfacC_of_admissible`, `frozen_to_readerC_data`): an admissible frozen
  model gives all of reader C's hypotheses for `(thetaLaw M, M.field, M.alpha)`. The sure identity
  is obtained by modifying `(θ, a, b)` on the measurable null set where the frozen factorization
  fails (L1c): there `θ := 0, a := 1, b := 0`; `f` is left unchanged.
* D3 (`Fpress_eq_pressureC`, `pressure_eq_pressureC`, `tendsto_pressure_iff_C`,
  `pressureC_eq_pressure_modelOfRep`): the frozen `pressure M N` equals
  `ReaderDC.pressure M.alpha (thetaLaw M) M.field N` for EVERY `N` (both `0` at `N = 0`).

What is NOT here: the variational side (`phi M r` versus `ReaderDC.Phi`), referee lemmas L5-L10.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

/-! ## Reader C's hypotheses, verbatim -/

section Hyps
variable {p : ℕ}

/-- Reader C's `hint`. -/
def HintC (μθ : Measure (ReaderDC.Theta p)) (μh : Measure ℝ) : Prop :=
  Integrable (fun θ : ReaderDC.Theta p => ReaderDC.Bsup θ) μθ ∧ Integrable (fun h : ℝ => |h|) μh

/-- The body of reader C's `hfac`, for a given probability space and coupling. -/
def CSpec {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (μθ : Measure (ReaderDC.Theta p))
    (θ' : Ω → ReaderDC.Theta p) (a b : Ω → ℝ) (f : Fin p → Ω → Bool → ℝ) : Prop :=
  Measurable θ' ∧ Measurable a ∧ Measurable b ∧ (∀ ℓ, Measurable (f ℓ)) ∧
  P.map θ' = μθ ∧
  (∀ ω (s : Fin p → Bool), Real.exp (θ' ω s) = a ω * (1 + b ω * ∏ ℓ : Fin p, f ℓ ω (s ℓ))) ∧
  (∀ ω, 0 < a ω) ∧
  (∀ s : Fin p → Bool, ∀ᵐ ω ∂P, |b ω * ∏ ℓ : Fin p, f ℓ ω (s ℓ)| < 1) ∧
  iIndepFun (fun ℓ => f ℓ) P ∧
  (∀ ℓ ℓ', P.map (f ℓ) = P.map (f ℓ')) ∧
  Indep (MeasurableSpace.comap b inferInstance) (⨆ ℓ, MeasurableSpace.comap (f ℓ) inferInstance) P ∧
  (∀ n : ℕ, 1 ≤ n → Integrable (fun ω => (-b ω) ^ n) P ∧ 0 ≤ ∫ ω, (-b ω) ^ n ∂P)

/-- Reader C's `hfac`. -/
def HFacC (p : ℕ) (μθ : Measure (ReaderDC.Theta p)) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (θ' : Ω → ReaderDC.Theta p) (a b : Ω → ℝ) (f : Fin p → Ω → Bool → ℝ), CSpec P μθ θ' a b f

/-- Fidelity check: `HintC` and `HFacC` are definitionally the hypotheses of `reading_main`. -/
example (α : ℝ) (hpeven : Even p) (hp : 2 ≤ p) (hα : 0 < α)
    (μθ : Measure (ReaderDC.Theta p)) [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh] (hint : HintC μθ μh) (hfac : HFacC p μθ) :
    ∃ L : ℝ, Tendsto (ReaderDC.pressure (p := p) α μθ μh) atTop (𝓝 L) ∧
      L = ⨅ r : ℕ, ReaderDC.Phi (p := p) α μθ μh r :=
  ReaderDC.reading_main α hpeven hp hα μθ μh hint hfac

end Hyps

/-! ## Norms and σ-algebra independence (L2, L1d) -/

theorem norm_eq_Bsup {p : ℕ} (θ : Interaction p) : ‖θ‖ = ReaderDC.Bsup θ := by
  unfold ReaderDC.Bsup
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg ?_).2 fun s => ?_
    · exact (abs_nonneg (θ (fun _ => true))).trans
        (le_ciSup (Finite.bddAbove_range (fun s => |θ s|)) _)
    · rw [Real.norm_eq_abs]; exact le_ciSup (Finite.bddAbove_range (fun s => |θ s|)) s
  · exact ciSup_le fun s => by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm θ s

theorem Bnorm_eq_Bsup {p : ℕ} (θ : Interaction p) : ReaderDB.Bnorm θ = ReaderDC.Bsup θ :=
  (norm_eq_Bnorm θ).symm.trans (norm_eq_Bsup θ)

theorem comap_pi_eq_iSup {Ω ι β : Type*} [MeasurableSpace β] (f : ι → Ω → β) :
    MeasurableSpace.comap (fun ω ℓ => f ℓ ω) MeasurableSpace.pi =
      ⨆ ℓ, MeasurableSpace.comap (f ℓ) inferInstance := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  congr 1
  funext ℓ
  rw [MeasurableSpace.comap_comp]
  rfl

/-- L1d: reader C's σ-algebra independence is the frozen `IndepFun b (f_ℓ)_ℓ`. -/
theorem indepFun_iff_indep_iSup {Ω ι β γ : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [MeasurableSpace β] [MeasurableSpace γ] (b : Ω → γ) (f : ι → Ω → β) :
    IndepFun b (fun ω ℓ => f ℓ ω) P ↔
      Indep (MeasurableSpace.comap b inferInstance)
        (⨆ ℓ, MeasurableSpace.comap (f ℓ) inferInstance) P := by
  rw [IndepFun_iff_Indep, comap_pi_eq_iSup]

/-! ## D3 core: reader B's `Fpress` is reader C's `pressure` -/

section D3core
variable {p : ℕ}

theorem Zfun_eq_Zn {N k : ℕ} (θs : Fin k → ReaderDC.Theta p) (idx : Fin k → Fin p → Fin N)
    (h : Fin N → ℝ) : ReaderDB.Zfun N k θs idx h = ReaderDC.Zn θs idx h := rfl

theorem avgLogZ_eq {N k : ℕ} (θs : Fin k → ReaderDC.Theta p) (h : Fin N → ℝ) :
    avgLogZ θs h = (1 / (N : ℝ)) ^ (p * k) *
      ∑ idx : Fin k → Fin p → Fin N, Real.log (ReaderDC.Zn θs idx h) := by
  unfold avgLogZ
  have hc : (Fintype.card (Fin k → Fin p → Fin N) : ℝ) = (N : ℝ) ^ (p * k) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rw [← pow_mul]
  rw [hc, one_div_pow, one_div_mul_eq_div]
  rfl

theorem poissonW_eq_pmf {α : ℝ} (hα : 0 ≤ α) (N k : ℕ) :
    ReaderDB.poissonW (α * N) k = poissonPMFReal (Real.toNNReal (α * N)) k := by
  have h : (0 : ℝ) ≤ α * N := mul_nonneg hα (Nat.cast_nonneg N)
  simp only [ReaderDB.poissonW, poissonPMFReal, Real.coe_toNNReal _ h]

theorem Fpress_eq_pressureC {μθ : Measure (ReaderDC.Theta p)} [IsProbabilityMeasure μθ]
    (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (hθ : Integrable (fun θ : ReaderDC.Theta p => ‖θ‖) μθ)
    (hh : Integrable (fun x : ℝ => |x|) μh) {α : ℝ} (hα : 0 ≤ α) (N : ℕ) :
    ReaderDB.Fpress μθ μh α N = ReaderDC.pressure α μθ μh N := by
  unfold ReaderDB.Fpress ReaderDB.ElogZ ReaderDC.pressure
  congr 1
  refine tsum_congr fun k => ?_
  rw [integral_disorderLaw _ _ hθ hh, poissonW_eq_pmf hα]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun θs => ?_)
  refine integral_congr_ae (Eventually.of_forall fun h => ?_)
  exact avgLogZ_eq θs h

end D3core

/-! ## D1: reader C's data ⇒ frozen model -/

section D1
variable {p : ℕ}

/-- Reader C's coupling is a (positive) reader-B representation of `μθ`. -/
theorem exists_rep_of_hfacC {μθ : Measure (ReaderDC.Theta p)} (hfac : HFacC p μθ) :
    ∃ R : ReaderDB.Representation p μθ, R.Positive := by
  obtain ⟨Ω, mΩ, P, hP, θ', a, b, f, hθm, ham, hbm, hfm, hlaw, hid, hapos, hbd, hfi, hfd, hind,
    hmom⟩ := hfac
  let R : ReaderDB.Representation p μθ :=
    { Ω := Ω, P := P, θ := θ', a := a, b := b, f := f
      θ_meas := hθm, a_meas := ham, b_meas := hbm, f_meas := hfm, law := hlaw
      a_pos := Eventually.of_forall hapos
      factor := Eventually.of_forall hid
      bound := ae_all_iff.2 hbd
      f_indep := hfi
      f_ident := fun l l' => ⟨(hfm l).aemeasurable, (hfm l').aemeasurable, hfd l l'⟩
      b_indep := (indepFun_iff_indep_iSup b f).2 hind }
  exact ⟨R, hmom⟩

theorem hintB_of_hintC {μθ : Measure (ReaderDC.Theta p)} {μh : Measure ℝ} (hint : HintC μθ μh) :
    Integrable (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) μθ ∧
      Integrable (fun h : ℝ => |h|) μh := by
  refine ⟨?_, hint.2⟩
  have : (fun θ : ReaderDB.Theta p => ReaderDB.Bnorm θ) = fun θ => ReaderDC.Bsup θ :=
    funext Bnorm_eq_Bsup
  rw [this]
  exact hint.1

theorem integrable_norm_of_hintC {μθ : Measure (ReaderDC.Theta p)} {μh : Measure ℝ}
    (hint : HintC μθ μh) : Integrable (fun θ : ReaderDC.Theta p => ‖θ‖) μθ := by
  have : (fun θ : ReaderDC.Theta p => ‖θ‖) = fun θ => ReaderDC.Bsup θ := funext norm_eq_Bsup
  rw [this]
  exact hint.1

/-- D3 from the reader side: reader C's `pressure` is the frozen `pressure` of `modelOfRep`. -/
theorem pressureC_eq_pressure_modelOfRep {μθ : Measure (ReaderDC.Theta p)}
    [IsProbabilityMeasure μθ] {α : ℝ} (hα : 0 ≤ α) (μh : Measure ℝ) [IsProbabilityMeasure μh]
    (R : ReaderDB.Representation p μθ) (hint : HintC μθ μh) (N : ℕ) :
    ReaderDC.pressure α μθ μh N = pressure (modelOfRep α R μh) N := by
  rw [← Fpress_eq_pressureC μh (integrable_norm_of_hintC hint) hint.2 hα N]
  exact Fpress_eq_pressure_modelOfRep hα μh R (hintB_of_hintC hint) N

/-- D1 packaged: reader C's data ⇒ an admissible frozen model with the same `θ`-law, field law,
density and `F_N` (for every `N`). -/
theorem readerC_data_to_frozen (hp : Even p) (hp2 : 2 ≤ p) {α : ℝ} (hα : 0 < α)
    {μθ : Measure (ReaderDC.Theta p)} [IsProbabilityMeasure μθ] (μh : Measure ℝ)
    [IsProbabilityMeasure μh] (hint : HintC μθ μh) (hfac : HFacC p μθ) :
    ∃ M : Model p, Admissible M ∧ thetaLaw M = μθ ∧ M.field.toMeasure = μh ∧
      (M.alpha : ℝ) = α ∧ ∀ N, pressure M N = ReaderDC.pressure α μθ μh N := by
  obtain ⟨R, hR⟩ := exists_rep_of_hfacC hfac
  exact ⟨modelOfRep α R μh, admissible_modelOfRep hp hp2 hα μh R hR (hintB_of_hintC hint),
    modelOfRep_theta α R μh, rfl, modelOfRep_alpha hα.le R μh,
    fun N => (pressureC_eq_pressure_modelOfRep hα.le μh R hint N).symm⟩

theorem tendsto_pressureC_iff_frozen (hp : Even p) (hp2 : 2 ≤ p) {α : ℝ} (hα : 0 < α)
    {μθ : Measure (ReaderDC.Theta p)} [IsProbabilityMeasure μθ] (μh : Measure ℝ)
    [IsProbabilityMeasure μh] (hint : HintC μθ μh) (hfac : HFacC p μθ) :
    ∃ M : Model p, Admissible M ∧ thetaLaw M = μθ ∧ M.field.toMeasure = μh ∧
      (M.alpha : ℝ) = α ∧ ∀ L : ℝ,
        (Tendsto (ReaderDC.pressure (p := p) α μθ μh) atTop (𝓝 L) ↔
          Tendsto (pressure M) atTop (𝓝 L)) := by
  obtain ⟨M, hM, h1, h2, h3, h4⟩ := readerC_data_to_frozen hp hp2 hα μh hint hfac
  refine ⟨M, hM, h1, h2, h3, fun L => ?_⟩
  have : pressure M = ReaderDC.pressure (p := p) α μθ μh := funext h4
  rw [this]

end D1

/-! ## D2: frozen model ⇒ reader C's data, by modification on a null set (L1c) -/

section D2
variable {p : ℕ}

/-- The set where the frozen factorization (with `a > 0` and the strict bound) holds. -/
def goodSet (p : ℕ) : Set (InteractionSample p) :=
  {z | 0 < z.2.1 ∧ ∀ s : Fin p → Spin,
    Real.exp (z.1 s) = z.2.1 * (1 + z.2.2.1 * ∏ l, z.2.2.2 l (s l)) ∧
    |z.2.2.1 * ∏ l, z.2.2.2 l (s l)| < 1}

theorem measurableSet_goodSet : MeasurableSet (goodSet p) := measurableSet_factorization p

theorem ae_mem_goodSet (M : Model p) (hM : Admissible M) :
    ∀ᵐ z ∂M.disorder.toMeasure, z ∈ goodSet p := hM.factorization

open Classical in
/-- `θ` modified off `goodSet`: `0` there. -/
noncomputable def thetaC (z : InteractionSample p) : ReaderDC.Theta p :=
  if z ∈ goodSet p then z.1 else 0

open Classical in
/-- `a` modified off `goodSet`: `1` there. -/
noncomputable def aC (z : InteractionSample p) : ℝ := if z ∈ goodSet p then z.2.1 else 1

open Classical in
/-- `b` modified off `goodSet`: `0` there. -/
noncomputable def bC (z : InteractionSample p) : ℝ := if z ∈ goodSet p then z.2.2.1 else 0

theorem measurable_thetaC : Measurable (thetaC (p := p)) :=
  Measurable.ite measurableSet_goodSet measurable_fst measurable_const

theorem measurable_aC : Measurable (aC (p := p)) :=
  Measurable.ite measurableSet_goodSet (by fun_prop) measurable_const

theorem measurable_bC : Measurable (bC (p := p)) :=
  Measurable.ite measurableSet_goodSet (by fun_prop) measurable_const

theorem thetaC_ae (M : Model p) (hM : Admissible M) :
    thetaC =ᵐ[M.disorder.toMeasure] Prod.fst := by
  filter_upwards [ae_mem_goodSet M hM] with z hz
  simp [thetaC, hz]

theorem bC_ae (M : Model p) (hM : Admissible M) :
    bC =ᵐ[M.disorder.toMeasure] fun z => z.2.2.1 := by
  filter_upwards [ae_mem_goodSet M hM] with z hz
  simp [bC, hz]

/-- The identity `e^θ = a (1 + b ∏ f)` for the modified coupling holds at EVERY point. -/
theorem factor_sure (z : InteractionSample p) (s : Fin p → Bool) :
    Real.exp (thetaC z s) = aC z * (1 + bC z * ∏ ℓ : Fin p, z.2.2.2 ℓ (s ℓ)) := by
  by_cases hz : z ∈ goodSet p
  · simp only [thetaC, aC, bC, if_pos hz]
    exact (hz.2 s).1
  · simp [thetaC, aC, bC, hz]

theorem aC_pos (z : InteractionSample p) : 0 < aC z := by
  by_cases hz : z ∈ goodSet p
  · simp only [aC, if_pos hz]
    exact hz.1
  · simp [aC, hz]

/-- D2 for `hfac`: an admissible frozen model gives reader C's coupling for `thetaLaw M`, on
`Ω = InteractionSample p` with the modified `(θ, a, b)` and the coordinate `f`. -/
theorem hfacC_of_admissible (M : Model p) (hM : Admissible M) : HFacC p (thetaLaw M) := by
  have hae := ae_mem_goodSet M hM
  have hbe := bC_ae M hM
  refine ⟨InteractionSample p, inferInstance, M.disorder.toMeasure, inferInstance, thetaC, aC, bC,
    fun ℓ z => z.2.2.2 ℓ, measurable_thetaC, measurable_aC, measurable_bC,
    fun ℓ => by fun_prop, Measure.map_congr (thetaC_ae M hM), factor_sure, aC_pos, ?_,
    hM.independent_f, fun l l' => (hM.identically_distributed_f l l').map_eq, ?_, ?_⟩
  · intro s
    filter_upwards [hae] with z hz
    simp only [bC, if_pos hz]
    exact (hz.2 s).2
  · exact (indepFun_iff_indep_iSup bC (fun ℓ (z : InteractionSample p) => z.2.2.2 ℓ)).1
      (hM.independent_b.congr hbe.symm EventuallyEq.rfl)
  · intro n hn
    have hpow : (fun z => (-bC z) ^ n) =ᵐ[M.disorder.toMeasure]
        fun z : InteractionSample p => (-z.2.2.1) ^ n :=
      hbe.mono fun z hz => by simp only [hz]
    refine ⟨(hM.finite_b_moments n hn).congr hpow.symm, ?_⟩
    rw [integral_congr_ae hpow]
    exact hM.positivity n hn

/-- D2 for `hint`. -/
theorem hintC_of_admissible (M : Model p) (hM : Admissible M) :
    HintC (thetaLaw M) M.field.toMeasure := by
  refine ⟨?_, hM.field_integrable⟩
  have : (fun θ : ReaderDC.Theta p => ReaderDC.Bsup θ) = fun θ => ‖θ‖ :=
    funext fun θ => (norm_eq_Bsup θ).symm
  rw [this, integrable_map_measure continuous_norm.aestronglyMeasurable
    measurable_fst.aemeasurable]
  exact hM.interaction_integrable

end D2

/-! ## D3: the frozen `pressure` is reader C's `pressure` -/

section D3
variable {p : ℕ}

theorem pressure_eq_pressureC (M : Model p)
    (hD : Integrable (fun z : InteractionSample p => ‖z.1‖) M.disorder.toMeasure)
    (hF : Integrable (fun h : ℝ => |h|) M.field.toMeasure) (N : ℕ) :
    pressure M N = ReaderDC.pressure (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure N := by
  have hθ : Integrable (fun θ : ReaderDC.Theta p => ‖θ‖) (thetaLaw M) :=
    (integrable_map_measure continuous_norm.aestronglyMeasurable
      measurable_fst.aemeasurable).2 hD
  rw [pressure_eq_Fpress M hD hF N, Fpress_eq_pressureC _ hθ hF M.alpha.coe_nonneg N]

theorem pressure_eq_pressureC_of_admissible (M : Model p) (hM : Admissible M) (N : ℕ) :
    pressure M N = ReaderDC.pressure (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure N :=
  pressure_eq_pressureC M hM.interaction_integrable hM.field_integrable N

theorem tendsto_pressure_iff_C (M : Model p) (hM : Admissible M) (L : ℝ) :
    Tendsto (pressure M) atTop (𝓝 L) ↔
      Tendsto (ReaderDC.pressure (p := p) (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure)
        atTop (𝓝 L) := by
  have : pressure M = ReaderDC.pressure (p := p) (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure :=
    funext (pressure_eq_pressureC_of_admissible M hM)
  rw [this]

end D3

/-! ## Packaged D2 -/

section Packaged
variable {p : ℕ}

/-- Frozen model ⇒ every hypothesis of `ReaderDC.reading_main` for
`(M.alpha, thetaLaw M, M.field)`, with the same `F_N` for every `N`. -/
theorem frozen_to_readerC_data (M : Model p) (hM : Admissible M) :
    (Even p ∧ 2 ≤ p ∧ 0 < (M.alpha : ℝ) ∧ HintC (thetaLaw M) M.field.toMeasure ∧
      HFacC p (thetaLaw M)) ∧
    ∀ N, pressure M N = ReaderDC.pressure (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure N :=
  ⟨⟨hM.even, hM.arity, by exact_mod_cast hM.density, hintC_of_admissible M hM,
    hfacC_of_admissible M hM⟩, pressure_eq_pressureC_of_admissible M hM⟩

end Packaged

end ClosureD

#print axioms ClosureD.norm_eq_Bsup
#print axioms ClosureD.indepFun_iff_indep_iSup
#print axioms ClosureD.avgLogZ_eq
#print axioms ClosureD.Fpress_eq_pressureC
#print axioms ClosureD.exists_rep_of_hfacC
#print axioms ClosureD.pressureC_eq_pressure_modelOfRep
#print axioms ClosureD.readerC_data_to_frozen
#print axioms ClosureD.tendsto_pressureC_iff_frozen
#print axioms ClosureD.factor_sure
#print axioms ClosureD.hfacC_of_admissible
#print axioms ClosureD.hintC_of_admissible
#print axioms ClosureD.pressure_eq_pressureC
#print axioms ClosureD.pressure_eq_pressureC_of_admissible
#print axioms ClosureD.tendsto_pressure_iff_C
#print axioms ClosureD.frozen_to_readerC_data
