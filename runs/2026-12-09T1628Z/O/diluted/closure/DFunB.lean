import Mathlib
import ComparatorChallenges.DilutedSpin
import Readings.DilutedB
import Closure.DGiry
import Closure.DJunk
import Closure.DMeas
import Closure.DHierB
import Closure.DModelB

/-!
# Closure.DFunB: reader B's functional and `Phi_r` versus the frozen `functional` and `phi`

Referee lemmas L6, L8, L9 for reader B (`ReaderDB`), on top of DHierB (`hierB`), DMeas (no junk in
`logMean`) and DModelB (`thetaLaw`, Poisson weights).

* **F1 (L6)** `Tpm_hierB_exp` (any depth `n ≤ r`, exponents `m' j = mB (k + 1 + j)` with
  `k + n = r`), `Tpm_hierB_eq`, `Tpm_hierB_eq_of_mem_Icc`: reader B's nested power mean on
  transported states is `exp ∘ logMean`, for exponents `mB (i+1) = m i`, `0 < m i`.
* **F2** `ElogT_hierB_eq_trialLog`, applied to `Vs` (`ElogT_Vs_eq_trialLog_siteLog`; `log Vs =
  siteLog`, `log_Vs_eq_siteLog`) and to `Ve` (`ElogT_Ve_eq_trialLog_edge`; `Ve = edge`, `rfl`).
* **F3 (L9)** `Bfun_hierB_eq_functional`: the site term (series over `k`, product over `(θs, h)`,
  θ-marginal) and the edge term (θ-marginal, `α (p - 1)` with `2 ≤ p`) agree.
* **F4 (L8)** `exponents_iff_adm`, `mBOf` (a representative), `Bfun_congr_adm`, `Phi_eq_phi`,
  `variationalValue_eq_iInf_Phi`, `Phi_congr`.
-/

namespace ClosureD

open OAI.DilutedSpinGlass
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal NNReal Topology

attribute [local instance] OAI.DilutedSpinGlass.instMeasurableSpaceCarrier_challenge
  OAI.DilutedSpinGlass.instBorelSpaceCarrier_challenge

/-! ## F1: power form = log-exp form -/

section F1
variable {ι : Type} [Fintype ι]

theorem Tpm_hierB_exp (mB : ℕ → ℝ) (r : ℕ) (V g : (ι → ℝ) → ℝ)
    (hVg : ∀ x, V x = Real.exp (g x)) (hg : Measurable g) {c : ℝ} (hgc : ∀ x, |g x| ≤ c) :
    ∀ (n k : ℕ), k + n = r → ∀ (m' : Fin n → ℝ), (∀ j : Fin n, m' j = mB (k + 1 + j)) →
      (∀ j, 0 < m' j) → ∀ η : ι → Hierarchy n,
      ReaderDB.Tpm mB r V n (fun i => hierB n (η i)) = Real.exp (logMean n g m' η)
  | 0, k, _, m', _, _, η => by
    show V (fun i => hierB 0 (η i)) = Real.exp (g η)
    exact hVg η
  | n + 1, k, hk, m', hm'eq, hm'pos, η => by
    have hrn : r - n = k + 1 := by omega
    have ih := Tpm_hierB_exp mB r V g hVg hg hgc n (k + 1) (by omega) (fun i => m' i.succ)
      (fun j => by
        show m' j.succ = mB (k + 1 + 1 + j)
        rw [hm'eq j.succ, Fin.val_succ]
        congr 1
        omega)
      (fun j => hm'pos j.succ)
    have hm'0 : m' 0 = mB (r - n) := by rw [hm'eq 0, hrn]; simp
    have ha : mB (r - n) ≠ 0 := by rw [← hm'0]; exact (hm'pos 0).ne'
    have hinner : ∀ x : ι → Hierarchy n,
        ReaderDB.Tpm mB r V n (fun i => hierB n (x i)) ^ mB (r - n) =
          Real.exp (m' 0 * logMean n g (fun i => m' i.succ) x) := by
      intro x
      rw [ih x, ← Real.exp_mul, hm'0, mul_comm]
    show (∫ y, (ReaderDB.Tpm mB r V n y) ^ (mB (r - n))
        ∂(Measure.pi fun ω => ReaderDB.Msg.meas (hierB (n + 1) (η ω)))) ^ (1 / mB (r - n)) = _
    rw [integral_pi_meas_hierB n η]
    simp only [hinner]
    rw [← logMean_succ_exp hg hgc m' hm'pos η, ← Real.exp_mul, hm'0]
    congr 1
    field_simp

/-- **F1 (L6).** Reader B's nested power mean, at the top level and on transported states, is the
exponential of the frozen `logMean` (exponents `mB (i+1) = m i`). -/
theorem Tpm_hierB_eq (mB : ℕ → ℝ) (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) {V : (ι → ℝ) → ℝ} (hV : Measurable V)
    (hVpos : ∀ x, 0 < V x) {c : ℝ} (hVc : ∀ x, |Real.log (V x)| ≤ c) (η : ι → Hierarchy r) :
    ReaderDB.Tpm mB r V r (fun i => hierB r (η i)) =
      Real.exp (logMean r (fun x => Real.log (V x)) m η) :=
  Tpm_hierB_exp mB r V (fun x => Real.log (V x)) (fun x => (Real.exp_log (hVpos x)).symm)
    hV.log hVc r 0 (by omega) m
    (fun j => by rw [← hmB j]; congr 1; omega) hm η

/-- F1 in the form asked for: `V` with values in `[e^{-c}, e^{c}]`. -/
theorem Tpm_hierB_eq_of_mem_Icc (mB : ℕ → ℝ) (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) {V : (ι → ℝ) → ℝ} (hV : Measurable V) {c : ℝ}
    (hVc : ∀ x, V x ∈ Set.Icc (Real.exp (-c)) (Real.exp c)) (η : ι → Hierarchy r) :
    ReaderDB.Tpm mB r V r (fun i => hierB r (η i)) =
      Real.exp (logMean r (fun x => Real.log (V x)) m η) := by
  have hpos : ∀ x, 0 < V x := fun x => (Real.exp_pos _).trans_le (hVc x).1
  refine Tpm_hierB_eq mB r m hm hmB hV hpos (c := c) (fun x => ?_) η
  rw [abs_le]
  exact ⟨(Real.le_log_iff_exp_le (hpos x)).2 (hVc x).1,
    (Real.log_le_iff_le_exp (hpos x)).2 (hVc x).2⟩

/-- **F2.** `E log T_0 V` (reader B) is the frozen `trialLog` of `log V`. -/
theorem ElogT_hierB_eq_trialLog (mB : ℕ → ℝ) (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) (ζ : Hierarchy (r + 1)) {V : (ι → ℝ) → ℝ}
    (hV : Measurable V) (hVpos : ∀ x, 0 < V x) {c : ℝ} (hVc : ∀ x, |Real.log (V x)| ≤ c) :
    ReaderDB.ElogT mB r (hierB (r + 1) ζ) V = trialLog r ζ m (fun x => Real.log (V x)) := by
  rw [ElogT_hierB]
  unfold trialLog
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [Tpm_hierB_eq mB r m hm hmB hV hVpos hVc x, Real.log_exp]

end F1

/-! ## The two integrands: reader B's `Vs`, `Ve` versus the frozen `siteLog`, `edge` -/

section Integrands
variable {p : ℕ}

theorem Vs_pos {k : ℕ} (θs : Fin k → ReaderDB.Theta p) (h : ℝ) (x : Fin k × Fin (p - 1) → ℝ) :
    0 < ReaderDB.Vs θs h x := by
  unfold ReaderDB.Vs
  exact mul_pos (by norm_num) (Finset.sum_pos (fun ε _ => Real.exp_pos _) Finset.univ_nonempty)

theorem log_Vs_eq_siteLog {k : ℕ} (theta : Fin k → InteractionSample p) (h : ℝ)
    (x : Fin k × Fin (p - 1) → ℝ) :
    Real.log (ReaderDB.Vs (fun j => (theta j).1) h x) = siteLog theta h x := by
  unfold ReaderDB.Vs siteLog
  rw [one_div_mul_eq_div]
  rfl

/-- A frozen interaction sample with given `θ` (the other coordinates are irrelevant here). -/
def liftTheta {k : ℕ} (θs : Fin k → ReaderDB.Theta p) : Fin k → InteractionSample p :=
  fun j => (θs j, 0, 0, fun _ _ => 0)

theorem abs_log_Vs_le {k : ℕ} (θs : Fin k → ReaderDB.Theta p) (h : ℝ) :
    ∀ x, |Real.log (ReaderDB.Vs θs h x)| ≤ |h| + ∑ j, ‖θs j‖ := by
  intro x
  have e : Real.log (ReaderDB.Vs θs h x) = siteLog (liftTheta θs) h x :=
    log_Vs_eq_siteLog (liftTheta θs) h x
  rw [e]
  exact abs_siteLog_le (liftTheta θs) h x

theorem measurable_Vs {k : ℕ} (θs : Fin k → ReaderDB.Theta p) (h : ℝ) :
    Measurable (fun x => ReaderDB.Vs θs h x) := by
  unfold ReaderDB.Vs ReaderDB.Utheta ReaderDB.qx
  fun_prop

theorem measurable_log_Vs_joint {k : ℕ} :
    Measurable (fun w : ((Fin k → ReaderDB.Theta p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
      Real.log (ReaderDB.Vs w.1.1 w.1.2 w.2)) := by
  unfold ReaderDB.Vs ReaderDB.Utheta ReaderDB.qx
  fun_prop

theorem edge_pos (θ : Interaction p) (x : Fin p → ℝ) : 0 < edge θ x := by
  unfold edge
  exact Finset.sum_pos (fun s _ => mul_pos (Real.exp_pos _)
    (Finset.prod_pos fun l _ => q_pos _ _)) Finset.univ_nonempty

theorem Ve_eq_edge (θ : ReaderDB.Theta p) (x : Fin p → ℝ) : ReaderDB.Ve θ x = edge θ x := rfl

theorem measurable_Ve (θ : ReaderDB.Theta p) : Measurable (fun x => ReaderDB.Ve θ x) := by
  unfold ReaderDB.Ve ReaderDB.Ctheta ReaderDB.qx
  fun_prop

/-- F2 for the site integrand. -/
theorem ElogT_Vs_eq_trialLog_siteLog (mB : ℕ → ℝ) (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) (ζ : Hierarchy (r + 1)) {k : ℕ}
    (theta : Fin k → InteractionSample p) (h : ℝ) :
    ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Vs (fun j => (theta j).1) h) =
      trialLog r ζ m (siteLog theta h) := by
  rw [ElogT_hierB_eq_trialLog mB r m hm hmB ζ (measurable_Vs _ h) (Vs_pos _ h)
    (abs_log_Vs_le _ h)]
  simp only [log_Vs_eq_siteLog]

/-- F2 for the edge integrand. -/
theorem ElogT_Ve_eq_trialLog_edge (mB : ℕ → ℝ) (r : ℕ) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) (ζ : Hierarchy (r + 1)) (θ : ReaderDB.Theta p) :
    ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Ve θ) =
      trialLog r ζ m (fun x => Real.log (edge θ x)) :=
  ElogT_hierB_eq_trialLog mB r m hm hmB ζ (measurable_Ve θ) (fun x => edge_pos θ x)
    (fun x => abs_log_edge_le θ x)

end Integrands

/-! ## F3 (L9): `Bfun = functional` -/

section F3
variable {p : ℕ}

theorem integrable_norm_thetaLaw (M : Model p) (hM : Admissible M) :
    Integrable (fun θ : ReaderDB.Theta p => ‖θ‖) (thetaLaw M) :=
  (integrable_map_measure continuous_norm.aestronglyMeasurable
    measurable_fst.aemeasurable).2 hM.interaction_integrable

/-- The site term for a fixed number `k` of neighbours. -/
theorem site_k_eq (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mB : ℕ → ℝ) (hmB : ∀ i : Fin r, mB (i + 1) = m i)
    (k : ℕ) :
    ∫ ω, ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Vs (p := p) (k := k) ω.1 ω.2)
        ∂((Measure.pi fun _ : Fin k => thetaLaw M).prod M.field.toMeasure) =
      ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure) := by
  have h1 : ∀ ω : (Fin k → ReaderDB.Theta p) × ℝ,
      ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Vs ω.1 ω.2) =
        trialLog r ζ m (fun x => Real.log (ReaderDB.Vs ω.1 ω.2 x)) := fun ω =>
    ElogT_hierB_eq_trialLog mB r m hm hmB ζ (measurable_Vs ω.1 ω.2) (Vs_pos ω.1 ω.2)
      (abs_log_Vs_le ω.1 ω.2)
  simp only [h1]
  have hSm : Measurable (fun ω : (Fin k → ReaderDB.Theta p) × ℝ =>
      trialLog r ζ m (fun x => Real.log (ReaderDB.Vs ω.1 ω.2 x))) :=
    measurable_trialLog_param r ζ m
      (G := fun w : ((Fin k → ReaderDB.Theta p) × ℝ) × (Fin k × Fin (p - 1) → ℝ) =>
        Real.log (ReaderDB.Vs w.1.1 w.1.2 w.2)) measurable_log_Vs_joint
  have hθ := integrable_norm_thetaLaw M hM
  have hSi : Integrable (fun ω : (Fin k → ReaderDB.Theta p) × ℝ =>
      trialLog r ζ m (fun x => Real.log (ReaderDB.Vs ω.1 ω.2 x)))
      ((Measure.pi fun _ : Fin k => thetaLaw M).prod M.field.toMeasure) := by
    refine Integrable.mono' ((hM.field_integrable.comp_snd _).add
      ((integrable_sum_eval (thetaLaw M) hθ).comp_fst _)) hSm.aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs]
    exact trialLog_abs_le r ζ m _ _ (abs_log_Vs_le ω.1 ω.2)
  rw [integral_prod _ hSi]
  have hpi := Measure.pi_map_pi (μ := fun _ : Fin k => M.disorder.toMeasure)
    (f := fun _ => (Prod.fst : InteractionSample p → ReaderDB.Theta p))
    (fun _ => measurable_fst.aemeasurable)
  have hφ : Measurable (fun x : Fin k → InteractionSample p => fun i => (x i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have hInner : StronglyMeasurable (fun θs : Fin k → ReaderDB.Theta p =>
      ∫ h, trialLog r ζ m (fun x => Real.log (ReaderDB.Vs θs h x)) ∂M.field.toMeasure) :=
    hSm.stronglyMeasurable.integral_prod_right' (ν := M.field.toMeasure)
  unfold thetaLaw
  rw [← hpi, integral_map hφ.aemeasurable hInner.aestronglyMeasurable]
  simp only [log_Vs_eq_siteLog]

/-- The site term (Poisson mixture over `k`). -/
theorem site_term_eq (M : Model p) (hM : Admissible M) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mB : ℕ → ℝ) (hmB : ∀ i : Fin r, mB (i + 1) = m i) :
    (∑' k : ℕ, ReaderDB.poissonW ((M.alpha : ℝ) * p) k *
        ∫ ω, ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Vs (p := p) (k := k) ω.1 ω.2)
          ∂((Measure.pi fun _ : Fin k => thetaLaw M).prod M.field.toMeasure)) =
      ∫ k : ℕ, ∫ theta : Fin k → InteractionSample p,
        ∫ h : ℝ, trialLog r ζ m (siteLog theta h) ∂M.field.toMeasure
        ∂Measure.pi (fun _ : Fin k => M.disorder.toMeasure)
      ∂poissonMeasure (M.alpha * p) := by
  rw [integral_poissonMeasure]
  refine tsum_congr fun k => ?_
  rw [smul_eq_mul, poissonW_eq, site_k_eq M hM r ζ m hm mB hmB k]

/-- The edge term. -/
theorem edge_term_eq (M : Model p) (r : ℕ) (ζ : Hierarchy (r + 1))
    (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mB : ℕ → ℝ) (hmB : ∀ i : Fin r, mB (i + 1) = m i) :
    ∫ θ, ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Ve θ) ∂(thetaLaw M) =
      ∫ theta : InteractionSample p,
        trialLog r ζ m (fun x => Real.log (edge theta.1 x)) ∂M.disorder.toMeasure := by
  have h1 : ∀ θ : ReaderDB.Theta p, ReaderDB.ElogT mB r (hierB (r + 1) ζ) (ReaderDB.Ve θ) =
      trialLog r ζ m (fun x => Real.log (edge θ x)) := fun θ =>
    ElogT_hierB_eq_trialLog mB r m hm hmB ζ (measurable_Ve θ) (fun x => edge_pos θ x)
      (fun x => abs_log_edge_le θ x)
  simp only [h1]
  have hm2 : Measurable (fun θ : ReaderDB.Theta p =>
      trialLog r ζ m (fun x => Real.log (edge θ x))) :=
    measurable_trialLog_param r ζ m
      (G := fun w : ReaderDB.Theta p × (Fin p → ℝ) => Real.log (edge w.1 w.2))
      (by unfold edge q; fun_prop)
  unfold thetaLaw
  rw [integral_map measurable_fst.aemeasurable hm2.aestronglyMeasurable]

/-- **F3 (L9).** Reader B's functional on the transported `ζ` is the frozen `functional`. -/
theorem Bfun_hierB_eq_functional (M : Model p) (hM : Admissible M) (r : ℕ)
    (ζ : Hierarchy (r + 1)) (m : Fin r → ℝ) (hm : ∀ i, 0 < m i) (mB : ℕ → ℝ)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) :
    ReaderDB.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r mB (hierB (r + 1) ζ) =
      functional M r ζ m := by
  unfold ReaderDB.Bfun functional
  have hp : 1 ≤ p := by have := hM.arity; omega
  rw [site_term_eq M hM r ζ m hm mB hmB, edge_term_eq M r ζ m hm mB hmB,
    Nat.cast_sub hp, Nat.cast_one]

end F3

/-! ## F4 (L8): exponents, `Phi = phi`, `variationalValue = ⨅ Phi` -/

section F4
variable {p : ℕ}

theorem exponents_iff_adm {r : ℕ} (m : Fin r → ℝ) (mB : ℕ → ℝ)
    (hmB : ∀ i : Fin r, mB (i + 1) = m i) : Exponents m ↔ ReaderDB.Adm r mB := by
  constructor
  · rintro ⟨hmono, hb⟩
    refine ⟨fun i h1 h2 => ?_, fun i j h1 hij hj => ?_⟩
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have e : mB (i' + 1) = m ⟨i', by omega⟩ := hmB ⟨i', by omega⟩
      rw [e]
      exact hb _
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have e1 : mB (i' + 1) = m ⟨i', by omega⟩ := hmB ⟨i', by omega⟩
      have e2 : mB (j' + 1) = m ⟨j', by omega⟩ := hmB ⟨j', by omega⟩
      rw [e1, e2]
      exact hmono (Fin.mk_lt_mk.2 (by omega))
  · rintro ⟨hb, hmono⟩
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · rw [← hmB a, ← hmB b]
      have : (a : ℕ) < b := hab
      exact hmono _ _ (by omega) (by omega) (by have := b.isLt; omega)
    · rw [← hmB i]
      exact hb _ (by omega) (by have := i.isLt; omega)

/-- A representative `ℕ → ℝ` of `m : Fin r → ℝ` (value `0` off `1..r`). -/
noncomputable def mBOf {r : ℕ} (m : Fin r → ℝ) : ℕ → ℝ :=
  fun n => if h : n - 1 < r then m ⟨n - 1, h⟩ else 0

theorem mBOf_succ {r : ℕ} (m : Fin r → ℝ) (i : Fin r) : mBOf m (i + 1) = m i := by
  have h : (i : ℕ) + 1 - 1 < r := by simp
  rw [mBOf, dif_pos h]
  exact congrArg m (Fin.ext (by simp))

/-- `Bfun` depends on `mB` only through `mB 1, …, mB r` (for `mB` admissible; then `mB'` agreeing
with it on `1..r` is admissible too). -/
theorem Bfun_congr_adm (M : Model p) (hM : Admissible M) (r : ℕ) (ζ' : ReaderDB.Msg (r + 1))
    (mB mB' : ℕ → ℝ) (hA : ReaderDB.Adm r mB)
    (h : ∀ i, 1 ≤ i → i ≤ r → mB i = mB' i) :
    ReaderDB.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r mB ζ' =
      ReaderDB.Bfun (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r mB' ζ' := by
  rw [← hierB_apply_symm_apply (r + 1) ζ',
    Bfun_hierB_eq_functional M hM r _ (fun i => mB (i + 1))
      (fun i => (hA.1 (i + 1) (by omega) (by have := i.isLt; omega)).1) mB (fun i => rfl),
    Bfun_hierB_eq_functional M hM r _ (fun i => mB (i + 1))
      (fun i => (hA.1 (i + 1) (by omega) (by have := i.isLt; omega)).1) mB'
      (fun i => (h (i + 1) (by omega) (by have := i.isLt; omega)).symm)]

/-- **F4.** `Phi_r` of reader B (on the model's data) is the frozen `phi M r`. -/
theorem Phi_eq_phi (M : Model p) (hM : Admissible M) (r : ℕ) :
    ReaderDB.Phi (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r = phi M r := by
  unfold ReaderDB.Phi phi
  congr 1
  ext v
  constructor
  · rintro ⟨ζ', mB, hA, rfl⟩
    have hpos : ∀ i : Fin r, 0 < mB (i + 1) :=
      fun i => (hA.1 (i + 1) (by omega) (by have := i.isLt; omega)).1
    refine ⟨(hierB (r + 1)).symm ζ', fun i => mB (i + 1),
      (exponents_iff_adm _ mB (fun i => rfl)).2 hA, ?_⟩
    rw [← Bfun_hierB_eq_functional M hM r _ _ hpos mB (fun i => rfl), hierB_apply_symm_apply]
  · rintro ⟨ζ, m, hE, rfl⟩
    exact ⟨hierB (r + 1) ζ, mBOf m, (exponents_iff_adm m _ (mBOf_succ m)).1 hE,
      (Bfun_hierB_eq_functional M hM r ζ m (fun i => (hE.2 i).1) _ (mBOf_succ m)).symm⟩

theorem variationalValue_eq_iInf_Phi (M : Model p) (hM : Admissible M) :
    variationalValue M = ⨅ r : ℕ, ReaderDB.Phi (M.alpha : ℝ) (thetaLaw M) M.field.toMeasure r := by
  unfold variationalValue
  congr 1
  funext r
  exact (Phi_eq_phi M hM r).symm

theorem Phi_congr {μ₁ μ₂ : Measure (ReaderDB.Theta p)} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {ν₁ ν₂ : Measure ℝ} [IsProbabilityMeasure ν₁]
    [IsProbabilityMeasure ν₂] (h1 : μ₁ = μ₂) (h2 : ν₁ = ν₂) (α : ℝ) (r : ℕ) :
    ReaderDB.Phi α μ₁ ν₁ r = ReaderDB.Phi α μ₂ ν₂ r := by
  subst h1 h2
  rfl

end F4

end ClosureD

#print axioms ClosureD.Tpm_hierB_exp
#print axioms ClosureD.Tpm_hierB_eq
#print axioms ClosureD.Tpm_hierB_eq_of_mem_Icc
#print axioms ClosureD.ElogT_hierB_eq_trialLog
#print axioms ClosureD.log_Vs_eq_siteLog
#print axioms ClosureD.ElogT_Vs_eq_trialLog_siteLog
#print axioms ClosureD.ElogT_Ve_eq_trialLog_edge
#print axioms ClosureD.site_k_eq
#print axioms ClosureD.site_term_eq
#print axioms ClosureD.edge_term_eq
#print axioms ClosureD.Bfun_hierB_eq_functional
#print axioms ClosureD.exponents_iff_adm
#print axioms ClosureD.Bfun_congr_adm
#print axioms ClosureD.Phi_eq_phi
#print axioms ClosureD.variationalValue_eq_iInf_Phi
#print axioms ClosureD.Phi_congr
#print axioms ClosureD.mBOf_succ
