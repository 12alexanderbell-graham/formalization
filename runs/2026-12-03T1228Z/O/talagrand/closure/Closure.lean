import Readings.talagrand
import ComparatorChallenges.TalagrandExpectationThreshold
import ComparatorChallenges.TalagrandDiscreteConvexity

/-!
# Closure of family `talagrand` (target O, run 2026-12-03T1228Z)

Frozen statements: `OAI.TalagrandThreshold.talagrand_expectation_threshold_equivalence` (FT) and
`OAI.TalagrandDiscreteConvexity.talagrand_discrete_convexity` (FC); scope document 175.
Readers' set-valued families `F : Set (Finset X)` are transported by `toFam F = univ.filter (· ∈ F)`;
`int_eq`, `frac_eq` identify the readers' feasible sets with the frozen `integralFeasible`,
`fractionalFeasible`; `A_mu`, `A_muC`, `B_mu`, `C_mu` identify the three Bernoulli measures (indicator,
product `∏ (p or 1-p)`, filtered sum) with the frozen `familyMeasure`.

## Links (reader theorem → status)

Reader A
* `reading_threshold_maxima_exist` → (a) closed: `isGreatest_q`, `isGreatest_qf` (compactness, `0` feasible);
  needs no frozen theorem (standard axioms only).
* `reading_threshold_thm_main` (∃ maxima ∧ bound) → (a) closed: FT + attainment.
* `reading_threshold_thm_main_forall` → (a) closed: FT + `IsGreatest.unique`.
* `reading_threshold_budget` (sentence after thm:main) → (a) closed: FT, attainment of `q`, `small_mono`.
* `reading_threshold_cor_two_unions`, `..._small` → (c) open, proved modulo the named bridge
  `LiFractionalBridge` (Li's fractional theorem in Park's covering form, an outside input the paper cites);
  the rest of the paper's proof (empty case, increasing, proper, capping at one, FT in budget form) is done.
* `reading_convexity_thm_main` → (a) closed: FC.
* `reading_convexity_positive_selector` → (a) closed: FC + Markov + monotone/subadditive `φ` (`selector_core`).
* `reading_convexity_cor_two_union`, `..._explicit` (C = 50·512⁴) → (c) open modulo `LiFractionalBridge`
  (`E₂(D) = Bad₂(D)`, then the threshold corollary route; `cvx_two_union_core`).
* `reading_convexity_abstract` → (a) closed: FC with `k = 2^75`.

Reader B
* `readingThrWellDefined` → (a) closed (attainment; no frozen theorem needed). `readingThrQleQf` → (a) closed, no hypotheses needed
  (`integral_subset_fractional`). `readingThrMain`, `readingThrAbstract` → (a) closed: FT.
* `readingThrSentence` → (a) closed: FT + attainment + monotonicity.
* `readingThrTwoUnions`, `readingThrTwoUnionsSmall`, `readingCvxTwoUnion` → (c) open modulo `LiFractionalBridge`.
* `readingCvxMain`, `readingCvxAbstract` → (a) closed: FC (`Finset.sup` = `biUnion`).
* `readingCvxPositiveSelector` → (a) closed: FC + Markov (`selector_core`, product weights via `prod_ite_eq`).

Reader C
* `reading_thm_main`, `reading_abstract_thresholds` → (a) closed: FT + `IsGreatest.unique`.
* `reading_thm_main_budget` → (a) closed. (`fupcl` sums over `univ.filter (· ⊆ H)` = `H.powerset`.)
* `reading_cor_two_unions`, `reading_conv_cor_two_union` → (c) open modulo `LiFractionalBridge`.
* `reading_conv_main`, `reading_conv_abstract` → (a) closed: FC. `reading_conv_selectors` → (a) closed.

## Named missing bridge
`LiFractionalBridge`: for `0 < p < 1` and `μ_p(A) > 1/2` (frozen `familyMeasure`), `Bad₂(A)` has a
nonnegative fractional cover `g` (`∑_{S ⊆ H} g S ≥ 1` on `Bad₂(A)`) with `∑_S g S (p/2)^|S| ≤ 1/2`.
This is [Li26, Cor. 3.1] / [Park26, Thm. 3.4], cited, not proved, in both papers; it is not in Mathlib and
no frozen statement covers it. Neither frozen theorem implies it: FC needs `μ_p ≥ 1 - 2^-75`, far above `1/2`.
Classification against scope document 175: the two-union corollaries (cor:two-unions, cor:two-union) are not
mentioned there: undisclosed (no frozen statement, not disclosed as outside the formalization).

## Auditor findings on the frozen statements (all proved here)
* `q`, `qf` are `sSup` of sets that are nonempty when `∅ ∉ F` (`zero_mem_integral`, `zero_mem_fractional`),
  bounded above by `1` (`bddAbove_*`), and compact (`isCompact_integral`: finite union of closed sets;
  `isCompact_fractional`: projection of a compact set of pairs), so the suprema are attained maxima
  (`isGreatest_q`, `isGreatest_qf`): no junk value, the printed `max`.
* `F ≠ Finset.univ ↔ ∅ ∉ F` for every increasing `F` (`proper_iff_empty_not_mem`): the paper's "proper".
* `FractionalCover` is the printed `⟨g⟩` with `g : 2^X → [0,1]`, sum over `S ⊆ H` including `∅`
  (`frac_eq`); weight on `∅` is allowed, as scope 175 says, and is paid in full (`empty_weight_le_cost`).
* The hypotheses of FT are satisfiable (`threshold_hyps_satisfiable`, `F = {X}`).
* `familyMeasure` is the Bernoulli product measure: masses `p^|s|(1-p)^|univ \ s|` summing to one
  (`bm_sum_one`, `familyMeasure_univ`); FC's hypothesis is non-strict `≥ 1 - 1/k` as printed ("at least"),
  `k = 2^75`, tuples `Fin k → _` with repetition (`mem_exc`); FC's hypotheses are satisfiable
  (`convexity_hyps_satisfiable`).
* No frozen statement is weaker than the paper's claims as read: the budget sentence and the
  positive-selector consequence, which have no frozen statement of their own, follow from FT and FC.
-/

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace TalagrandClosure

open Finset

/-! ## Families given as sets, transported to the frozen `Finset` families -/

/-- A family `F : Set (Finset X)` as a frozen `Finset (Finset X)` (all subfamilies of `2^X` are finite). -/
noncomputable def toFam {X : Type*} [Fintype X] (F : Set (Finset X)) : Finset (Finset X) := by
  classical exact Finset.univ.filter (fun S => S ∈ F)

theorem mem_toFam {X : Type*} [Fintype X] {F : Set (Finset X)} {S : Finset X} :
    S ∈ toFam F ↔ S ∈ F := by
  classical
  unfold toFam
  simp

theorem toFam_nonempty {X : Type*} [Fintype X] {F : Set (Finset X)} (h : F.Nonempty) :
    (toFam F).Nonempty :=
  let ⟨S, hS⟩ := h; ⟨S, mem_toFam.2 hS⟩

theorem toFam_ne_univ {X : Type*} [Fintype X] {F : Set (Finset X)} (h : F ≠ Set.univ) :
    toFam F ≠ Finset.univ := by
  intro h'
  apply h
  refine Set.eq_univ_of_forall fun S => mem_toFam.1 ?_
  rw [h']
  exact Finset.mem_univ S

/-- A finite sum of a function supported on `A` is the sum over `toFam A`. -/
theorem sum_toFam {X : Type*} [Fintype X] (A : Set (Finset X)) (w v : Finset X → ℝ)
    (hv1 : ∀ S ∈ A, v S = w S) (hv0 : ∀ S, S ∉ A → v S = 0) :
    ∑ S, v S = ∑ S ∈ toFam A, w S := by
  rw [← Finset.sum_subset (Finset.subset_univ (toFam A))
    (fun S _ hS => hv0 S (fun h => hS (mem_toFam.2 h)))]
  exact Finset.sum_congr rfl fun S hS => hv1 S (mem_toFam.1 hS)

/-- The product form of the Bernoulli mass of a single set. -/
theorem prod_ite_eq {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (H : Finset X)
    {inst : ∀ x, Decidable (x ∈ H)} :
    ∏ x : X, (@ite _ (x ∈ H) (inst x) p (1 - p)) = p ^ H.card * (1 - p) ^ (Finset.univ \ H).card := by
  obtain rfl : inst = (fun x => Finset.decidableMem x H) := Subsingleton.elim _ _
  have hA : (Finset.univ.filter fun x => x ∈ H) = H := by ext; simp
  have hB : (Finset.univ.filter fun x => ¬ x ∈ H) = Finset.univ \ H := by ext; simp
  rw [Finset.prod_ite, hA, hB, Finset.prod_const, Finset.prod_const]

theorem filter_subset_eq_powerset {X : Type*} [Fintype X] [DecidableEq X] (H : Finset X) :
    Finset.univ.filter (fun S => S ⊆ H) = H.powerset := by
  ext S; simp

/-! ## Part 1: the frozen expectation-threshold statement -/

section Threshold

open OAI.TalagrandThreshold

variable {X : Type u} [Fintype X] [DecidableEq X]

/-- Smallness is monotone in `p` on `[0, ∞)` (the same cover works). -/
theorem small_mono {F : Family X} {p p' : ℝ} (h0 : 0 ≤ p') (hle : p' ≤ p) (h : Small p F) :
    Small p' F := by
  obtain ⟨G, hG, hc⟩ := h
  refine ⟨G, hG, le_trans ?_ hc⟩
  unfold cost
  refine Finset.sum_le_sum fun S _ => ?_
  first
    | exact pow_le_pow_left₀ h0 hle _
    | exact pow_le_pow_left h0 hle _

/-- `q ≤ q_f` at the level of feasible sets: the indicator of an integral cover is a fractional cover. -/
theorem integral_subset_fractional (F : Family X) : integralFeasible F ⊆ fractionalFeasible F := by
  rintro p ⟨h0, h1, G, hG, hc⟩
  refine ⟨h0, h1, fun S => if S ∈ G then 1 else 0, ⟨fun S => ?_, fun H hH => ?_⟩, ?_⟩
  · dsimp only
    split_ifs <;> norm_num
  · obtain ⟨S, hSG, hSH⟩ := hG H hH
    calc (1 : ℝ) = (fun T => if T ∈ G then (1 : ℝ) else 0) S := by simp [hSG]
      _ ≤ ∑ T ∈ H.powerset, (if T ∈ G then (1 : ℝ) else 0) :=
        Finset.single_le_sum (f := fun T => if T ∈ G then (1 : ℝ) else 0)
          (fun T _ => by split_ifs <;> norm_num) (Finset.mem_powerset.2 hSH)
  · unfold fracCost
    unfold cost at hc
    have : ∑ S : Finset X, (if S ∈ G then (1 : ℝ) else 0) * p ^ S.card = ∑ S ∈ G, p ^ S.card := by
      rw [← Finset.sum_subset (Finset.subset_univ G) (fun S _ hS => by simp [hS])]
      exact Finset.sum_congr rfl fun S hS => by simp [hS]
    rw [this]; exact hc

/-- Auditor: `0` is integrally feasible as soon as `∅ ∉ F` (take `G = F`). -/
theorem zero_mem_integral {F : Family X} (h : ∅ ∉ F) : (0 : ℝ) ∈ integralFeasible F := by
  refine ⟨le_rfl, zero_le_one, F, fun H hH => ⟨H, hH, Finset.Subset.refl H⟩, ?_⟩
  unfold cost
  rw [Finset.sum_eq_zero]
  · norm_num
  intro S hS
  have : S.card ≠ 0 := by
    intro h0
    rw [Finset.card_eq_zero] at h0
    exact h (h0 ▸ hS)
  exact zero_pow this

theorem zero_mem_fractional {F : Family X} (h : ∅ ∉ F) : (0 : ℝ) ∈ fractionalFeasible F :=
  integral_subset_fractional F (zero_mem_integral h)

/-- Auditor: both feasible sets are bounded above (by `1`). -/
theorem bddAbove_integral (F : Family X) : BddAbove (integralFeasible F) :=
  ⟨1, fun _ hp => hp.2.1⟩

theorem bddAbove_fractional (F : Family X) : BddAbove (fractionalFeasible F) :=
  ⟨1, fun _ hp => hp.2.1⟩

/-- Integral feasibility is a finite union of closed subsets of `[0,1]`. -/
theorem isCompact_integral (F : Family X) : IsCompact (integralFeasible F) := by
  have : integralFeasible F = ⋃ G : Family X,
      Set.Icc (0 : ℝ) 1 ∩ ({_p : ℝ | Covers G F} ∩ {p | cost p G ≤ 1 / 2}) := by
    ext p
    constructor
    · rintro ⟨h0, h1, G, hG, hc⟩
      exact Set.mem_iUnion.2 ⟨G, ⟨h0, h1⟩, hG, hc⟩
    · intro hp
      obtain ⟨G, ⟨h0, h1⟩, hG, hc⟩ := Set.mem_iUnion.1 hp
      exact ⟨h0, h1, G, hG, hc⟩
  rw [this]
  refine isCompact_iUnion fun G => isCompact_Icc.inter_right
    (isClosed_const.inter (isClosed_le ?_ continuous_const))
  unfold cost
  exact continuous_finset_sum _ fun S _ => continuous_pow _

/-- Fractional feasibility is the projection of a compact set of pairs `(p, g)`. -/
theorem isCompact_fractional (F : Family X) : IsCompact (fractionalFeasible F) := by
  let K : Set (ℝ × (Finset X → ℝ)) :=
    (Prod.fst ⁻¹' Set.Icc 0 1) ∩
      ((⋂ S : Finset X, (fun x : ℝ × (Finset X → ℝ) => x.2 S) ⁻¹' Set.Icc 0 1) ∩
        ((⋂ H : Finset X, ⋂ (_ : H ∈ F),
            {x : ℝ × (Finset X → ℝ) | 1 ≤ ∑ S ∈ H.powerset, x.2 S}) ∩
          {x | ∑ S : Finset X, x.2 S * x.1 ^ S.card ≤ 1 / 2}))
  have hKc : IsClosed K := by
    refine (isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_iInter fun S => isClosed_Icc.preimage ((continuous_apply S).comp continuous_snd)).inter
        ((isClosed_iInter fun H => isClosed_iInter fun _ => isClosed_le continuous_const
          (continuous_finset_sum _ fun S _ => (continuous_apply S).comp continuous_snd)).inter
        (isClosed_le (continuous_finset_sum _ fun S _ =>
          ((continuous_apply S).comp continuous_snd).mul (continuous_fst.pow _)) continuous_const)))
  have hKsub : K ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.univ.pi (fun _ : Finset X => Set.Icc (0 : ℝ) 1) := by
    rintro x ⟨h1, h2, -⟩
    exact ⟨h1, fun S _ => Set.mem_iInter.1 h2 S⟩
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)).of_isClosed_subset hKc hKsub
  have : fractionalFeasible F = Prod.fst '' K := by
    ext p
    constructor
    · rintro ⟨h0, h1, g, ⟨hg, hcov⟩, hc⟩
      exact ⟨(p, g), ⟨⟨h0, h1⟩, Set.mem_iInter.2 fun S => hg S,
        Set.mem_iInter₂.2 fun H hH => hcov H hH, hc⟩, rfl⟩
    · rintro ⟨⟨p', g⟩, ⟨⟨h0, h1⟩, h2, h3, h4⟩, rfl⟩
      exact ⟨h0, h1, g, ⟨fun S => Set.mem_iInter.1 h2 S, fun H hH => Set.mem_iInter₂.1 h3 H hH⟩, h4⟩
  rw [this]
  exact hK.image continuous_fst

/-- Auditor: `q F` is attained (no `sSup` junk) when `∅ ∉ F`. -/
theorem isGreatest_q {F : Family X} (h : ∅ ∉ F) : IsGreatest (integralFeasible F) (q F) :=
  ⟨(isCompact_integral F).sSup_mem ⟨0, zero_mem_integral h⟩,
    fun _ hx => le_csSup (bddAbove_integral F) hx⟩

/-- Auditor: `qf F` is attained (no `sSup` junk) when `∅ ∉ F`. -/
theorem isGreatest_qf {F : Family X} (h : ∅ ∉ F) : IsGreatest (fractionalFeasible F) (qf F) :=
  ⟨(isCompact_fractional F).sSup_mem ⟨0, zero_mem_fractional h⟩,
    fun _ hx => le_csSup (bddAbove_fractional F) hx⟩

/-- Auditor: for an increasing family, `F ≠ univ` (frozen "proper") is equivalent to `∅ ∉ F`
(the paper's use of "proper"); nonemptiness is not even needed. -/
theorem proper_iff_empty_not_mem {F : Family X} (hinc : Increasing F) :
    F ≠ Finset.univ ↔ ∅ ∉ F := by
  constructor
  · intro hne h0
    apply hne
    ext K
    simp only [Finset.mem_univ, iff_true]
    exact hinc ∅ h0 K (Finset.empty_subset K)
  · intro h0 hu
    apply h0
    rw [hu]
    exact Finset.mem_univ _

/-- Auditor: the frozen threshold hypotheses are satisfiable (`F = {X}`). -/
theorem threshold_hyps_satisfiable [Nonempty X] :
    ∃ F : Family X, F.Nonempty ∧ F ≠ Finset.univ ∧ Increasing F := by
  refine ⟨{Finset.univ}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro h
    have : (∅ : Finset X) ∈ ({Finset.univ} : Finset (Finset X)) := h ▸ Finset.mem_univ _
    rw [Finset.mem_singleton] at this
    exact Finset.univ_nonempty.ne_empty this.symm
  · intro H hH K hK
    rw [Finset.mem_singleton] at hH ⊢
    subst hH
    exact Finset.univ_subset_iff.1 hK

/-- Auditor: weight on `∅` is allowed in `FractionalCover`, but it is paid in full: `g ∅ ≤ fracCost`. -/
theorem empty_weight_le_cost {F : Family X} {g : Finset X → ℝ} (hg : FractionalCover F g)
    {p : ℝ} (hp : 0 ≤ p) : g ∅ ≤ fracCost p g := by
  unfold fracCost
  have := Finset.single_le_sum (f := fun S => g S * p ^ S.card)
    (fun S _ => mul_nonneg (hg.1 S).1 (pow_nonneg hp _)) (Finset.mem_univ (∅ : Finset X))
  simpa using this

/-- The frozen theorem together with attainment of both thresholds. -/
theorem core_main [Nonempty X] (F : Family X) (hne : F.Nonempty) (hpr : F ≠ Finset.univ)
    (hinc : Increasing F) :
    IsGreatest (integralFeasible F) (q F) ∧ IsGreatest (fractionalFeasible F) (qf F) ∧
      qf F ≤ 25 * 512 ^ 4 * q F := by
  have h0 := (proper_iff_empty_not_mem hinc).1 hpr
  exact ⟨isGreatest_q h0, isGreatest_qf h0,
    talagrand_expectation_threshold_equivalence F hne hpr hinc⟩

/-- The budget sentence after thm:main, from the frozen theorem, attainment of `q` and monotonicity. -/
theorem core_budget [Nonempty X] (F : Family X) (hne : F.Nonempty) (hpr : F ≠ Finset.univ)
    (hinc : Increasing F) {r : ℝ} (hr : r ∈ fractionalFeasible F) :
    Small (r / (25 * 512 ^ 4)) F := by
  obtain ⟨hq, hqf, hle⟩ := core_main F hne hpr hinc
  have hrq : r ≤ qf F := hqf.2 hr
  have h0 : 0 ≤ r := hr.1
  obtain ⟨-, -, hsmall⟩ := hq.1
  refine small_mono (div_nonneg h0 (by norm_num)) ?_ hsmall
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-! ### Bridges from set-valued families to the frozen ones -/

theorem toFam_inc {F : Set (Finset X)} (h : ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F) :
    Increasing (toFam F) :=
  fun H hH K hK => mem_toFam.2 (h H (mem_toFam.1 hH) K hK)

theorem int_eq (F : Set (Finset X)) :
    integralFeasible (toFam F) = {p | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ G : Finset (Finset X), F ⊆ {H | ∃ S ∈ G, S ⊆ H} ∧ ∑ S ∈ G, p ^ S.card ≤ 1 / 2} := by
  ext p
  constructor
  · rintro ⟨h0, h1, G, hG, hc⟩
    exact ⟨⟨h0, h1⟩, G, fun H hH => hG H (mem_toFam.2 hH), hc⟩
  · rintro ⟨⟨h0, h1⟩, G, hG, hc⟩
    exact ⟨h0, h1, G, fun H hH => hG (mem_toFam.1 hH), hc⟩

theorem frac_eq (F : Set (Finset X)) :
    fractionalFeasible (toFam F) = {p | p ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ g : Finset X → ℝ, (∀ S, g S ∈ Set.Icc (0 : ℝ) 1) ∧
        F ⊆ {H | 1 ≤ ∑ S ∈ H.powerset, g S} ∧ ∑ S : Finset X, g S * p ^ S.card ≤ 1 / 2} := by
  ext p
  constructor
  · rintro ⟨h0, h1, g, ⟨hg, hcov⟩, hc⟩
    exact ⟨⟨h0, h1⟩, g, hg, fun H hH => hcov H (mem_toFam.2 hH), hc⟩
  · rintro ⟨⟨h0, h1⟩, g, hg, hcov, hc⟩
    exact ⟨h0, h1, g, ⟨hg, fun H hH => hcov (mem_toFam.1 hH)⟩, hc⟩

theorem thr_sets [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty) (hpr : F ≠ Set.univ)
    (hinc : ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F) :
    IsGreatest (integralFeasible (toFam F)) (q (toFam F)) ∧
      IsGreatest (fractionalFeasible (toFam F)) (qf (toFam F)) ∧
      qf (toFam F) ≤ 25 * 512 ^ 4 * q (toFam F) :=
  core_main _ (toFam_nonempty hne) (toFam_ne_univ hpr) (toFam_inc hinc)

theorem thr_forall [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty) (hpr : F ≠ Set.univ)
    (hinc : ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F) (a b : ℝ)
    (ha : IsGreatest (integralFeasible (toFam F)) a)
    (hb : IsGreatest (fractionalFeasible (toFam F)) b) : b ≤ 25 * 512 ^ 4 * a := by
  obtain ⟨h1, h2, h3⟩ := thr_sets F hne hpr hinc
  rw [ha.unique h1, hb.unique h2]
  exact h3

theorem thr_budget [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty) (hpr : F ≠ Set.univ)
    (hinc : ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F) {r : ℝ}
    (hr : r ∈ fractionalFeasible (toFam F)) :
    ∃ G : Finset (Finset X), F ⊆ {H | ∃ S ∈ G, S ⊆ H} ∧
      ∑ S ∈ G, (r / (25 * 512 ^ 4)) ^ S.card ≤ 1 / 2 := by
  obtain ⟨G, hG, hc⟩ := core_budget (toFam F) (toFam_nonempty hne) (toFam_ne_univ hpr)
    (toFam_inc hinc) hr
  exact ⟨G, fun H hH => hG H (mem_toFam.2 hH), hc⟩

end Threshold

/-! ## Part 2: the frozen discrete-convexity statement -/

section Convexity

open OAI.TalagrandDiscreteConvexity

/-- Auditor: `familyMeasure` is a probability: the Bernoulli masses sum to one (binomial theorem). -/
theorem bm_sum_one {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    ∑ S : Finset α, bernoulliMass p S = 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow p (1 - p) (Finset.univ : Finset α)
  have h1 : p + (1 - p) = 1 := by ring
  rw [h1, one_pow, Finset.powerset_univ] at h
  rw [← h]
  refine Finset.sum_congr rfl fun S _ => ?_
  unfold bernoulliMass
  rw [← Finset.compl_eq_univ_sdiff, Finset.card_compl, Finset.card_univ]

theorem familyMeasure_univ {α : Type*} [Fintype α] [DecidableEq α] (p : ℝ) :
    familyMeasure p (Finset.univ : Family α) = 1 := bm_sum_one p

/-- Auditor: the frozen convexity hypotheses are satisfiable (`D = 2^[N]`, measure one). -/
theorem convexity_hyps_satisfiable (N : ℕ) (p : ℝ) :
    1 - 1 / (2 : ℝ) ^ 75 ≤ familyMeasure p (Finset.univ : Family (Fin N)) := by
  rw [familyMeasure_univ]
  have : (0 : ℝ) ≤ 1 / 2 ^ 75 := by positivity
  linarith

/-- Membership in the frozen `exceptional`: `k`-tuples (repetitions allowed) of members of `D`. -/
theorem mem_exc {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} {D : Family α} {S : Finset α} :
    S ∈ exceptional k D ↔
      ∀ f : Fin k → Finset α, (∀ j, f j ∈ D) → ¬ S ⊆ Finset.univ.biUnion f := by
  unfold exceptional unionTuple
  simp

theorem cvx_core (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : Set (Finset (Fin N)))
    (hD : 1 - 1 / ((2 ^ 75 : ℕ) : ℝ) ≤ ∑ S ∈ toFam D, bernoulliMass p S) :
    ∃ G : Finset (Finset (Fin N)),
      (∀ S, (∀ f : Fin (2 ^ 75) → Finset (Fin N), (∀ j, f j ∈ D) → ¬ S ⊆ Finset.univ.biUnion f) →
        ∃ I ∈ G, I ⊆ S) ∧ ∑ I ∈ G, p ^ I.card ≤ 1 / 2 := by
  have e : ((2 ^ 75 : ℕ) : ℝ) = (2 : ℝ) ^ 75 := by push_cast; ring
  rw [e] at hD
  obtain ⟨G, hG, hc⟩ := talagrand_discrete_convexity N hN p hp0 hp1 (toFam D) hD
  exact ⟨G, fun S hS => hG S (mem_exc.2 fun f hf => hS f fun j => mem_toFam.1 (hf j)), hc⟩

/-! ### Positive selectors: Markov + monotonicity/subadditivity of `φ` + the frozen theorem -/

/-- `φ(S) = sup_{t ∈ T} ∑_{i ∈ S} t_i` in `[0, ∞]` (the three readers' common definition). -/
noncomputable def phi {N : ℕ} (T : Set (Fin N → ℝ)) (S : Finset (Fin N)) : ENNReal :=
  ⨆ t ∈ T, ENNReal.ofReal (∑ i ∈ S, t i)

theorem phi_mono {N : ℕ} {T : Set (Fin N → ℝ)} (hT : ∀ t ∈ T, ∀ i, 0 ≤ t i)
    {S U : Finset (Fin N)} (h : S ⊆ U) : phi T S ≤ phi T U :=
  iSup₂_mono fun t ht => ENNReal.ofReal_le_ofReal
    (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => hT t ht i)

theorem ennsum_biUnion_le {ι β : Type*} [DecidableEq β] (s : Finset ι) (f : ι → Finset β)
    (g : β → ENNReal) : ∑ i ∈ s.biUnion f, g i ≤ ∑ j ∈ s, ∑ i ∈ f j, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    calc ∑ i ∈ f a ∪ s.biUnion f, g i
        ≤ ∑ i ∈ f a ∪ s.biUnion f, g i + ∑ i ∈ f a ∩ s.biUnion f, g i := le_self_add
      _ = ∑ i ∈ f a, g i + ∑ i ∈ s.biUnion f, g i := Finset.sum_union_inter
      _ ≤ ∑ i ∈ f a, g i + ∑ j ∈ s, ∑ i ∈ f j, g i := by gcongr

theorem phi_biUnion_le {N k : ℕ} {T : Set (Fin N → ℝ)} (hT : ∀ t ∈ T, ∀ i, 0 ≤ t i)
    (f : Fin k → Finset (Fin N)) : phi T (Finset.univ.biUnion f) ≤ ∑ j, phi T (f j) := by
  refine iSup₂_le fun t ht => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hT t ht i)]
  calc ∑ i ∈ Finset.univ.biUnion f, ENNReal.ofReal (t i)
      ≤ ∑ j, ∑ i ∈ f j, ENNReal.ofReal (t i) := ennsum_biUnion_le _ _ _
    _ = ∑ j, ENNReal.ofReal (∑ i ∈ f j, t i) :=
        Finset.sum_congr rfl fun j _ => (ENNReal.ofReal_sum_of_nonneg (fun i _ => hT t ht i)).symm
    _ ≤ ∑ j, phi T (f j) := Finset.sum_le_sum fun j _ =>
        le_iSup₂ (f := fun t (_ : t ∈ T) => ENNReal.ofReal (∑ i ∈ f j, t i)) t ht

theorem selector_core (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (T : Set (Fin N → ℝ)) (hT : ∀ t ∈ T, ∀ i, 0 ≤ t i) (M : ENNReal)
    (hM : M = ∑ S : Finset (Fin N), ENNReal.ofReal (bernoulliMass p S) * phi T S)
    (hM0 : 0 < M) (hMtop : M < ⊤) :
    ∃ G : Finset (Finset (Fin N)),
      (∀ S, ((2 ^ 75 : ℕ) : ENNReal) ^ 2 * M ≤ phi T S → ∃ I ∈ G, I ⊆ S) ∧
        ∑ I ∈ G, p ^ I.card ≤ 1 / 2 := by
  classical
  have hbm : ∀ S : Finset (Fin N), 0 ≤ bernoulliMass p S := fun S =>
    mul_nonneg (pow_nonneg hp0.le _) (pow_nonneg (by linarith) _)
  let D : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun S => phi T S < ((2 ^ 75 : ℕ) : ENNReal) * M)
  let B : Finset (Finset (Fin N)) :=
    Finset.univ.filter (fun S => ¬ phi T S < ((2 ^ 75 : ℕ) : ENNReal) * M)
  have hMne0 : M ≠ 0 := hM0.ne'
  have hMnetop : M ≠ ⊤ := hMtop.ne
  -- Markov's inequality on the finite space
  have hmarkov : ENNReal.ofReal (∑ S ∈ B, bernoulliMass p S) * (((2 ^ 75 : ℕ) : ENNReal) * M) ≤ M := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun S _ => hbm S), Finset.sum_mul]
    calc ∑ S ∈ B, ENNReal.ofReal (bernoulliMass p S) * (((2 ^ 75 : ℕ) : ENNReal) * M)
        ≤ ∑ S ∈ B, ENNReal.ofReal (bernoulliMass p S) * phi T S := by
          refine Finset.sum_le_sum fun S hS => ?_
          have : ((2 ^ 75 : ℕ) : ENNReal) * M ≤ phi T S := not_lt.1 (Finset.mem_filter.1 hS).2
          gcongr
      _ ≤ ∑ S, ENNReal.ofReal (bernoulliMass p S) * phi T S :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = M := hM.symm
  have hBle : (∑ S ∈ B, bernoulliMass p S) * (2 : ℝ) ^ 75 ≤ 1 := by
    have h1 : ENNReal.ofReal (∑ S ∈ B, bernoulliMass p S) * ((2 ^ 75 : ℕ) : ENNReal) * M ≤ 1 * M := by
      rw [one_mul, mul_assoc]; exact hmarkov
    have h2 : ENNReal.ofReal (∑ S ∈ B, bernoulliMass p S) * ((2 ^ 75 : ℕ) : ENNReal) ≤ 1 := by
      first
        | exact (ENNReal.mul_le_mul_right hMne0 hMnetop).1 h1
        | exact (ENNReal.mul_le_mul_iff_left hMne0 hMnetop).1 h1
    have h3 : ENNReal.ofReal ((∑ S ∈ B, bernoulliMass p S) * (2 : ℝ) ^ 75) ≤ 1 := by
      rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun S _ => hbm S),
        show ((2 : ℝ) ^ 75) = ((2 ^ 75 : ℕ) : ℝ) by push_cast; ring, ENNReal.ofReal_natCast]
      exact h2
    exact ENNReal.ofReal_le_one.1 h3
  have hsplit : familyMeasure p D + ∑ S ∈ B, bernoulliMass p S = 1 := by
    rw [← bm_sum_one (α := Fin N) p]
    exact Finset.sum_filter_add_sum_filter_not _ _ _
  have hD : 1 - 1 / (2 : ℝ) ^ 75 ≤ familyMeasure p D := by
    have : ∑ S ∈ B, bernoulliMass p S ≤ 1 / (2 : ℝ) ^ 75 := by
      rw [le_div_iff₀ (by positivity)]; exact hBle
    linarith
  obtain ⟨G, hG, hc⟩ := talagrand_discrete_convexity N hN p hp0 hp1 D hD
  refine ⟨G, fun S hS => hG S (mem_exc.2 fun f hf hsub => ?_), hc⟩
  have hf' : ∀ j, phi T (f j) < ((2 ^ 75 : ℕ) : ENNReal) * M := fun j => (Finset.mem_filter.1 (hf j)).2
  have h1 : phi T S ≤ phi T (Finset.univ.biUnion f) := phi_mono hT hsub
  have h2 : phi T (Finset.univ.biUnion f) ≤ ∑ j, phi T (f j) := phi_biUnion_le hT f
  have hne : (Finset.univ : Finset (Fin (2 ^ 75))).Nonempty := ⟨⟨0, by norm_num⟩, Finset.mem_univ _⟩
  have h3 : ∑ j, phi T (f j) < ∑ _j : Fin (2 ^ 75), ((2 ^ 75 : ℕ) : ENNReal) * M :=
    ENNReal.sum_lt_sum_of_nonempty hne fun j _ => hf' j
  have h4 : ∑ _j : Fin (2 ^ 75), ((2 ^ 75 : ℕ) : ENNReal) * M = ((2 ^ 75 : ℕ) : ENNReal) ^ 2 * M := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  exact absurd (lt_of_le_of_lt (h1.trans h2) (h3.trans_eq h4)) (not_lt.2 hS)

end Convexity

/-! ## Part 3: the corollaries on two unions, modulo Li's fractional theorem (named bridge) -/

/-- **Named missing bridge** (outside input, not a frozen statement): Li's fractional discrete-convexity
theorem [Li26, Cor. 3.1] in Park's covering formulation [Park26, Thm. 3.4], as the two papers use it:
if `μ_p(A) > 1/2` then `Bad₂(A)` has a nonnegative fractional cover of cost at most `1/2` at `p/2`. -/
def LiFractionalBridge : Prop :=
  ∀ (X : Type u) [Fintype X] [DecidableEq X] [Nonempty X] (p : ℝ), 0 < p → p < 1 →
    ∀ A : Finset (Finset X), 1 / 2 < OAI.TalagrandDiscreteConvexity.familyMeasure p A →
      ∃ g : Finset X → ℝ, (∀ S, 0 ≤ g S) ∧
        (∀ H : Finset X, (∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ H ⊆ A₁ ∪ A₂) → 1 ≤ ∑ S ∈ H.powerset, g S) ∧
        ∑ S : Finset X, g S * (p / 2) ^ S.card ≤ 1 / 2

/-- Capping coefficients at one keeps coverage. -/
theorem cap_cover {ι : Type*} {s : Finset ι} {g : ι → ℝ} (hg : ∀ i, 0 ≤ g i)
    (h : 1 ≤ ∑ i ∈ s, g i) : 1 ≤ ∑ i ∈ s, min (g i) 1 := by
  by_cases hex : ∃ i ∈ s, 1 ≤ g i
  · obtain ⟨i, hi, h1⟩ := hex
    calc (1 : ℝ) = min (g i) 1 := (min_eq_right h1).symm
      _ ≤ ∑ j ∈ s, min (g j) 1 := Finset.single_le_sum (f := fun j => min (g j) 1)
          (fun j _ => le_min (hg j) zero_le_one) hi
  · push_neg at hex
    calc (1 : ℝ) ≤ ∑ i ∈ s, g i := h
      _ = ∑ i ∈ s, min (g i) 1 := Finset.sum_congr rfl fun i hi => (min_eq_left (hex i hi).le).symm

section TwoUnions

open OAI.TalagrandThreshold

/-- The paper's proof of cor:two-unions: empty case, else nonempty proper increasing, Li's input
capped at one, then the budget form of the frozen threshold theorem. -/
theorem core_two_unions (hLi : LiFractionalBridge.{u}) {X : Type u} [Fintype X] [DecidableEq X]
    [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (A : Finset (Finset X))
    (hA : 1 / 2 < OAI.TalagrandDiscreteConvexity.familyMeasure p A) :
    ∃ G : Finset (Finset X), (∀ H : Finset X, (∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ H ⊆ A₁ ∪ A₂) → ∃ S ∈ G, S ⊆ H) ∧
      ∑ S ∈ G, (p / (2 * (25 * 512 ^ 4))) ^ S.card ≤ 1 / 2 := by
  classical
  let B : Family X := Finset.univ.filter (fun H => ∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ H ⊆ A₁ ∪ A₂)
  have hmemB : ∀ H, H ∈ B ↔ ∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ H ⊆ A₁ ∪ A₂ := fun H => by simp [B]
  by_cases hB : B = ∅
  · refine ⟨∅, fun H hH => ?_, by simp⟩
    have : H ∈ B := (hmemB H).2 hH
    rw [hB] at this
    exact absurd this (Finset.notMem_empty H)
  have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.2 hB
  have hAne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    simp [OAI.TalagrandDiscreteConvexity.familyMeasure] at hA
    linarith
  obtain ⟨A₀, hA₀⟩ := hAne
  have hinc : Increasing B := fun H hH K hK => (hmemB K).2 fun A₁ h1 A₂ h2 hsub =>
    (hmemB H).1 hH A₁ h1 A₂ h2 (hK.trans hsub)
  have hpr : B ≠ Finset.univ := (proper_iff_empty_not_mem hinc).2 fun h0 =>
    (hmemB ∅).1 h0 A₀ hA₀ A₀ hA₀ (Finset.empty_subset _)
  obtain ⟨g, hg0, hgcov, hgc⟩ := hLi X p hp0 hp1 A hA
  have hfeas : p / 2 ∈ fractionalFeasible B := by
    refine ⟨by positivity, by linarith, fun S => min (g S) 1,
      ⟨fun S => ⟨le_min (hg0 S) zero_le_one, min_le_right _ _⟩,
        fun H hH => cap_cover hg0 (hgcov H ((hmemB H).1 hH))⟩, ?_⟩
    refine le_trans (Finset.sum_le_sum fun S _ => ?_) hgc
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_nonneg (by positivity) _)
  obtain ⟨G, hG, hc⟩ := core_budget B hBne hpr hinc hfeas
  rw [div_div] at hc
  exact ⟨G, fun H hH => hG H ((hmemB H).2 hH), hc⟩

theorem ek2_pair {N : ℕ} {D : Set (Finset (Fin N))} {S : Finset (Fin N)}
    (h : ∀ f : Fin 2 → Finset (Fin N), (∀ i, f i ∈ D) → ¬ S ⊆ Finset.univ.biUnion f) :
    ∀ A₁ ∈ toFam D, ∀ A₂ ∈ toFam D, ¬ S ⊆ A₁ ∪ A₂ := by
  intro A₁ h1 A₂ h2 hsub
  refine h ![A₁, A₂] (fun i => ?_) ?_
  · fin_cases i
    · simpa using mem_toFam.1 h1
    · simpa using mem_toFam.1 h2
  · intro x hx
    rcases Finset.mem_union.1 (hsub hx) with hx | hx
    · exact Finset.mem_biUnion.2 ⟨0, Finset.mem_univ _, by simpa using hx⟩
    · exact Finset.mem_biUnion.2 ⟨1, Finset.mem_univ _, by simpa using hx⟩

theorem cvx_two_union_core (hLi : LiFractionalBridge.{0}) (N : ℕ) (hN : 1 ≤ N) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) (D : Set (Finset (Fin N)))
    (hD : 1 / 2 < ∑ S ∈ toFam D, OAI.TalagrandDiscreteConvexity.bernoulliMass p S) :
    ∃ G : Finset (Finset (Fin N)),
      (∀ S, (∀ f : Fin 2 → Finset (Fin N), (∀ i, f i ∈ D) → ¬ S ⊆ Finset.univ.biUnion f) →
        ∃ I ∈ G, I ⊆ S) ∧ ∑ I ∈ G, (p / (50 * 512 ^ 4)) ^ I.card ≤ 1 / 2 := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨G, hG, hc⟩ := core_two_unions hLi p hp0 hp1 (toFam D) hD
  have e : (2 : ℝ) * (25 * 512 ^ 4) = 50 * 512 ^ 4 := by norm_num
  rw [e] at hc
  exact ⟨G, fun S hS => hG S (ek2_pair hS), hc⟩

end TwoUnions

/-! ## Part 4: closures of the readings -/

/-! ### Reader A -/

section ReaderAClosure

theorem A_int {X : Type*} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    ReaderA.intFeasible F = OAI.TalagrandThreshold.integralFeasible (toFam F) := (int_eq F).symm

theorem A_frac {X : Type*} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    ReaderA.fracFeasible F = OAI.TalagrandThreshold.fractionalFeasible (toFam F) := (frac_eq F).symm

theorem closure_A_maxima_exist : type_of% @ReaderA.reading_threshold_maxima_exist := by
  intro X _ _ _ F _ hprop hinc
  have h0 := (proper_iff_empty_not_mem (toFam_inc (fun A hA B hAB => hinc A B hA hAB))).1
    (toFam_ne_univ hprop)
  have h1 := isGreatest_q h0
  have h2 := isGreatest_qf h0
  refine ⟨⟨OAI.TalagrandThreshold.q (toFam F), ?_⟩, ⟨OAI.TalagrandThreshold.qf (toFam F), ?_⟩⟩
  · rw [ReaderA.IsIntThreshold, A_int]; exact h1
  · rw [ReaderA.IsFracThreshold, A_frac]; exact h2

theorem closure_A_thm_main : type_of% @ReaderA.reading_threshold_thm_main := by
  intro X _ _ _ F hne hprop hinc
  obtain ⟨h1, h2, h3⟩ := thr_sets F hne hprop (fun A hA B hAB => hinc A B hA hAB)
  refine ⟨OAI.TalagrandThreshold.q (toFam F), OAI.TalagrandThreshold.qf (toFam F), ?_, ?_, h3⟩
  · rw [ReaderA.IsIntThreshold, A_int]; exact h1
  · rw [ReaderA.IsFracThreshold, A_frac]; exact h2

theorem closure_A_thm_main_forall : type_of% @ReaderA.reading_threshold_thm_main_forall := by
  intro X _ _ _ F hne hprop hinc a b ha hb
  rw [ReaderA.IsIntThreshold, A_int] at ha
  rw [ReaderA.IsFracThreshold, A_frac] at hb
  exact thr_forall F hne hprop (fun A hA B hAB => hinc A B hA hAB) a b ha hb

theorem closure_A_budget : type_of% @ReaderA.reading_threshold_budget := by
  intro X _ _ _ F hne hprop hinc r hr g hg hcov hcost
  have hfeas : r ∈ OAI.TalagrandThreshold.fractionalFeasible (toFam F) := by
    rw [frac_eq]; exact ⟨hr, g, hg, hcov, hcost⟩
  exact thr_budget F hne hprop (fun A hA B hAB => hinc A B hA hAB) hfeas

theorem A_mu {X : Type*} [Fintype X] [DecidableEq X] (p : ℝ) (A : Set (Finset X)) :
    ReaderA.muP p A = OAI.TalagrandDiscreteConvexity.familyMeasure p (toFam A) := by
  unfold ReaderA.muP
  exact sum_toFam A _ _ (fun S h => by classical rw [Set.indicator_apply, if_pos h]; rfl)
    (fun S h => by classical rw [Set.indicator_apply, if_neg h])

theorem closure_A_cor_two_unions (hLi : LiFractionalBridge.{u}) :
    type_of% @ReaderA.reading_threshold_cor_two_unions.{u} := by
  intro X _ _ _ p hp0 hp1 A hA
  rw [A_mu] at hA
  obtain ⟨G, hG, hc⟩ := core_two_unions hLi p hp0 hp1 (toFam A) hA
  exact ⟨G, fun H hH => hG H fun A₁ h1 A₂ h2 => hH A₁ (mem_toFam.1 h1) A₂ (mem_toFam.1 h2), hc⟩

theorem closure_A_cor_two_unions_small (hLi : LiFractionalBridge.{u}) :
    type_of% @ReaderA.reading_threshold_cor_two_unions_small.{u} := by
  intro X _ _ _ p hp0 hp1 A hA
  exact closure_A_cor_two_unions hLi p hp0 hp1 A hA

theorem A_muC (N : ℕ) (p : ℝ) (D : Set (Finset (Fin N))) :
    ReaderA.muPC N p D = ∑ S ∈ toFam D, OAI.TalagrandDiscreteConvexity.bernoulliMass p S := by
  unfold ReaderA.muPC
  exact sum_toFam D _ _ (fun S h => by classical rw [Set.indicator_apply, if_pos h]; rfl)
    (fun S h => by classical rw [Set.indicator_apply, if_neg h])

theorem closure_A_cvx_main : type_of% @ReaderA.reading_convexity_thm_main := by
  intro N hN p hp D hD
  rw [A_muC] at hD
  obtain ⟨G, hG, hc⟩ := cvx_core N hN p hp.1 hp.2 D hD
  exact ⟨G, fun S hS => hG S hS, hc⟩

theorem closure_A_selector : type_of% @ReaderA.reading_convexity_positive_selector := by
  intro N hN p hp T _ hTnn hM0 hMtop
  obtain ⟨G, hG, hc⟩ := selector_core N hN p hp.1 hp.2 T hTnn _ rfl hM0 hMtop
  exact ⟨G, fun S hS => hG S hS, hc⟩

theorem closure_A_cor_two_union (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderA.reading_convexity_cor_two_union := by
  refine ⟨50 * 512 ^ 4, by norm_num, fun N hN p hp D hD => ?_⟩
  rw [A_muC] at hD
  exact cvx_two_union_core hLi N hN p hp.1 hp.2 D hD

theorem closure_A_cor_two_union_explicit (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderA.reading_convexity_cor_two_union_explicit := by
  intro N hN p hp D hD
  rw [A_muC] at hD
  exact cvx_two_union_core hLi N hN p hp.1 hp.2 D hD

theorem closure_A_cvx_abstract : type_of% @ReaderA.reading_convexity_abstract :=
  ⟨2 ^ 75, Nat.one_le_two_pow, fun N hN p hp D hD => closure_A_cvx_main N hN p hp D hD⟩

end ReaderAClosure

/-! ### Reader B -/

section ReaderBClosure

theorem B_int {X : Type} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    ReaderB.intFeas F = OAI.TalagrandThreshold.integralFeasible (toFam F) := (int_eq F).symm

theorem B_frac {X : Type} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    ReaderB.fracFeas F = OAI.TalagrandThreshold.fractionalFeasible (toFam F) := (frac_eq F).symm

theorem closure_B_well_defined : type_of% @ReaderB.readingThrWellDefined := by
  intro X _ _ F _ hpr hinc
  classical
  have h0 := (proper_iff_empty_not_mem (toFam_inc hinc)).1 (toFam_ne_univ hpr)
  have h1 := isGreatest_q h0
  have h2 := isGreatest_qf h0
  refine ⟨⟨OAI.TalagrandThreshold.q (toFam F), ?_⟩, ⟨OAI.TalagrandThreshold.qf (toFam F), ?_⟩⟩
  · rw [ReaderB.IsQ, B_int]; exact h1
  · rw [ReaderB.IsQf, B_frac]; exact h2

theorem closure_B_q_le_qf : type_of% @ReaderB.readingThrQleQf := by
  intro X _ F a b ha hb
  classical
  rw [ReaderB.IsQ, B_int] at ha
  rw [ReaderB.IsQf, B_frac] at hb
  exact hb.2 (integral_subset_fractional _ ha.1)

theorem closure_B_main : type_of% @ReaderB.readingThrMain := by
  intro X _ _ F hne hpr hinc a b ha hb
  classical
  rw [ReaderB.IsQ, B_int] at ha
  rw [ReaderB.IsQf, B_frac] at hb
  exact thr_forall F hne hpr hinc a b ha hb

theorem closure_B_sentence : type_of% @ReaderB.readingThrSentence := by
  intro X _ _ F hne hpr hinc r hr g hg hcov hcost
  classical
  have hfeas : r ∈ OAI.TalagrandThreshold.fractionalFeasible (toFam F) := by
    rw [frac_eq]; exact ⟨hr, g, hg, hcov, hcost⟩
  exact thr_budget F hne hpr hinc hfeas

theorem closure_B_abstract : type_of% @ReaderB.readingThrAbstract :=
  ⟨ReaderB.Cthr, by norm_num [ReaderB.Cthr], fun X _ _ F hne hpr hinc a b ha hb =>
    closure_B_main F hne hpr hinc a b ha hb⟩

theorem B_mu {X : Type} [Fintype X] [DecidableEq X] (p : ℝ) (A : Set (Finset X)) :
    ReaderB.muP p A = OAI.TalagrandDiscreteConvexity.familyMeasure p (toFam A) := by
  unfold ReaderB.muP
  exact sum_toFam A _ _ (fun S h => by rw [if_pos h]; exact prod_ite_eq p S) (fun S h => by rw [if_neg h])

theorem closure_B_two_unions (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderB.readingThrTwoUnions := by
  intro X _ _ p hp0 hp1 A hA
  classical
  rw [B_mu] at hA
  obtain ⟨G, hG, hc⟩ := core_two_unions hLi p hp0 hp1 (toFam A) hA
  exact ⟨G, fun H hH => hG H fun A₁ h1 A₂ h2 => hH A₁ (mem_toFam.1 h1) A₂ (mem_toFam.1 h2), hc⟩

theorem closure_B_two_unions_small (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderB.readingThrTwoUnionsSmall := by
  intro X _ _ p hp0 hp1 A hA
  exact closure_B_two_unions hLi p hp0 hp1 A hA

theorem closure_B_cvx_main : type_of% @ReaderB.readingCvxMain := by
  intro N hN p hp0 hp1 D hD
  rw [B_mu] at hD
  obtain ⟨G, hG, hc⟩ := cvx_core N hN p hp0 hp1 D hD
  refine ⟨G, fun S hS => hG S fun f hf hsub => ?_, hc⟩
  unfold ReaderB.kcvx ReaderB.Ek at hS
  refine hS f hf ?_
  rw [Finset.sup_eq_biUnion]
  exact hsub

theorem closure_B_cvx_abstract : type_of% @ReaderB.readingCvxAbstract :=
  ⟨ReaderB.kcvx, by norm_num [ReaderB.kcvx], fun N hN p hp0 hp1 D hD =>
    closure_B_cvx_main N hN p hp0 hp1 D hD⟩

theorem closure_B_selector : type_of% @ReaderB.readingCvxPositiveSelector := by
  intro N hN p hp0 hp1 T _ hpos hM0 hM1
  have hM : ReaderB.meanSel p T = ∑ S : Finset (Fin N),
      ENNReal.ofReal (OAI.TalagrandDiscreteConvexity.bernoulliMass p S) * phi T S := by
    unfold ReaderB.meanSel
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [prod_ite_eq]; rfl
  obtain ⟨G, hG, hc⟩ := selector_core N hN p hp0 hp1 T hpos _ hM hM0 hM1
  exact ⟨G, fun S hS => hG S hS, hc⟩

theorem closure_B_two_union (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderB.readingCvxTwoUnion := by
  refine ⟨50 * 512 ^ 4, by norm_num, fun N hN p hp0 hp1 D hD => ?_⟩
  rw [B_mu] at hD
  obtain ⟨G, hG, hc⟩ := cvx_two_union_core hLi N hN p hp0 hp1 D hD
  refine ⟨G, fun S hS => hG S fun f hf hsub => hS f hf ?_, hc⟩
  rw [Finset.sup_eq_biUnion]; exact hsub

end ReaderBClosure

/-! ### Reader C -/

section ReaderCClosure

theorem C_int {X : Type} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ReaderC.PSmall p F} =
      OAI.TalagrandThreshold.integralFeasible (toFam F) := (int_eq F).symm

theorem C_frac {X : Type} [Fintype X] [DecidableEq X] (F : Set (Finset X)) :
    {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ ReaderC.FracFeas p F} =
      OAI.TalagrandThreshold.fractionalFeasible (toFam F) := by
  rw [frac_eq]
  ext p
  simp only [Set.mem_setOf_eq, ReaderC.FracFeas, ReaderC.fupcl, ReaderC.IsFracFn, ReaderC.wcost,
    filter_subset_eq_powerset, Set.mem_Icc]

theorem closure_C_main : type_of% @ReaderC.reading_thm_main := by
  intro X _ _ _ F hF a b ha hb
  rw [ReaderC.IsIntMax, C_int] at ha
  rw [ReaderC.IsFracMax, C_frac] at hb
  exact thr_forall F hF.1 hF.2.1 (fun A hA B hAB => hF.2.2 A B hA hAB) a b ha hb

theorem closure_C_budget : type_of% @ReaderC.reading_thm_main_budget := by
  intro X _ _ _ F hF r hr g hg hcov hcost
  have hfeas : r ∈ OAI.TalagrandThreshold.fractionalFeasible (toFam F) := by
    rw [← C_frac]
    exact ⟨hr, g, hg, hcov, hcost⟩
  exact thr_budget F hF.1 hF.2.1 (fun A hA B hAB => hF.2.2 A B hA hAB) hfeas

theorem closure_C_abstract : type_of% @ReaderC.reading_abstract_thresholds :=
  ⟨25 * 512 ^ 4, fun _ _ _ _ F hF a b ha hb => closure_C_main F hF a b ha hb⟩

theorem C_mu {X : Type} [Fintype X] [DecidableEq X] (p : ℝ) (A : Set (Finset X)) :
    ReaderC.muP p A = OAI.TalagrandDiscreteConvexity.familyMeasure p (toFam A) := by
  unfold ReaderC.muP
  rw [Finset.sum_filter]
  exact sum_toFam A _ _ (fun S h => by rw [if_pos h]; rfl) (fun S h => by rw [if_neg h])

theorem closure_C_two_unions (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderC.reading_cor_two_unions := by
  intro X _ _ _ p hp0 hp1 A hA
  rw [C_mu] at hA
  obtain ⟨G, hG, hc⟩ := core_two_unions hLi p hp0 hp1 (toFam A) hA
  exact ⟨G, fun H hH => hG H fun A₁ h1 A₂ h2 => hH A₁ (mem_toFam.1 h1) A₂ (mem_toFam.1 h2), hc⟩

theorem closure_C_conv_main : type_of% @ReaderC.reading_conv_main := by
  intro N hN p hp0 hp1 D hD
  rw [C_mu] at hD
  obtain ⟨G, hG, hc⟩ := cvx_core N hN p hp0 hp1 D hD
  exact ⟨G, fun S hS => hG S hS, hc⟩

theorem closure_C_selectors : type_of% @ReaderC.reading_conv_selectors := by
  intro N hN p hp0 hp1 T _ hT φ M hM0 hMtop
  obtain ⟨G, hG, hc⟩ := selector_core N hN p hp0 hp1 T hT M rfl hM0 hMtop
  exact ⟨G, fun S hS => hG S hS, hc⟩

theorem closure_C_conv_abstract : type_of% @ReaderC.reading_conv_abstract :=
  ⟨2 ^ 75, Nat.one_le_two_pow, fun N hN p hp0 hp1 D hD => closure_C_conv_main N hN p hp0 hp1 D hD⟩

theorem closure_C_cor_two_union (hLi : LiFractionalBridge.{0}) :
    type_of% @ReaderC.reading_conv_cor_two_union := by
  refine ⟨50 * 512 ^ 4, by norm_num, fun N hN p hp0 hp1 D hD => ?_⟩
  rw [C_mu] at hD
  exact cvx_two_union_core hLi N hN p hp0 hp1 D hD

end ReaderCClosure

end TalagrandClosure

#print axioms TalagrandClosure.small_mono
#print axioms TalagrandClosure.integral_subset_fractional
#print axioms TalagrandClosure.zero_mem_integral
#print axioms TalagrandClosure.zero_mem_fractional
#print axioms TalagrandClosure.isCompact_integral
#print axioms TalagrandClosure.isCompact_fractional
#print axioms TalagrandClosure.isGreatest_q
#print axioms TalagrandClosure.isGreatest_qf
#print axioms TalagrandClosure.proper_iff_empty_not_mem
#print axioms TalagrandClosure.threshold_hyps_satisfiable
#print axioms TalagrandClosure.empty_weight_le_cost
#print axioms TalagrandClosure.core_main
#print axioms TalagrandClosure.core_budget
#print axioms TalagrandClosure.bm_sum_one
#print axioms TalagrandClosure.familyMeasure_univ
#print axioms TalagrandClosure.convexity_hyps_satisfiable
#print axioms TalagrandClosure.mem_exc
#print axioms TalagrandClosure.cvx_core
#print axioms TalagrandClosure.selector_core
#print axioms TalagrandClosure.core_two_unions
#print axioms TalagrandClosure.cvx_two_union_core
#print axioms TalagrandClosure.closure_A_maxima_exist
#print axioms TalagrandClosure.closure_A_thm_main
#print axioms TalagrandClosure.closure_A_thm_main_forall
#print axioms TalagrandClosure.closure_A_budget
#print axioms TalagrandClosure.closure_A_cor_two_unions
#print axioms TalagrandClosure.closure_A_cor_two_unions_small
#print axioms TalagrandClosure.closure_A_cvx_main
#print axioms TalagrandClosure.closure_A_selector
#print axioms TalagrandClosure.closure_A_cor_two_union
#print axioms TalagrandClosure.closure_A_cor_two_union_explicit
#print axioms TalagrandClosure.closure_A_cvx_abstract
#print axioms TalagrandClosure.closure_B_well_defined
#print axioms TalagrandClosure.closure_B_q_le_qf
#print axioms TalagrandClosure.closure_B_main
#print axioms TalagrandClosure.closure_B_sentence
#print axioms TalagrandClosure.closure_B_abstract
#print axioms TalagrandClosure.closure_B_two_unions
#print axioms TalagrandClosure.closure_B_two_unions_small
#print axioms TalagrandClosure.closure_B_cvx_main
#print axioms TalagrandClosure.closure_B_cvx_abstract
#print axioms TalagrandClosure.closure_B_selector
#print axioms TalagrandClosure.closure_B_two_union
#print axioms TalagrandClosure.closure_C_main
#print axioms TalagrandClosure.closure_C_budget
#print axioms TalagrandClosure.closure_C_abstract
#print axioms TalagrandClosure.closure_C_two_unions
#print axioms TalagrandClosure.closure_C_conv_main
#print axioms TalagrandClosure.closure_C_selectors
#print axioms TalagrandClosure.closure_C_conv_abstract
#print axioms TalagrandClosure.closure_C_cor_two_union
