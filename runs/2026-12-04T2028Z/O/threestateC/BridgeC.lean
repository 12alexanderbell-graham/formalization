import Closure.ThreeStateAssemble
import Closure.ThreeStateOrderedPoiTC

/-!
# Reader C's bridges proved (O152 `threestate`, run 2026-12-04T2028Z)

`bridgeC_reg : ThreeStateClosure.BridgeC_reg` and `bridgeC_poi : ThreeStateClosure.BridgeC_poi`, the two open
named Props of reader C (`runs/2026-12-03T2228Z/O/threestate/closure/ClosureTC.lean`): reader C's advantage
(labelled finite sets of words) equals the frozen `ThreeStateTreeClauses` advantage.

Chain: reader C = reader B for every nonnegative offspring weight (`ThreeStateC.advC_eq_advB`, files
`LTDefs.lean`, `Enc.lean`, `Lift.lean`, `Assemble.lean`); reader B = the frozen `ThreeStateSupercritical`
model (`bridgeB_reg`, `bridgeB_poi`, run 2026-12-03T2228Z, Lemma fnd:ordered); the two frozen models agree
(`tc_advantage_eq`, this file: the two challenges declare the same recursion twice, under different names,
so their observation types are related by an explicit equivalence `eObs`, the laws by `tc_law_eq`, and the
advantages term by term, the posteriors differing only on null atoms, which carry weight zero in both).
Only definitions of the challenges are used, no frozen theorem.
-/

open scoped ENNReal NNReal
open Finset

namespace ThreeStateFrozen

theorem ms_inv {α β : Type} (e : α ≃ β) (m : Multiset α) : Multiset.map e.symm (Multiset.map e m) = m := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id m]
  exact Multiset.map_congr rfl fun x _ => e.symm_apply_apply x

/-- The two challenges' observation types, level by level. -/
def eObs : (n : ℕ) → OAI.ThreeState.Observation n ≃ OAI.ThreeState.TreeClauses.Observation n
  | 0 => (Equiv.refl (Fin 3) : _)
  | n + 1 =>
    { toFun := fun m => (Multiset.map (eObs n) (m : Multiset (OAI.ThreeState.Observation n)) :
          Multiset (OAI.ThreeState.TreeClauses.Observation n))
      invFun := fun m => (Multiset.map (eObs n).symm (m : Multiset (OAI.ThreeState.TreeClauses.Observation n)) :
          Multiset (OAI.ThreeState.Observation n))
      left_inv := fun m => ms_inv (eObs n) m
      right_inv := fun m => ms_inv (eObs n).symm m }

theorem eObs_succ (n : ℕ) (m : Multiset (OAI.ThreeState.Observation n)) :
    eObs (n + 1) m = Multiset.map (eObs n) m := rfl

theorem map_equiv_apply {α β : Type} (μ : PMF α) (e : α ≃ β) (y : α) : μ.map e (e y) = μ y := by
  rw [PMF.map_apply, tsum_eq_single y]
  · rw [if_pos rfl]
  · intro a ha
    rw [if_neg fun h => ha (e.injective h).symm]

theorem iid_map {α β : Type} (f : α → β) (p : PMF α) : ∀ k : ℕ,
    (OAI.ThreeState.iidList p k).map (List.map f) = OAI.ThreeState.TreeClauses.iidList (p.map f) k
  | 0 => by
    simp only [OAI.ThreeState.iidList, OAI.ThreeState.TreeClauses.iidList, PMF.pure_map, List.map_nil]
  | k + 1 => by
    simp only [OAI.ThreeState.iidList, OAI.ThreeState.TreeClauses.iidList, PMF.map_bind, PMF.bind_map,
      PMF.map_comp]
    refine congrArg _ (funext fun a => ?_)
    rw [Function.comp_apply, ← iid_map f p k, PMF.map_comp]
    rfl

theorem channel_eq (lam : ℝ) (h : OAI.ThreeState.Admissible lam)
    (h' : OAI.ThreeState.TreeClauses.Admissible lam) (i : Fin 3) :
    OAI.ThreeState.channelPMF lam h i = OAI.ThreeState.TreeClauses.channel lam h' i := by
  ext j
  simp only [OAI.ThreeState.channelPMF, OAI.ThreeState.TreeClauses.channel, PMF.ofFintype_apply,
    OAI.ThreeState.channel, OAI.ThreeState.TreeClauses.channelWeight]

/-- The challenge's `.map (fun xs ↦ (xs : Multiset _))` elaborates as a monadic coercion followed by an
identity map; it is the plain pushforward by `Multiset.ofList`. -/
theorem tc_shape {X : Type} (q : PMF (List X)) :
    (PMF.map (fun xs : Multiset X => xs) (q >>= fun a => pure (Multiset.ofList a)) : PMF (Multiset X)) =
      q.map Multiset.ofList := by
  rw [show (fun xs : Multiset X => xs) = id from rfl, PMF.map_id]
  rfl

theorem tc_law_eq (off : PMF ℕ) (lam : ℝ) (h : OAI.ThreeState.Admissible lam)
    (h' : OAI.ThreeState.TreeClauses.Admissible lam) : ∀ (n : ℕ) (i : Fin 3),
    OAI.ThreeState.TreeClauses.observationLaw lam h' off n i =
      (OAI.ThreeState.observedLaw off lam h n i).map (eObs n)
  | 0, i => by
    change PMF.pure i = (PMF.pure i).map (Equiv.refl (Fin 3))
    rw [PMF.pure_map]; rfl
  | n + 1, i => by
    rw [OAI.ThreeState.TreeClauses.observationLaw, OAI.ThreeState.observedLaw]
    rw [PMF.map_bind]
    refine congrArg _ (funext fun k => ?_)
    have hQ : (OAI.ThreeState.TreeClauses.channel lam h' i).bind
        (OAI.ThreeState.TreeClauses.observationLaw lam h' off n) =
        ((OAI.ThreeState.channelPMF lam h i).bind (OAI.ThreeState.observedLaw off lam h n)).map
          (eObs n) := by
      rw [PMF.map_bind, channel_eq lam h h' i]
      exact congrArg _ (funext fun j => tc_law_eq off lam h h' n j)
    rw [hQ, ← iid_map]
    refine Eq.trans (tc_shape (PMF.map (List.map (eObs n)) _)) ?_
    exact Eq.trans (PMF.map_comp _ _ _) (Eq.trans (by congr 1) (PMF.map_comp _ _ _).symm)

theorem pmf_fin3_sum_le {α : Type} (law : Fin 3 → PMF α) (y : α) :
    ∑ i, (1 / 3 : ℝ≥0∞) * law i y ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∑ _i : Fin 3, (1 / 3 : ℝ≥0∞) * 1) (by simp) ?_
  exact sum_le_sum fun i _ => by gcongr; exact PMF.coe_le_one _ _

theorem marginal_eq {α : Type} (law : Fin 3 → PMF α) (y : α) :
    OAI.ThreeState.marginal law y = ∑ i, (1 / 3 : ℝ≥0∞) * law i y := by
  rw [OAI.ThreeState.marginal, PMF.bind_apply, tsum_fintype]
  rfl

/-- The two frozen advantages agree, for every offspring law. -/
theorem tc_advantage_eq (off : PMF ℕ) (lam : ℝ) (h : OAI.ThreeState.Admissible lam)
    (h' : OAI.ThreeState.TreeClauses.Admissible lam) (n : ℕ) :
    OAI.ThreeState.TreeClauses.advantage lam h' off n =
      OAI.ThreeState.advantage (OAI.ThreeState.observedLaw off lam h n) := by
  unfold OAI.ThreeState.TreeClauses.advantage OAI.ThreeState.advantage
  rw [← (eObs n).tsum_eq]
  refine tsum_congr fun y => ?_
  set law := OAI.ThreeState.observedLaw off lam h n
  have hl : ∀ i, OAI.ThreeState.TreeClauses.observationLaw lam h' off n i (eObs n y) = law i y :=
    fun i => by rw [tc_law_eq off lam h h' n i, map_equiv_apply]
  have hM : OAI.ThreeState.TreeClauses.marginalWeight lam h' off n (eObs n y) =
      OAI.ThreeState.marginal law y := by
    rw [marginal_eq]
    unfold OAI.ThreeState.TreeClauses.marginalWeight OAI.ThreeState.TreeClauses.jointWeight
    simp_rw [hl]
  rw [hM]
  by_cases h0 : OAI.ThreeState.marginal law y = 0
  · rw [h0, ENNReal.toReal_zero, zero_mul, zero_mul]
  · have hT : OAI.ThreeState.marginal law y ≠ ⊤ := by rw [marginal_eq]; exact pmf_fin3_sum_le law y
    have hpos : 0 < (OAI.ThreeState.marginal law y).toReal := ENNReal.toReal_pos h0 hT
    congr 1
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1
    unfold OAI.ThreeState.TreeClauses.posterior OAI.ThreeState.posterior
    rw [if_neg h0, ← hM]
    unfold OAI.ThreeState.TreeClauses.jointWeight
    rw [hl, hM, ENNReal.toReal_div, ENNReal.toReal_mul]
    have : (1 / 3 : ℝ≥0∞).toReal = 1 / 3 := by norm_num
    rw [this]
    field_simp

/-- The Poisson offspring laws of the two challenges agree. -/
theorem poisson_eq (d : ℝ) (hd : 0 ≤ d) :
    OAI.ThreeState.poissonOffspring d hd = OAI.ThreeState.TreeClauses.poissonPMF d.toNNReal := by
  ext k
  change ENNReal.ofReal (Real.exp (-d) * d ^ k / (k.factorial : ℝ)) =
    ENNReal.ofReal (OAI.ThreeState.TreeClauses.Probability.poissonWeight (d.toNNReal : ℝ) k)
  rw [Real.coe_toNNReal d hd]
  rfl

end ThreeStateFrozen

namespace ThreeStateC

theorem adm_TC_Sup {lam : ℝ} (h : OAI.ThreeState.TreeClauses.Admissible lam) :
    OAI.ThreeState.Admissible lam := ⟨h.1, h.2⟩

theorem adm_TC_B {lam : ℝ} (h : OAI.ThreeState.TreeClauses.Admissible lam) :
    ReaderB.Admissible lam := ⟨by linarith [h.1], h.2⟩

/-- Reader C's regular bridge (named Prop of the closure), proved. -/
theorem bridgeC_reg : ThreeStateClosure.BridgeC_reg := by
  intro b hb lam h
  funext n
  have hB := adm_TC_B h
  change ReaderC.advantage n (ReaderB.regPMF b) lam = _
  rw [advC_eq_advB _ (ThreeStateClosure.regPMF_nonneg b) lam hB.1 hB.2 n,
    ← ENNReal.ofReal_toReal (ThreeStateClosure.finiteB_reg b hb lam hB n)]
  congr 1
  change ReaderB.adv (ReaderB.regPMF b) lam n = _
  rw [ThreeStateOrdered.bridgeB_reg b hb lam (adm_TC_Sup h), ThreeStateFrozen.tc_advantage_eq _ lam
    (adm_TC_Sup h) h n]
  rfl

theorem poiC_eq (d : ℝ) (hd : 0 ≤ d) :
    (fun k : ℕ => Real.exp (-d) * d ^ k / (k.factorial : ℝ)) = ReaderB.poiPMF d := by
  funext k
  rw [ReaderB.poiPMF, ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal d hd]

/-- Reader C's Poisson bridge (named Prop of the closure), proved. -/
theorem bridgeC_poi : ThreeStateClosure.BridgeC_poi := by
  intro d hd lam h
  funext n
  have hB := adm_TC_B h
  have hd0 : 0 ≤ d := by linarith
  rw [ReaderC.advPoisson, poiC_eq d hd0,
    advC_eq_advB _ (ThreeStateClosure.poiPMF_nonneg d) lam hB.1 hB.2 n,
    ← ENNReal.ofReal_toReal (ThreeStateClosure.finiteB_poi d hd lam hB n)]
  congr 1
  change ReaderB.adv (ReaderB.poiPMF d) lam n = _
  rw [ThreeStateOrderedPoi.bridgeB_poi d hd lam (adm_TC_Sup h), ← ThreeStateFrozen.poisson_eq d hd0,
    ThreeStateFrozen.tc_advantage_eq _ lam (adm_TC_Sup h) h n]
  rfl

/-! ## Reader C's closures with the bridges discharged

The supercritical direction (reconstruction when `dλ² > 1`, regular and Poisson trees) now rests on the frozen
`TreeClauses` theorems alone. The remaining reader-C readings keep only the named Props that have no frozen
statement (scope document 229: non-reconstruction at or below the threshold, `SubcritTC*`; monotonicity,
`AntitoneTC*`). -/

theorem closure_C_sup_regular_uncond (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) (hc : 1 < (b : ℝ) * lam ^ 2) :
    ReaderC.Recon (ReaderC.advRegular b lam) :=
  ThreeStateClosure.closure_C_sup_regular bridgeC_reg b hb lam hlam hc

theorem closure_C_sup_poisson_uncond (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) (hc : 1 < d * lam ^ 2) :
    ReaderC.Recon (ReaderC.advPoisson d lam) :=
  ThreeStateClosure.closure_C_sup_poisson bridgeC_poi d hd lam hlam hc

theorem closure_C_regular_threshold_of (hS : ThreeStateClosure.SubcritTCReg) :
    type_of% @ReaderC.regular_threshold :=
  ThreeStateClosure.closure_C_regular_threshold bridgeC_reg hS

theorem closure_C_poisson_threshold_of (hS : ThreeStateClosure.SubcritTCPoi) :
    type_of% @ReaderC.poisson_threshold :=
  ThreeStateClosure.closure_C_poisson_threshold bridgeC_poi hS

theorem closure_C_regular_limit_exists_of (hA : ThreeStateClosure.AntitoneTCReg) :
    type_of% @ReaderC.regular_limit_exists :=
  ThreeStateClosure.closure_C_regular_limit_exists bridgeC_reg hA

theorem closure_C_poisson_limit_exists_of (hA : ThreeStateClosure.AntitoneTCPoi) :
    type_of% @ReaderC.poisson_limit_exists :=
  ThreeStateClosure.closure_C_poisson_limit_exists bridgeC_poi hA

theorem closure_C_regular_negative_side_of (hS : ThreeStateClosure.SubcritTCReg) :
    type_of% @ReaderC.regular_negative_side :=
  ThreeStateClosure.closure_C_regular_negative_side bridgeC_reg hS

theorem closure_C_poisson_negative_side_of (hS : ThreeStateClosure.SubcritTCPoi) :
    type_of% @ReaderC.poisson_negative_side :=
  ThreeStateClosure.closure_C_poisson_negative_side bridgeC_poi hS

theorem closure_C_regular_four_nonrecon_of (hS : ThreeStateClosure.SubcritTCReg) :
    type_of% @ReaderC.regular_four_nonrecon :=
  ThreeStateClosure.closure_C_regular_four_nonrecon bridgeC_reg hS

theorem closure_C_poisson_four_nonrecon_of (hS : ThreeStateClosure.SubcritTCPoi) :
    type_of% @ReaderC.poisson_four_nonrecon :=
  ThreeStateClosure.closure_C_poisson_four_nonrecon bridgeC_poi hS

end ThreeStateC

#print axioms ThreeStateC.closure_C_sup_regular_uncond
#print axioms ThreeStateC.closure_C_sup_poisson_uncond
#print axioms ThreeStateC.closure_C_regular_threshold_of
#print axioms ThreeStateFrozen.tc_advantage_eq
#print axioms ThreeStateC.bridgeC_reg
#print axioms ThreeStateC.bridgeC_poi
