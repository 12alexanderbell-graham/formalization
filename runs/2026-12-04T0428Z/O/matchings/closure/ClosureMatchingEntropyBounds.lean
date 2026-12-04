import Readings.matchings
import ComparatorChallenges.MatchingEntropyBounds

/-!
# Closure (family matchings): entropy readings against `MatchingEntropyBounds.Refined.pointwise_entropy`

Links (reader theorem, status, frozen theorem used):
* `ReaderA.reading_ent_main`, `ReaderB.reading_ent_main`, `ReaderC.reading_entropy_main`: closed from
  `OAI.MatchingEntropyBounds.Refined.pointwise_entropy`, through the bridge below (a reader multigraph
  `ends : E → Sym2 V` gives the frozen `LooplessGraph` with `left`, `right` the two components of
  `Quot.out (ends e)`; same perfect matchings, same polytope, same entropy set, so the same `H`).
* `ReaderA.reading_cons_nonlinear`, `ReaderB.reading_legacy_nonlinear`, `ReaderC.reading_entropy_nonlinear`:
  closed from the same frozen theorem plus proved elementary facts (`frozen_chain`): every point of the frozen
  polytope lies in the unit box and has coordinate sum `m` (`polytope_box_sum`, from `matching_card_two`:
  a perfect matching of a loopless graph on `2m` vertices has `m` edges), `B(x) ≤ Σ x = m`
  (`negMulLog_one_sub_le`), `H ≥ 0`, and the real inequality `min F (3m) ≤ 8m(1 - e^(-F/m))` for `F ≥ 0`
  (`min_le_eight`). The first inequality of the chain is in fact `F - H ≤ 2m`.
* Finding: `frozen_chain` derives, in the frozen `MatchingEntropyBounds` vocabulary, the coefficient-eight
  bound of the separate frozen statement `OAI.MatchingEntropy.entropy_main` (same definitions in another
  namespace) from the refined frozen statement: the coefficient-eight challenge is a consequence of the refined
  one.
* `ReaderA.reading_H_attained`, `ReaderB.reading_H_attained` (the maximum defining `H` is attained): no frozen
  statement (the frozen `maxMatchingEntropy` is an `sSup`, like the readers' `H`); not proved here. The fact
  needed is compactness of the law set and continuity of the entropy (`IsCompact.sSup_mem`).
-/

namespace ClosureMatchingsMEB

open OAI.MatchingEntropyBounds OAI.MatchingEntropyBounds.LooplessGraph

noncomputable section

section Bridge

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- The frozen loopless graph of a reader multigraph. -/
def toG (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) : LooplessGraph V E where
  left e := (Quot.out (ends e)).1
  right e := (Quot.out (ends e)).2
  loopless e h := hl e (by
    have h' : (ends e) = s((Quot.out (ends e)).1, (Quot.out (ends e)).2) := (Quot.out_eq (ends e)).symm
    rw [h', Sym2.mk_isDiag_iff]; exact h)

theorem toG_ends (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (e : E) :
    ends e = s((toG ends hl).left e, (toG ends hl).right e) := (Quot.out_eq (ends e)).symm

theorem mem_iff_incident (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (v : V) (e : E) :
    v ∈ ends e ↔ (toG ends hl).Incident v e := by
  rw [toG_ends ends hl e, Sym2.mem_iff]
  unfold LooplessGraph.Incident
  constructor <;> rintro (h | h) <;> simp [h]

theorem card_filter_eq_one_iff {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = 1 ↔ ∃! a, a ∈ s ∧ P a := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have hmem : a ∈ s.filter P := by rw [ha]; exact Finset.mem_singleton_self a
    refine ⟨a, Finset.mem_filter.1 hmem, fun b hb => ?_⟩
    have : b ∈ s.filter P := Finset.mem_filter.2 hb
    rw [ha] at this
    exact Finset.mem_singleton.1 this
  · rintro ⟨a, ha, hu⟩
    exact ⟨a, Finset.eq_singleton_iff_unique_mem.2
      ⟨Finset.mem_filter.2 ha, fun b hb => hu b (Finset.mem_filter.1 hb)⟩⟩

variable (G : LooplessGraph V E)

theorem sum_over {β : Type} [AddCommMonoid β] (S : Finset (Finset E))
    (hS : ∀ M, M ∈ S ↔ G.IsPerfectMatching M) (f : Finset E → β) :
    ∑ M ∈ S, f M = ∑ M : G.Matching, f M.val :=
  Finset.sum_subtype S hS f

theorem polytope_eq (T : Set (E → ℝ))
    (hT : ∀ y, y ∈ T ↔ ∃ M, G.IsPerfectMatching M ∧ ∀ e, y e = if e ∈ M then 1 else 0) :
    convexHull ℝ T = G.polytope := by
  unfold LooplessGraph.polytope
  congr 1
  ext y
  rw [hT]
  constructor
  · rintro ⟨M, hM, hy⟩
    exact ⟨⟨M, hM⟩, funext fun e => by rw [hy e]; rfl⟩
  · rintro ⟨M, rfl⟩
    exact ⟨M.val, M.2, fun e => rfl⟩

theorem entset_eq (S : Finset (Finset E)) (hS : ∀ M, M ∈ S ↔ G.IsPerfectMatching M) (x : E → ℝ) :
    {h | ∃ p : Finset E → ℝ, (∀ M, 0 ≤ p M) ∧ (∀ M, M ∉ S → p M = 0) ∧ ∑ M ∈ S, p M = 1 ∧
        (∀ e, ∑ M ∈ S, p M * (if e ∈ M then 1 else 0) = x e) ∧
        ∑ M ∈ S, Real.negMulLog (p M) = h} = entropy '' G.feasibleLaws x := by
  classical
  ext h
  constructor
  · rintro ⟨p, h0, -, h1, hmean, rfl⟩
    refine ⟨fun M => p M.val, ⟨⟨fun M => h0 _, ?_⟩, ?_⟩, ?_⟩
    · rw [← h1, sum_over G S hS]
    · funext e
      rw [← hmean e, sum_over G S hS (fun M => p M * if e ∈ M then 1 else 0)]
      rfl
    · unfold entropy
      rw [sum_over G S hS (fun M => Real.negMulLog (p M))]
  · rintro ⟨q, ⟨⟨hq0, hq1⟩, hqm⟩, rfl⟩
    let p : Finset E → ℝ := fun M => if hM : G.IsPerfectMatching M then q ⟨M, hM⟩ else 0
    have hp : ∀ M : G.Matching, p M.val = q M := fun M => by simp [p, M.2]
    refine ⟨p, fun M => ?_, fun M hM => ?_, ?_, fun e => ?_, ?_⟩
    · by_cases hM : G.IsPerfectMatching M
      · simp only [p, hM, dite_true]; exact hq0 _
      · simp [p, hM]
    · have : ¬ G.IsPerfectMatching M := fun h' => hM ((hS M).2 h')
      simp [p, this]
    · rw [sum_over G S hS]; simp_rw [hp]; exact hq1
    · rw [sum_over G S hS (fun M => p M * if e ∈ M then 1 else 0)]
      simp_rw [hp]
      rw [← hqm]; rfl
    · rw [sum_over G S hS (fun M => Real.negMulLog (p M))]
      simp_rw [hp]; rfl

/-! ### Elementary facts about the frozen polytope -/

theorem matching_card_two (M : Finset E) (hM : G.IsPerfectMatching M) :
    M.card * 2 = Fintype.card V := by
  classical
  have h1 : ∀ v, (M.filter (fun e => G.left e = v ∨ G.right e = v)).card = 1 :=
    fun v => (card_filter_eq_one_iff M _).2 (hM v)
  have h2 : ∀ v, (M.filter (fun e => G.left e = v ∨ G.right e = v)).card =
      (M.filter (fun e => G.left e = v)).card + (M.filter (fun e => G.right e = v)).card := by
    intro v
    rw [Finset.filter_or]
    have hd : (M.filter (fun e => G.left e = v)) ∩ (M.filter (fun e => G.right e = v)) = ∅ := by
      ext e
      simp only [Finset.mem_inter, Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨⟨_, hl⟩, ⟨_, hr⟩⟩
      exact G.loopless e (hl.trans hr.symm)
    have := Finset.card_union_add_card_inter (M.filter (fun e => G.left e = v))
      (M.filter (fun e => G.right e = v))
    rw [hd, Finset.card_empty, add_zero] at this
    exact this
  have hl := Finset.card_eq_sum_card_fiberwise (f := G.left) (s := M) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hr := Finset.card_eq_sum_card_fiberwise (f := G.right) (s := M) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  have hV : Fintype.card V = ∑ v : V, (M.filter (fun e => G.left e = v ∨ G.right e = v)).card := by
    simp [h1]
  rw [hV]
  simp_rw [h2]
  rw [Finset.sum_add_distrib, ← hl, ← hr]
  ring

theorem polytope_box_sum (m : ℕ) (hV : Fintype.card V = 2 * m) (x : E → ℝ) (hx : x ∈ G.polytope) :
    (∀ e, 0 ≤ x e ∧ x e ≤ 1) ∧ ∑ e, x e = m := by
  classical
  let S : Set (E → ℝ) := {y | (∀ e, 0 ≤ y e ∧ y e ≤ 1) ∧ ∑ e, y e = m}
  have hconv : Convex ℝ S := by
    intro y hy z hz a b ha hb hab
    refine ⟨fun e => ⟨?_, ?_⟩, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hy.1 e).1, (hz.1 e).1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      nlinarith [(hy.1 e).2, (hz.1 e).2]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hy.2, hz.2]
      rw [← add_mul, hab, one_mul]
  have hsub : Set.range G.indicator ⊆ S := by
    rintro _ ⟨M, rfl⟩
    refine ⟨fun e => ?_, ?_⟩
    · unfold LooplessGraph.indicator; split_ifs <;> norm_num
    · have hc := matching_card_two G M.val M.2
      unfold LooplessGraph.indicator
      rw [Finset.sum_boole]
      have : (Finset.univ.filter (fun e => e ∈ M.val)) = M.val := by ext; simp
      rw [this]
      have : (M.val.card : ℝ) * 2 = 2 * m := by exact_mod_cast hc.trans hV
      push_cast
      linarith
  exact convexHull_min hsub hconv hx

theorem negMulLog_one_sub_le (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : Real.negMulLog (1 - t) ≤ t := by
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; simp
  · have hy : 0 < 1 - t := by linarith
    have hl := Real.one_sub_inv_le_log_of_pos hy
    unfold Real.negMulLog
    have : -(1 - t) * Real.log (1 - t) ≤ -(1 - t) * (1 - (1 - t)⁻¹) :=
      mul_le_mul_of_nonpos_left hl (by linarith)
    have e : -(1 - t) * (1 - (1 - t)⁻¹) = t := by field_simp; ring
    linarith

theorem min_le_eight (F m : ℝ) (hF : 0 ≤ F) (hm : 0 < m) :
    min F (3 * m) ≤ 8 * m * (1 - Real.exp (-F / m)) := by
  set w := F / m with hw
  have hFw : F = m * w := by rw [hw]; field_simp
  have hw0 : 0 ≤ w := div_nonneg hF hm.le
  have hexp : Real.exp (-F / m) = Real.exp (-w) := by rw [hw, neg_div]
  rw [hexp]
  have hu0 : 0 < Real.exp (-w) := Real.exp_pos _
  have hu : Real.exp (-w) * (1 + w) ≤ 1 := by
    have h1 : w + 1 ≤ Real.exp w := Real.add_one_le_exp w
    have h2 : Real.exp (-w) * Real.exp w = 1 := by rw [← Real.exp_add]; simp
    nlinarith
  rcases le_total w 3 with h | h
  · have hmin : min F (3 * m) = F := min_eq_left (by rw [hFw]; nlinarith)
    rw [hmin, hFw]
    have h8 : (8 - w) * (Real.exp (-w) * (1 + w)) ≤ (8 - w) * 1 :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have key : w ≤ 8 * (1 - Real.exp (-w)) := by
      nlinarith [mul_nonneg (mul_nonneg hu0.le hw0) (by linarith : (0:ℝ) ≤ 7 - w)]
    nlinarith [mul_le_mul_of_nonneg_left key hm.le]
  · have hmin : min F (3 * m) = 3 * m := min_eq_right (by rw [hFw]; nlinarith)
    rw [hmin]
    have key : 3 ≤ 8 * (1 - Real.exp (-w)) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left key hm.le]

theorem maxEnt_nonneg (x : E → ℝ) : 0 ≤ maxMatchingEntropy G x := by
  unfold maxMatchingEntropy
  apply Real.sSup_nonneg
  rintro _ ⟨q, ⟨⟨hq0, hq1⟩, -⟩, rfl⟩
  unfold entropy
  refine Finset.sum_nonneg fun M _ => Real.negMulLog_nonneg (hq0 M) ?_
  rw [← hq1]
  exact Finset.single_le_sum (fun i _ => hq0 i) (Finset.mem_univ M)

/-- The chain of the nonlinear corollary, in the frozen vocabulary, from the frozen refined bound. -/
theorem frozen_chain (m : ℕ) (hm : 0 < m) (hV : Fintype.card V = 2 * m) (x : E → ℝ)
    (hx : x ∈ G.polytope) :
    entropy x - maxMatchingEntropy G x ≤ min (entropy x) (3 * (m : ℝ)) ∧
      min (entropy x) (3 * (m : ℝ)) ≤ 8 * (m : ℝ) * (1 - Real.exp (-(entropy x) / (m : ℝ))) := by
  obtain ⟨hbox, hsum⟩ := polytope_box_sum G m hV x hx
  have hPM : Nonempty G.Matching := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : Set.range G.indicator = ∅ := Set.range_eq_empty _
    unfold LooplessGraph.polytope at hx
    rw [this, convexHull_empty] at hx
    exact hx
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hF : 0 ≤ entropy x :=
    Finset.sum_nonneg fun e _ => Real.negMulLog_nonneg (hbox e).1 (hbox e).2
  have hB0 : 0 ≤ Refined.complementEntropy x :=
    Finset.sum_nonneg fun e _ => Real.negMulLog_nonneg (by linarith [(hbox e).2])
      (by linarith [(hbox e).1])
  have hB : Refined.complementEntropy x ≤ m := by
    rw [← hsum]
    exact Finset.sum_le_sum fun e _ => negMulLog_one_sub_le (x e) (hbox e).1 (hbox e).2
  have hcoef0 : 0 ≤ 2 - 2 / (m : ℝ) := by
    have : 2 / (m : ℝ) ≤ 2 := by
      rw [div_le_iff₀ hmR]; nlinarith [(by exact_mod_cast hm : (1 : ℝ) ≤ m)]
    linarith
  have hcoef1 : 2 - 2 / (m : ℝ) ≤ 2 := by
    have : 0 ≤ 2 / (m : ℝ) := by positivity
    linarith
  obtain ⟨hlow, -⟩ := Refined.pointwise_entropy G m hm hV hPM x hx
  have hH := maxEnt_nonneg G x
  refine ⟨le_min (by linarith) ?_, min_le_eight _ _ hF hmR⟩
  have : (2 - 2 / (m : ℝ)) * Refined.complementEntropy x ≤ 2 * m := by
    calc (2 - 2 / (m : ℝ)) * Refined.complementEntropy x ≤ 2 * Refined.complementEntropy x :=
          mul_le_mul_of_nonneg_right hcoef1 hB0
      _ ≤ 2 * m := by linarith
  linarith

end Bridge

theorem ite_inst {p : Prop} (i j : Decidable p) (a b : ℝ) : @ite ℝ p i a b = @ite ℝ p j a b := by
  rw [Subsingleton.elim i j]

macro "ite_fix" : tactic => `(tactic| first | done | rfl | (exact ite_inst _ _ _ _) | (beta_reduce; exact ite_inst _ _ _ _) | (congr 1; exact ite_inst _ _ _ _) | (convert Iff.rfl using 5) | (convert rfl using 3) | congr!)

/-! ### Reader A -/

section ReaderA_links
variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

theorem A_pm (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (M : Finset E) :
    M ∈ ReaderA.PMs ends ↔ (toG ends hl).IsPerfectMatching M := by
  classical
  unfold ReaderA.PMs ReaderA.IsPM LooplessGraph.IsPerfectMatching
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun v => ?_
  rw [← card_filter_eq_one_iff]
  simp only [← mem_iff_incident ends hl]
  ite_fix

theorem A_poly (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) :
    ReaderA.PMPolytope ends = (toG ends hl).polytope := by
  unfold ReaderA.PMPolytope
  apply polytope_eq
  intro y
  constructor
  · rintro ⟨M, hM, rfl⟩
    refine ⟨M, (A_pm ends hl M).1 ?_, fun e => ?_⟩
    · unfold ReaderA.PMs; simpa using hM
    · unfold ReaderA.indVec; ite_fix
  · rintro ⟨M, hM, hy⟩
    refine ⟨M, ?_, funext fun e => ?_⟩
    · have := (A_pm ends hl M).2 hM
      unfold ReaderA.PMs at this; simpa using this
    · rw [hy e]; unfold ReaderA.indVec; ite_fix

theorem A_H (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) (x : E → ℝ) :
    ReaderA.Hent ends x = maxMatchingEntropy (toG ends hl) x := by
  unfold ReaderA.Hent maxMatchingEntropy
  rw [← entset_eq (toG ends hl) (ReaderA.PMs ends) (A_pm ends hl) x]
  congr 1
  ext h
  simp only [ReaderA.lawEntropies, ReaderA.IsLaw, ReaderA.lawMean, ReaderA.Ent, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, ⟨h0, hoff, h1⟩, hm, he⟩
    refine ⟨p, h0, hoff, h1, fun e => ?_, he⟩
    rw [← hm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ReaderA.indVec]
    ite_fix
  · rintro ⟨p, h0, hoff, h1, hm, he⟩
    refine ⟨p, ⟨h0, hoff, h1⟩, funext fun e => ?_, he⟩
    rw [← hm e, Finset.sum_apply]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ReaderA.indVec]
    ite_fix

theorem closure_A_ent_main : type_of% @ReaderA.reading_ent_main := by
  intro V E _ _ _ _ ends hl m hm hV hN x hx
  rw [A_poly ends hl] at hx
  rw [A_H ends hl]
  have hPM : Nonempty (toG ends hl).Matching := by
    obtain ⟨M, hM⟩ := Finset.card_pos.1 (lt_of_lt_of_le Nat.zero_lt_one hN)
    exact ⟨⟨M, (A_pm ends hl M).1 hM⟩⟩
  exact Refined.pointwise_entropy (toG ends hl) m hm hV hPM x hx

theorem closure_A_cons_nonlinear : type_of% @ReaderA.reading_cons_nonlinear := by
  intro V E _ _ _ _ ends hl m hm hV x hx
  rw [A_poly ends hl] at hx
  rw [A_H ends hl]
  exact frozen_chain (toG ends hl) m hm hV x hx

end ReaderA_links

/-! ### Reader B -/

section ReaderB_links
variable {V E : Type} [Fintype V] [Fintype E]

theorem B_pm [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag)
    (M : Finset E) : M ∈ ReaderB.PM ends ↔ (toG ends hl).IsPerfectMatching M := by
  classical
  unfold ReaderB.PM LooplessGraph.IsPerfectMatching
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun v => ?_
  rw [← card_filter_eq_one_iff]
  simp only [← mem_iff_incident ends hl]
  ite_fix

theorem B_poly [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag) :
    ReaderB.Poly ends = (toG ends hl).polytope := by
  unfold ReaderB.Poly
  apply polytope_eq
  intro y
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M, (B_pm ends hl M).1 hM, fun e => by unfold ReaderB.ind; ite_fix⟩
  · rintro ⟨M, hM, hy⟩
    exact ⟨M, (B_pm ends hl M).2 hM, funext fun e => by rw [hy e]; unfold ReaderB.ind; ite_fix⟩

theorem B_H [DecidableEq V] [DecidableEq E] (ends : E → Sym2 V) (hl : ∀ e, ¬ (ends e).IsDiag)
    (x : E → ℝ) : ReaderB.H ends x = maxMatchingEntropy (toG ends hl) x := by
  unfold ReaderB.H maxMatchingEntropy
  rw [← entset_eq (toG ends hl) (ReaderB.PM ends) (B_pm ends hl) x]
  congr 1
  ext h
  simp only [ReaderB.entSet, ReaderB.IsLaw, ReaderB.mean, ReaderB.Ent, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, ⟨h0, hoff, h1⟩, hm, he⟩
    refine ⟨p, h0, hoff, h1, fun e => ?_, he⟩
    rw [← hm, Finset.sum_apply]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ReaderB.ind]
    ite_fix
  · rintro ⟨p, h0, hoff, h1, hm, he⟩
    refine ⟨p, ⟨h0, hoff, h1⟩, funext fun e => ?_, he⟩
    rw [← hm e, Finset.sum_apply]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, ReaderB.ind]
    ite_fix

theorem closure_B_ent_main : type_of% @ReaderB.reading_ent_main := by
  intro V E _ _ ends hl m hm hV hpm x hx
  classical
  rw [B_poly ends hl] at hx
  rw [B_H ends hl]
  obtain ⟨M, hM⟩ := hpm
  exact Refined.pointwise_entropy (toG ends hl) m hm hV ⟨⟨M, (B_pm ends hl M).1 hM⟩⟩ x hx

theorem closure_B_legacy_nonlinear : type_of% @ReaderB.reading_legacy_nonlinear := by
  intro V E _ _ ends hl m hm hV x hx
  classical
  rw [B_poly ends hl] at hx
  rw [B_H ends hl]
  exact frozen_chain (toG ends hl) m hm hV x hx

end ReaderB_links

/-! ### Reader C -/

section ReaderC_links
variable {V E : Type} [Fintype V] [Fintype E]

theorem C_pm [DecidableEq V] [DecidableEq E] (G : ReaderC.MG V E) (M : Finset E) :
    M ∈ ReaderC.PMs G ↔ (toG G.ends G.nondiag).IsPerfectMatching M := by
  unfold ReaderC.PMs ReaderC.IsPM LooplessGraph.IsPerfectMatching
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [← mem_iff_incident G.ends G.nondiag]

theorem C_poly [DecidableEq V] [DecidableEq E] (G : ReaderC.MG V E) :
    ReaderC.PolyP G = (toG G.ends G.nondiag).polytope := by
  unfold ReaderC.PolyP
  apply polytope_eq
  intro y
  constructor
  · rintro ⟨M, hM, rfl⟩
    exact ⟨M, (C_pm G M).1 hM, fun e => by unfold ReaderC.indic; ite_fix⟩
  · rintro ⟨M, hM, hy⟩
    exact ⟨M, (C_pm G M).2 hM, funext fun e => by rw [hy e]; unfold ReaderC.indic; ite_fix⟩

theorem C_H [DecidableEq V] [DecidableEq E] (G : ReaderC.MG V E) (x : E → ℝ) :
    ReaderC.Hent G x = maxMatchingEntropy (toG G.ends G.nondiag) x := by
  unfold ReaderC.Hent maxMatchingEntropy
  rw [← entset_eq (toG G.ends G.nondiag) (ReaderC.PMs G) (C_pm G) x]
  congr 1
  ext h
  simp only [ReaderC.Lawx, ReaderC.IsLaw, ReaderC.Ent, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · rintro ⟨p, ⟨⟨h0, hoff, h1⟩, hm⟩, he⟩
    refine ⟨p, h0, hoff, h1, fun e => ?_, he⟩
    rw [← hm e]
    refine Finset.sum_congr rfl fun M _ => ?_
    unfold ReaderC.indic; ite_fix
  · rintro ⟨p, h0, hoff, h1, hm, he⟩
    refine ⟨p, ⟨⟨h0, hoff, h1⟩, fun e => ?_⟩, he⟩
    rw [← hm e]
    refine Finset.sum_congr rfl fun M _ => ?_
    unfold ReaderC.indic; ite_fix

theorem closure_C_entropy_main : type_of% @ReaderC.reading_entropy_main := by
  intro V E _ _ G m hm hV x hx hPM
  classical
  rw [C_poly G] at hx
  rw [C_H G]
  obtain ⟨M, hM⟩ := hPM
  exact Refined.pointwise_entropy (toG G.ends G.nondiag) m hm hV ⟨⟨M, (C_pm G M).1 hM⟩⟩ x hx

theorem closure_C_entropy_nonlinear : type_of% @ReaderC.reading_entropy_nonlinear := by
  intro V E _ _ G m hm hV x hx
  classical
  rw [C_poly G] at hx
  rw [C_H G]
  exact frozen_chain (toG G.ends G.nondiag) m hm hV x hx

end ReaderC_links

end

end ClosureMatchingsMEB

#print axioms ClosureMatchingsMEB.closure_A_ent_main
#print axioms ClosureMatchingsMEB.closure_A_cons_nonlinear
#print axioms ClosureMatchingsMEB.closure_B_ent_main
#print axioms ClosureMatchingsMEB.closure_B_legacy_nonlinear
#print axioms ClosureMatchingsMEB.closure_C_entropy_main
#print axioms ClosureMatchingsMEB.closure_C_entropy_nonlinear
