import Closure.PercolationZ3

/-!
# Bridges `BondThetaUSC`, `SiteThetaUSC` for the `percolation` closure

`θ(p) = P_p(|C_0| = ∞)` is upper semicontinuous in `p ∈ ℝ` (frozen laws, frozen clamp
`parameter`). Proof: with `Box n = {x | ∀ j, |x j| ≤ n}`, the event `|C_0| = ∞` is the decreasing
intersection of the events `E_n` = "an open path from `0` inside `Box n` ends at a vertex `z` of
`Box n` having an open edge to a vertex outside `Box n`" (and, for site percolation, `0` open).
`E_n` depends only on the states of the finitely many bonds based in `Box (n+1)` (resp. vertices of
`Box (n+1)`), so it is a cylinder; its probability is a finite sum of products of
`toNNReal (parameter p)`, `toNNReal (σ (parameter p))`, continuous in `p`. Continuity from above
(probability measure, measurable cylinders) gives `θ = ⨅ n, P_p(E_n)`, an infimum of continuous
functions, hence upper semicontinuous.

The continuity readings of readers A, B, C are then closed outright (modulo the frozen theorem
only).
-/

namespace PercClosure

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

section USCBridge

/-! ### Cylinder events have continuous probability -/

/-- Weight of a single state under `Ber(true, false, q)`. -/
noncomputable def usc_wt (q : unitInterval) (b : Bool) : ℝ≥0 :=
  if b = true then unitInterval.toNNReal q else unitInterval.toNNReal (unitInterval.symm q)

theorem usc_wt_continuous (b : Bool) : Continuous fun q => usc_wt q b := by
  cases b
  · simp only [usc_wt, Bool.false_eq_true, ↓reduceIte]
    exact unitInterval.toNNReal_continuous.comp unitInterval.continuous_symm
  · simp only [usc_wt, ↓reduceIte]
    exact unitInterval.toNNReal_continuous

theorem usc_bern_singleton (q : unitInterval) (b : Bool) :
    bernoulliMeasure true false q {b} = (usc_wt q b : ℝ≥0∞) := by
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem (x := true) (y := false) q (measurableSet_singleton _) (by simp) (by simp)]
    simp [usc_wt]
  · rw [bernoulliMeasure_apply_of_mem_of_notMem (x := true) (y := false) q (measurableSet_singleton _) (by simp) (by simp)]
    simp [usc_wt]

theorem usc_parameter_continuous : Continuous OAI.CriticalZ3.parameter := by
  refine continuous_induced_rng.2 ?_
  show Continuous fun p : ℝ => max 0 (min 1 p)
  exact continuous_const.max (continuous_const.min continuous_id)

/-- The frozen product law, for any index type. -/
noncomputable def uscLaw (ι : Type*) (p : ℝ) : Measure (ι → Bool) :=
  Measure.infinitePi (fun _ : ι => bernoulliMeasure true false (OAI.CriticalZ3.parameter p))

theorem usc_cyl_continuous {ι : Type*} (s : Finset ι) (S : Set (∀ i : s, Bool)) :
    Continuous fun p => uscLaw ι p (cylinder s S) := by
  classical
  obtain ⟨T, rfl⟩ := S.toFinite.exists_finset_coe
  have h : ∀ p, uscLaw ι p (cylinder s (T : Set (∀ i : s, Bool))) =
      ((∑ x ∈ T, ∏ i : s, usc_wt (OAI.CriticalZ3.parameter p) (x i) : ℝ≥0) : ℝ≥0∞) := by
    intro p
    rw [uscLaw, Measure.infinitePi_cylinder
      (fun _ : ι => bernoulliMeasure true false (OAI.CriticalZ3.parameter p))
      (mS := T.finite_toSet.measurableSet),
      ← sum_measure_singleton]
    push_cast
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Measure.pi_singleton]
    exact Finset.prod_congr rfl fun i _ => usc_bern_singleton _ _
  rw [show (fun p => uscLaw ι p (cylinder s (T : Set (∀ i : s, Bool)))) = fun p =>
      ((∑ x ∈ T, ∏ i : s, usc_wt (OAI.CriticalZ3.parameter p) (x i) : ℝ≥0) : ℝ≥0∞) from funext h]
  refine ENNReal.continuous_coe.comp
    (continuous_finset_sum _ fun x _ => continuous_finset_prod _ fun i _ => ?_)
  exact (usc_wt_continuous (x i)).comp usc_parameter_continuous

/-- An event that is the decreasing intersection of local events has upper semicontinuous
probability. -/
theorem usc_generic {ι : Type*} (A : Set (ι → Bool)) (E : ℕ → Set (ι → Bool)) (J : ℕ → Finset ι)
    (hA : A = ⋂ n, E n) (hE : Antitone E)
    (hloc : ∀ n (ω ω' : ι → Bool), (∀ i ∈ J n, ω i = ω' i) → ω ∈ E n → ω' ∈ E n) :
    UpperSemicontinuous (fun p => uscLaw ι p A) := by
  have hcyl : ∀ n, E n = cylinder (J n) ((J n).restrict '' E n) := by
    intro n
    ext ω
    rw [mem_cylinder]
    constructor
    · intro h; exact ⟨ω, h, rfl⟩
    · rintro ⟨ω', h', heq⟩
      exact hloc n ω' ω (fun i hi => congrFun heq ⟨i, hi⟩) h'
  have hcont : ∀ n, Continuous (fun p => uscLaw ι p (E n)) := by
    intro n
    rw [hcyl n]
    exact usc_cyl_continuous _ _
  have hmeas : ∀ n, MeasurableSet (E n) := by
    intro n
    rw [hcyl n]
    exact MeasurableSet.cylinder _ (Set.toFinite _).measurableSet
  have heq : (fun p => uscLaw ι p A) = fun p => ⨅ n, uscLaw ι p (E n) := by
    funext p
    rw [hA]
    have : IsProbabilityMeasure (uscLaw ι p) := by unfold uscLaw; infer_instance
    exact hE.measure_iInter (fun n => (hmeas n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩
  rw [heq]
  exact upperSemicontinuous_iInf (fun n => (hcont n).upperSemicontinuous)

/-! ### Boxes and truncation of paths -/

open OAI.CriticalZ3

def uscBox (n : ℕ) : Set Vertex := {x | ∀ j, |x j| ≤ (n : ℤ)}

theorem uscBox_finite (n : ℕ) : (uscBox n).Finite := by
  refine (Set.finite_Icc (fun _ : Fin 3 => -(n : ℤ)) (fun _ => (n : ℤ))).subset ?_
  intro x hx
  exact ⟨fun j => (abs_le.1 (hx j)).1, fun j => (abs_le.1 (hx j)).2⟩

theorem zero_mem_uscBox (n : ℕ) : (0 : Vertex) ∈ uscBox n := fun j => by simp

theorem uscBox_mono (n : ℕ) : uscBox n ⊆ uscBox (n + 1) := fun x hx j =>
  (hx j).trans (by push_cast; linarith)

theorem finite_subset_uscBox (S : Set Vertex) (hS : S.Finite) : ∃ n, S ⊆ uscBox n := by
  obtain ⟨M, hM⟩ := (hS.image (fun x : Vertex => ∑ j, |x j|)).bddAbove
  refine ⟨M.toNat, fun x hx j => ?_⟩
  have h1 : |x j| ≤ ∑ j, |x j| :=
    Finset.single_le_sum (f := fun j => |x j|) (fun j _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j, |x j| ≤ M := hM ⟨x, hx, rfl⟩
  have h3 := Int.self_le_toNat M
  linarith

theorem step_mem_uscBox {w : Vertex} {n : ℕ} (i : Fin 3) (h : step w i ∈ uscBox n) :
    w ∈ uscBox (n + 1) := by
  intro j
  have := h j
  simp only [step] at this
  push_cast
  rw [abs_le] at this ⊢
  split_ifs at this <;> constructor <;> linarith [this.1, this.2]

theorem uscBox_step {z : Vertex} {n : ℕ} (i : Fin 3) (h : z ∈ uscBox n) :
    step z i ∈ uscBox (n + 1) := by
  intro j
  have := h j
  simp only [step]
  push_cast
  rw [abs_le] at this ⊢
  split_ifs <;> constructor <;> linarith [this.1, this.2]

/-- A path from inside `B` to outside `B` has an initial segment inside `B` followed by an
exit step. -/
theorem usc_trunc {V : Type*} (R : V → V → Prop) (B : Set V) {a y : V}
    (h : Relation.ReflTransGen R a y) (ha : a ∈ B) (hy : y ∉ B) :
    ∃ z w, Relation.ReflTransGen (fun u v => R u v ∧ u ∈ B ∧ v ∈ B) a z ∧ z ∈ B ∧ R z w ∧ w ∉ B := by
  have key : (Relation.ReflTransGen (fun u v => R u v ∧ u ∈ B ∧ v ∈ B) a y ∧ y ∈ B) ∨
      ∃ z w, Relation.ReflTransGen (fun u v => R u v ∧ u ∈ B ∧ v ∈ B) a z ∧ z ∈ B ∧ R z w ∧
        w ∉ B := by
    clear hy
    induction h with
    | refl => exact Or.inl ⟨Relation.ReflTransGen.refl, ha⟩
    | @tail b c _ hbc ih =>
      rcases ih with ⟨h1, hb⟩ | h2
      · by_cases hc : c ∈ B
        · exact Or.inl ⟨h1.tail ⟨hbc, hb, hc⟩, hc⟩
        · exact Or.inr ⟨b, c, h1, hb, hbc, hc⟩
      · exact Or.inr h2
  rcases key with ⟨_, hyB⟩ | h2
  · exact absurd hyB hy
  · exact h2

/-- The local events. -/
def uscEv {ι : Type*} (Rel : (ι → Bool) → Vertex → Vertex → Prop) (st : (ι → Bool) → Prop)
    (n : ℕ) : Set (ι → Bool) :=
  {ω | st ω ∧ ∃ z w, Relation.ReflTransGen
      (fun a b => Rel ω a b ∧ a ∈ uscBox n ∧ b ∈ uscBox n) 0 z ∧
      z ∈ uscBox n ∧ Rel ω z w ∧ w ∉ uscBox n}

theorem uscEv_eq {ι : Type*} (Rel : (ι → Bool) → Vertex → Vertex → Prop)
    (st : (ι → Bool) → Prop) :
    {ω | st ω ∧ {y | Relation.ReflTransGen (Rel ω) 0 y}.Infinite} = ⋂ n, uscEv Rel st n := by
  ext ω
  rw [Set.mem_iInter]
  constructor
  · rintro ⟨hs, hinf⟩ n
    obtain ⟨y, hy, hyn⟩ : ∃ y ∈ {y | Relation.ReflTransGen (Rel ω) 0 y}, y ∉ uscBox n := by
      by_contra hcon
      push_neg at hcon
      exact hinf ((uscBox_finite n).subset hcon)
    obtain ⟨z, w, h1, h2, h3, h4⟩ := usc_trunc (Rel ω) (uscBox n) hy (zero_mem_uscBox n) hyn
    exact ⟨hs, z, w, h1, h2, h3, h4⟩
  · intro h
    refine ⟨(h 0).1, fun hfin => ?_⟩
    obtain ⟨n, hn⟩ := finite_subset_uscBox _ hfin
    obtain ⟨_, z, w, h1, _, h3, h4⟩ := h n
    exact h4 (hn ((rtg_mono (R' := Rel ω) (fun a b hab => hab.1) h1).tail h3))

theorem uscEv_anti {ι : Type*} (Rel : (ι → Bool) → Vertex → Vertex → Prop)
    (st : (ι → Bool) → Prop) : Antitone (uscEv Rel st) := by
  refine antitone_nat_of_succ_le fun n => ?_
  rintro ω ⟨hs, z, w, h1, _, h3, h4⟩
  have hw : Relation.ReflTransGen (Rel ω) 0 w := (rtg_mono (R' := Rel ω) (fun a b hab => hab.1) h1).tail h3
  obtain ⟨z', w', h1', h2', h3', h4'⟩ := usc_trunc (Rel ω) (uscBox n) hw (zero_mem_uscBox n)
    (fun hw' => h4 (uscBox_mono n hw'))
  exact ⟨hs, z', w', h1', h2', h3', h4'⟩

theorem usc_cluster {ι : Type*} (Rel : (ι → Bool) → Vertex → Vertex → Prop)
    (st : (ι → Bool) → Prop) (J : ℕ → Finset ι)
    (hst : ∀ n (ω ω' : ι → Bool), (∀ i ∈ J n, ω i = ω' i) → st ω → st ω')
    (hRel : ∀ n (ω ω' : ι → Bool), (∀ i ∈ J n, ω i = ω' i) →
      ∀ z w, z ∈ uscBox n → Rel ω z w → Rel ω' z w) :
    UpperSemicontinuous fun p =>
      uscLaw ι p {ω | st ω ∧ {y | Relation.ReflTransGen (Rel ω) 0 y}.Infinite} := by
  refine usc_generic _ (uscEv Rel st) J (uscEv_eq Rel st) (uscEv_anti Rel st) ?_
  rintro n ω ω' h ⟨hs, z, w, h1, h2, h3, h4⟩
  exact ⟨hst n ω ω' h hs, z, w,
    rtg_mono
      (fun a b hab => ⟨hRel n ω ω' h a b hab.2.1 hab.1, hab.2.1, hab.2.2⟩) h1,
    h2, hRel n ω ω' h z w h2 h3, h4⟩

/-! ### Bond percolation -/

noncomputable def uscJBond (n : ℕ) : Finset Bond := (uscBox_finite (n + 1)).toFinset ×ˢ Finset.univ

theorem mem_uscJBond {n : ℕ} {x : Vertex} (i : Fin 3) (hx : x ∈ uscBox (n + 1)) :
    (x, i) ∈ uscJBond n := by
  rw [uscJBond, Finset.mem_product]
  exact ⟨(Set.Finite.mem_toFinset _).2 hx, Finset.mem_univ i⟩

theorem bondThetaUSC : BondThetaUSC := by
  have e : bondInfiniteAt 0 =
      {ω : BondConfig | True ∧ {y | Relation.ReflTransGen (BondOpen ω) 0 y}.Infinite} := by
    ext ω
    exact ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
  unfold BondThetaUSC
  rw [e]
  refine usc_cluster (ι := Bond) BondOpen (fun _ => True) uscJBond (fun _ _ _ _ _ => trivial) ?_
  rintro n ω ω' h z w hz (⟨i, rfl, hi⟩ | ⟨i, hzi, hi⟩)
  · exact Or.inl ⟨i, rfl, by rw [← h _ (mem_uscJBond i (uscBox_mono n hz))]; exact hi⟩
  · refine Or.inr ⟨i, hzi, ?_⟩
    rw [hzi] at hz
    rw [← h _ (mem_uscJBond i (step_mem_uscBox i hz))]
    exact hi

/-! ### Site percolation -/

noncomputable def uscJSite (n : ℕ) : Finset Vertex := (uscBox_finite (n + 1)).toFinset

theorem siteThetaUSC : SiteThetaUSC := by
  have e : siteInfiniteAt 0 =
      {ω : SiteConfig | ω 0 = true ∧ {y | Relation.ReflTransGen (SiteOpen ω) 0 y}.Infinite} := by
    ext ω
    constructor
    · intro h
      have h0 : ω 0 = true := by
        by_contra h0
        exact h (Set.finite_empty.subset (fun y hy => (h0 hy.1).elim))
      refine ⟨h0, ?_⟩
      have hc : siteCluster ω 0 = {y | Relation.ReflTransGen (SiteOpen ω) 0 y} :=
        Set.ext fun y => ⟨fun hy => hy.2, fun hy => ⟨h0, hy⟩⟩
      have h' : (siteCluster ω 0).Infinite := h
      rwa [hc] at h'
    · rintro ⟨h0, h⟩
      have hc : siteCluster ω 0 = {y | Relation.ReflTransGen (SiteOpen ω) 0 y} :=
        Set.ext fun y => ⟨fun hy => hy.2, fun hy => ⟨h0, hy⟩⟩
      show (siteCluster ω 0).Infinite
      rwa [hc]
  unfold SiteThetaUSC
  rw [e]
  have hJ : ∀ n (x : Vertex), x ∈ uscBox (n + 1) → x ∈ uscJSite n :=
    fun n x hx => (Set.Finite.mem_toFinset _).2 hx
  refine usc_cluster (ι := Vertex) SiteOpen (fun ω => ω 0 = true) uscJSite ?_ ?_
  · intro n ω ω' h h0
    rw [← h 0 (hJ n _ (zero_mem_uscBox _))]
    exact h0
  · rintro n ω ω' h z w hz ⟨hnn, hzo, hwo⟩
    have hw : w ∈ uscBox (n + 1) := by
      obtain ⟨i, rfl | hzi⟩ := id hnn
      · exact uscBox_step i hz
      · rw [hzi] at hz
        exact step_mem_uscBox i hz
    refine ⟨hnn, ?_, ?_⟩
    · rw [← h z (hJ n _ (uscBox_mono n hz))]; exact hzo
    · rw [← h w (hJ n _ hw)]; exact hwo

/-! ### Continuity readings, outright -/

theorem closure_A_cubic_continuity_bond_outright :
    type_of% @ReaderA.reading_cubic_continuity_bond :=
  closure_A_cubic_continuity_bond bondThetaUSC

theorem closure_A_cubic_continuity_site_outright :
    type_of% @ReaderA.reading_cubic_continuity_site :=
  closure_A_cubic_continuity_site siteThetaUSC

theorem closure_B_cubic_bond_continuity_outright :
    type_of% @ReaderB.readingCubicBondContinuity :=
  closure_B_cubic_bond_continuity bondThetaUSC

theorem closure_B_cubic_site_continuity_outright :
    type_of% @ReaderB.readingCubicSiteContinuity :=
  closure_B_cubic_site_continuity siteThetaUSC

theorem closure_C_cubic_bond_continuity_outright :
    type_of% @ReaderC.reading_cubic_bond_continuity :=
  closure_C_cubic_bond_continuity bondThetaUSC

theorem closure_C_cubic_site_continuity_outright :
    type_of% @ReaderC.reading_cubic_site_continuity :=
  closure_C_cubic_site_continuity siteThetaUSC

end USCBridge

end PercClosure

#print axioms PercClosure.bondThetaUSC
#print axioms PercClosure.siteThetaUSC
#print axioms PercClosure.closure_A_cubic_continuity_bond_outright
#print axioms PercClosure.closure_A_cubic_continuity_site_outright
#print axioms PercClosure.closure_B_cubic_bond_continuity_outright
#print axioms PercClosure.closure_B_cubic_site_continuity_outright
#print axioms PercClosure.closure_C_cubic_bond_continuity_outright
#print axioms PercClosure.closure_C_cubic_site_continuity_outright
