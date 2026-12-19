import Mathlib
import Readings.Hadwiger
import ComparatorChallenges.HadwigerCounterexample
import Closure.Hadwiger

/-! # Target O, family O41 (Hadwiger counterexample): Corollary 1.2 closed outright (run 2026-12-19T1027Z).

Corollary 1.2 of the paper: arbitrarily large `m` with an `m`-vertex graph `G` and
`h(G) < 26m/75 + 2/3 < m/2 ≤ χ_f(G) ≤ χ(G)`. Filed since run 2026-12-16T2227Z as "the remaining gap is the disclosed
one" (scope document 157: "The paper's fractional-chromatic strengthening ... outside this selected statement"). The
disclosure says the release's Lean does not STATE χ_f; it does not make the corollary unreachable. The frozen
`exists_counterexamples` gives `α(G) ≤ 2` and every other link of the chain, and the two χ_f links are elementary for
every fractional coloring in each reader's own definition:

* `two_mul_sum_ge`: if every weighted set has at most two vertices and every vertex is covered with weight at least
  one, then `|V| ≤ 2 · (total weight)` (double counting: `|V| ≤ Σ_v Σ_{I ∋ v} w_I = Σ_I |I| w_I ≤ 2 Σ_I w_I`);
  with `α(G) ≤ 2` every independent set has at most two vertices, so `m/2 ≤ χ_f(G)`;
* `coloring weights`: a proper `k`-colouring gives the fractional colouring with weight one on each colour class, of
  total weight at most `k`, so `χ_f(G) ≤ χ(G)`;
* reader B asks the minimum to be ATTAINED (`IsFractionalChromaticNumber`): `B_exists_min`, by compactness of the
  feasible weights of total at most that of one feasible weighting (a closed subset of a box in a finite product).

Frozen statement taken with `type_of%`, never retyped. Clique-minor bridges are those of `Closure.Hadwiger`
(run 2026-11-27T1317Z), reused by name. -/

namespace TargetO.HadwigerCor

open OAI.LinearListHadwiger TargetO.Hadwiger Finset

variable {V : Type} [Fintype V]

/-! ## The double-counting lower bound -/

/-- Double counting: weights `w ≥ 0` on a finite family `s` of sets of at most two vertices, covering every vertex
with weight at least one, have total weight at least `|V| / 2`. -/
theorem two_mul_sum_ge {ι : Type} (s : Finset ι) (f : ι → Finset V) (hcard : ∀ i ∈ s, (f i).card ≤ 2)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) [∀ v : V, DecidablePred fun i => v ∈ f i]
    (hcov : ∀ v : V, 1 ≤ ∑ i ∈ s.filter (fun i => v ∈ f i), w i) :
    (Fintype.card V : ℝ) ≤ 2 * ∑ i ∈ s, w i := by
  classical
  have h1 : (Fintype.card V : ℝ) ≤ ∑ v : V, ∑ i ∈ s.filter (fun i => v ∈ f i), w i := by
    have : (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    rw [this]
    exact Finset.sum_le_sum fun v _ => hcov v
  have h2 : ∑ v : V, ∑ i ∈ s.filter (fun i => v ∈ f i), w i = ∑ i ∈ s, ((f i).card : ℝ) * w i := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
  have h3 : ∑ i ∈ s, ((f i).card : ℝ) * w i ≤ ∑ i ∈ s, 2 * w i :=
    Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i hi) (hw i hi)
  rw [← Finset.mul_sum] at h3
  linarith

/-- An independent set of a graph with `α(G) ≤ 2` has at most two vertices. -/
theorem card_le_two (G : SimpleGraph V) (hα : G.indepNum ≤ 2) {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    I.card ≤ 2 :=
  (hI.card_le_indepNum).trans hα

/-! ## Colour classes -/

/-- The colour class of `j` of a colouring, as a finset. -/
noncomputable def cls {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (j : Fin k) : Finset V := by
  classical exact univ.filter (fun v => C v = j)

theorem mem_cls {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (j : Fin k) (v : V) :
    v ∈ cls C j ↔ C v = j := by
  classical
  unfold cls; simp

theorem cls_indep {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (j : Fin k) :
    G.IsIndepSet (cls C j : Set V) := by
  intro v hv w hw hvw hadj
  have h1 := (mem_cls C j v).1 hv
  have h2 := (mem_cls C j w).1 hw
  exact C.valid hadj (h1.trans h2.symm)

/-- The colour classes of a colouring. -/
noncomputable def classes {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) : Finset (Finset V) := by
  classical exact (univ : Finset (Fin k)).image (cls C)

theorem classes_card {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) : (classes C).card ≤ k := by
  classical
  unfold classes
  exact (Finset.card_image_le).trans (by simp)

theorem mem_classes {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (v : V) :
    cls C (C v) ∈ classes C ∧ v ∈ cls C (C v) := by
  classical
  refine ⟨?_, (mem_cls C _ v).2 rfl⟩
  unfold classes
  exact Finset.mem_image.2 ⟨C v, Finset.mem_univ _, rfl⟩

theorem indep_of_mem_classes {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) {I : Finset V}
    (hI : I ∈ classes C) : G.IsIndepSet (I : Set V) := by
  classical
  unfold classes at hI
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hI
  exact cls_indep C j

/-- Weight one on each colour class. -/
noncomputable def ind {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (I : Finset V) : ℝ := by
  classical exact if I ∈ classes C then 1 else 0

theorem ind_nonneg {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (I : Finset V) : 0 ≤ ind C I := by
  classical
  unfold ind; split_ifs <;> norm_num

theorem ind_le_one {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (I : Finset V) : ind C I ≤ 1 := by
  classical
  unfold ind; split_ifs <;> norm_num

theorem ind_cls {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (v : V) : ind C (cls C (C v)) = 1 := by
  classical
  unfold ind; rw [if_pos (mem_classes C v).1]

theorem ind_eq_zero {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) {I : Finset V} (h : I ∉ classes C) :
    ind C I = 0 := by
  classical
  unfold ind; rw [if_neg h]

/-- Total weight of `ind C` over any family of finsets: at most the number of colours. -/
theorem sum_ind_le {k : ℕ} {G : SimpleGraph V} (C : G.Coloring (Fin k)) (s : Finset (Finset V)) :
    ∑ I ∈ s, ind C I ≤ k := by
  classical
  calc ∑ I ∈ s, ind C I ≤ ∑ I ∈ s ∩ classes C, ind C I := by
        refine le_of_eq (Finset.sum_subset Finset.inter_subset_left fun I hI hI' => ?_).symm
        exact ind_eq_zero C fun hc => hI' (Finset.mem_inter.2 ⟨hI, hc⟩)
    _ ≤ ∑ I ∈ s ∩ classes C, (1 : ℝ) := Finset.sum_le_sum fun I _ => ind_le_one C I
    _ = ((s ∩ classes C).card : ℝ) := by simp
    _ ≤ (classes C).card := by exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    _ ≤ k := by exact_mod_cast classes_card C

/-- A sum of nonnegative terms over a finset is at least the term at a member. -/
theorem single_le_sum {ι : Type} {s : Finset ι} {g : ι → ℝ} (hg : ∀ i ∈ s, 0 ≤ g i) {i : ι} (hi : i ∈ s) :
    g i ≤ ∑ j ∈ s, g j :=
  Finset.single_le_sum hg hi

/-! ## The frozen data -/

/-- What the frozen statement gives for one `M`, cast to `ℝ`, with the Hadwiger number and the chromatic number
in the frozen definitions. -/
theorem frozen_data (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) (N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 0 < m ∧ ∃ G : SimpleGraph (Fin m), G.indepNum ≤ 2 ∧
      (hadwigerNumber G : ℝ) < 26 * (m : ℝ) / 75 + 2 / 3 ∧ 26 * (m : ℝ) / 75 + 2 / 3 < (m : ℝ) / 2 ∧
      G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞) := by
  obtain ⟨m, hm, G, hα, -, hh, hlt, -, -, -, hχ⟩ := H N
  refine ⟨m, le_trans (le_max_left _ _) hm, by have := le_max_right N 5; omega, G, hα, ?_, ?_, hχ⟩
  · have := (Rat.cast_lt (K := ℝ)).2 hh
    push_cast at this
    exact this
  · have := (Rat.cast_lt (K := ℝ)).2 hlt
    push_cast at this
    exact this

/-- A proper colouring with `χ(G)` colours. -/
theorem coloring_toNat {m : ℕ} (G : SimpleGraph (Fin m)) (hχ : G.chromaticNumber = (G.chromaticNumber.toNat : ℕ∞)) :
    Nonempty (G.Coloring (Fin G.chromaticNumber.toNat)) :=
  SimpleGraph.colorable_of_chromaticNumber_ne_top (by rw [hχ]; exact ENat.coe_ne_top _)

/-! ## Reader A -/

theorem A_mem_indepSets {m : ℕ} (G : SimpleGraph (Fin m)) (I : Finset (Fin m)) :
    I ∈ ReaderA.indepSets G ↔ G.IsIndepSet (I : Set (Fin m)) := by
  unfold ReaderA.indepSets
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem A_feasible {m : ℕ} (G : SimpleGraph (Fin m)) {k : ℕ} (C : G.Coloring (Fin k)) :
    ReaderA.IsFracColoring G (ind C) ∧ ∑ I ∈ ReaderA.indepSets G, ind C I ≤ k := by
  refine ⟨⟨fun I _ => ind_nonneg C I, fun v => ?_⟩, sum_ind_le C _⟩
  have hmem : cls C (C v) ∈ (ReaderA.indepSets G).filter (fun I => v ∈ I) := by
    rw [Finset.mem_filter, A_mem_indepSets]
    exact ⟨cls_indep C _, (mem_classes C v).2⟩
  have := single_le_sum (fun I _ => ind_nonneg C I) hmem
  rw [ind_cls] at this
  convert this using 2
  ext; simp

theorem A_lower {m : ℕ} (G : SimpleGraph (Fin m)) (hα : G.indepNum ≤ 2) (w : Finset (Fin m) → ℝ)
    (hw : ReaderA.IsFracColoring G w) : (m : ℝ) / 2 ≤ ∑ I ∈ ReaderA.indepSets G, w I := by
  classical
  have hcard : ∀ I ∈ ReaderA.indepSets G, (id I).card ≤ 2 := fun I hI =>
    card_le_two G hα ((A_mem_indepSets G I).1 hI)
  have := two_mul_sum_ge (ReaderA.indepSets G) id hcard w hw.1 (fun v => by convert hw.2 v <;> rfl)
  simp only [Fintype.card_fin] at this
  linarith

theorem A_cor (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderA.reading_cor_1_2 := by
  intro N
  obtain ⟨m, hN, hm, G, hα, hh, hlt, hχ⟩ := frozen_data H N
  refine ⟨m, hN, hm, G, ?_, hlt, ?_, ?_⟩
  · have hA : ReaderA.hadwiger G ≤ hadwigerNumber G := by
      classical
      apply le_frozen
      rw [← A_minor]
      unfold ReaderA.hadwiger
      exact Nat.findGreatest_spec (Nat.zero_le _) ((A_minor G 0).2 (minor_zero G))
    exact lt_of_le_of_lt (by exact_mod_cast hA) hh
  · obtain ⟨C⟩ := coloring_toNat G hχ
    have hmem : (∑ I ∈ ReaderA.indepSets G, ind C I) ∈
        {r : ℝ | ∃ w : Finset (Fin m) → ℝ, ReaderA.IsFracColoring G w ∧ r = ∑ I ∈ ReaderA.indepSets G, w I} :=
      ⟨ind C, (A_feasible G C).1, rfl⟩
    unfold ReaderA.fracChromatic
    exact le_csInf ⟨_, hmem⟩ (by rintro r ⟨w, hw, rfl⟩; exact A_lower G hα w hw)
  · have hcol : G.Colorable (ReaderA.chromatic G) := by
      classical
      unfold ReaderA.chromatic
      exact Nat.find_spec _
    obtain ⟨C⟩ := hcol
    have hmem : (∑ I ∈ ReaderA.indepSets G, ind C I) ∈
        {r : ℝ | ∃ w : Finset (Fin m) → ℝ, ReaderA.IsFracColoring G w ∧ r = ∑ I ∈ ReaderA.indepSets G, w I} :=
      ⟨ind C, (A_feasible G C).1, rfl⟩
    unfold ReaderA.fracChromatic
    refine le_trans (csInf_le ⟨0, ?_⟩ hmem) (A_feasible G C).2
    rintro r ⟨w, hw, rfl⟩
    exact Finset.sum_nonneg fun I hI => hw.1 I hI

/-! ## Reader C -/

section C
open Classical

theorem C_feasible (G : SimpleGraph V) {k : ℕ} (C : G.Coloring (Fin k)) :
    ∃ s ∈ {s : ℝ | ∃ w : Finset V → ℝ, (∀ I, 0 ≤ w I) ∧
      (∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter
        (fun I : Finset V => G.IsIndepSet (I : Set V) ∧ v ∈ I), w I) ∧
      s = ∑ I ∈ Finset.univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), w I}, s ≤ k := by
  refine ⟨_, ⟨ind C, fun I => ind_nonneg C I, fun v => ?_, rfl⟩, sum_ind_le C _⟩
  have hmem : cls C (C v) ∈ Finset.univ.filter
      (fun I : Finset V => G.IsIndepSet (I : Set V) ∧ v ∈ I) := by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, cls_indep C _, (mem_classes C v).2⟩
  have := single_le_sum (fun I _ => ind_nonneg C I) hmem
  rw [ind_cls] at this
  exact this

theorem C_lower (G : SimpleGraph V) (hα : G.indepNum ≤ 2) (w : Finset V → ℝ)
    (hw0 : ∀ I, 0 ≤ w I)
    (hcov : ∀ v : V, 1 ≤ ∑ I ∈ Finset.univ.filter
        (fun I : Finset V => G.IsIndepSet (I : Set V) ∧ v ∈ I), w I) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ I ∈ Finset.univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)), w I := by
  classical
  have hcard : ∀ I ∈ Finset.univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V)),
      (id I).card ≤ 2 := fun I hI => by
    rw [Finset.mem_filter] at hI
    exact card_le_two G hα hI.2
  have := two_mul_sum_ge (Finset.univ.filter (fun I : Finset V => G.IsIndepSet (I : Set V))) id hcard w
    (fun I _ => hw0 I) (fun v => by rw [Finset.filter_filter]; convert hcov v <;> rfl)
  linarith

theorem C_cor (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderC.reading_cor_1_2 := by
  intro N
  obtain ⟨m, hN, hm, G, hα, hh, hlt, hχ⟩ := frozen_data H N
  have hCeq : ReaderC.hadwiger G = hadwigerNumber G := by
    unfold ReaderC.hadwiger hadwigerNumber
    congr 1
    ext t
    exact C_minor G t
  obtain ⟨C⟩ := coloring_toNat G hχ
  obtain ⟨s0, hs0, hle⟩ := C_feasible G C
  refine ⟨m, hN, hm, G, ?_, hlt, ?_, G.chromaticNumber.toNat, hχ, ?_⟩
  · rw [hCeq]; exact hh
  · unfold ReaderC.fracChromatic
    refine le_csInf ⟨s0, hs0⟩ ?_
    rintro r ⟨w, hw0, hcov, rfl⟩
    have := C_lower G hα w hw0 hcov
    simpa only [Fintype.card_fin] using this
  · unfold ReaderC.fracChromatic
    refine le_trans (csInf_le ⟨0, ?_⟩ hs0) hle
    rintro r ⟨w, hw0, -, rfl⟩
    exact Finset.sum_nonneg fun I _ => hw0 I

end C

/-! ## Reader B: the minimum is attained -/

section B
open Classical

/-- Reader B's index type: independent finsets. -/
abbrev BI (G : SimpleGraph V) := {I : Finset V // G.IsIndepSet (I : Set V)}

theorem B_feasible (G : SimpleGraph V) {k : ℕ} (C : G.Coloring (Fin k)) :
    ReaderB.IsFractionalColoring G (fun I : BI G => ind C I.1) ∧ ∑ I : BI G, ind C I.1 ≤ k := by
  refine ⟨⟨fun I => ind_nonneg C I.1, fun v => ?_⟩, ?_⟩
  · let J : BI G := ⟨cls C (C v), cls_indep C _⟩
    have hmem : J ∈ (Finset.univ : Finset (BI G)).filter (fun I => v ∈ I.1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, (mem_classes C v).2⟩
    have := single_le_sum (g := fun I : BI G => ind C I.1) (fun I _ => ind_nonneg C I.1) hmem
    simp only [J, ind_cls] at this
    convert this using 2
  · have h := sum_ind_le C ((Finset.univ : Finset (BI G)).map (Function.Embedding.subtype _))
    rw [Finset.sum_map] at h
    exact h

theorem B_lower (G : SimpleGraph V) (hα : G.indepNum ≤ 2) (w : BI G → ℝ)
    (hw : ReaderB.IsFractionalColoring G w) : (Fintype.card V : ℝ) / 2 ≤ ∑ I, w I := by
  have := two_mul_sum_ge (Finset.univ : Finset (BI G)) (fun I => I.1)
    (fun I _ => card_le_two G hα I.2) w (fun I _ => hw.1 I) (fun v => by convert hw.2 v)
  linarith

/-- The fractional chromatic number is attained (reader B asks for the minimum): the feasible weightings of total
at most that of one feasible weighting `w0` form a compact set (closed, inside the box `[0, Σ w0]^ι`). -/
theorem B_exists_min (G : SimpleGraph V) (w0 : BI G → ℝ) (hw0 : ReaderB.IsFractionalColoring G w0) :
    ∃ x, ReaderB.IsFractionalChromaticNumber G x ∧ x ≤ ∑ I, w0 I := by
  set T := ∑ I, w0 I with hT
  let F : Set (BI G → ℝ) := {w | ReaderB.IsFractionalColoring G w ∧ ∑ I, w I ≤ T}
  have hFsub : F ⊆ Set.Icc (fun _ => 0) (fun _ => T) := by
    rintro w ⟨hw, hle⟩
    refine ⟨fun I => hw.1 I, fun I => ?_⟩
    exact le_trans (Finset.single_le_sum (fun J _ => hw.1 J) (Finset.mem_univ I)) hle
  have hc : Continuous fun w : BI G → ℝ => ∑ I, w I := continuous_finsetSum _ fun I _ => continuous_apply I
  have hFclosed : IsClosed F := by
    have h1 : IsClosed {w : BI G → ℝ | ∀ I, 0 ≤ w I} := by
      have : {w : BI G → ℝ | ∀ I, 0 ≤ w I} = ⋂ I, {w | 0 ≤ w I} := by ext; simp
      rw [this]
      exact isClosed_iInter fun I => isClosed_le continuous_const (continuous_apply I)
    have h2 : IsClosed {w : BI G → ℝ | ∀ v : V,
        1 ≤ ∑ I : BI G with v ∈ I.1, w I} := by
      have : {w : BI G → ℝ | ∀ v : V, 1 ≤ ∑ I : BI G with v ∈ I.1, w I} =
          ⋂ v, {w | 1 ≤ ∑ I : BI G with v ∈ I.1, w I} := by ext; simp
      rw [this]
      exact isClosed_iInter fun v => isClosed_le continuous_const
        (continuous_finsetSum _ fun I _ => continuous_apply I)
    have : F = ({w : BI G → ℝ | ∀ I, 0 ≤ w I} ∩ {w | ∀ v : V, 1 ≤ ∑ I : BI G with v ∈ I.1, w I}) ∩
        {w | ∑ I, w I ≤ T} := by
      ext w; simp only [F, ReaderB.IsFractionalColoring, Set.mem_setOf_eq, Set.mem_inter_iff]
    rw [this]
    exact (h1.inter h2).inter (isClosed_le hc continuous_const)
  have hFcpt : IsCompact F := (isCompact_Icc).of_isClosed_subset hFclosed hFsub
  have hFne : F.Nonempty := ⟨w0, hw0, le_rfl⟩
  obtain ⟨w1, hw1, hmin⟩ := hFcpt.exists_isMinOn hFne hc.continuousOn
  refine ⟨∑ I, w1 I, ⟨⟨w1, hw1.1, rfl⟩, fun w hw => ?_⟩, hw1.2⟩
  by_cases hle : ∑ I, w I ≤ T
  · exact hmin ⟨hw, hle⟩
  · exact le_trans hw1.2 (le_of_lt (not_le.1 hle))

theorem B_cor (H : type_of% @OAI.HadwigerCounterexample.exists_counterexamples) :
    type_of% @ReaderB.reading_cor_1_2 := by
  intro N
  obtain ⟨m, hN, hm, G, hα, hh, hlt, hχ⟩ := frozen_data H N
  obtain ⟨C⟩ := coloring_toNat G hχ
  obtain ⟨hw0, hle⟩ := B_feasible G C
  obtain ⟨x, hx, hxle⟩ := B_exists_min G _ hw0
  refine ⟨m, hN, hm, G, hadwigerNumber G,
    ⟨(B_minor G _).2 (frozen_mem G), fun t ht => le_frozen G ((B_minor G t).1 ht)⟩,
    x, hx, G.chromaticNumber.toNat, hχ, hh, hlt, ?_, hxle.trans hle⟩
  obtain ⟨⟨w, hw, rfl⟩, -⟩ := hx
  have := B_lower G hα w hw
  simpa only [Fintype.card_fin] using this

end B

end TargetO.HadwigerCor

#print axioms TargetO.HadwigerCor.A_cor
#print axioms TargetO.HadwigerCor.B_cor
#print axioms TargetO.HadwigerCor.C_cor
