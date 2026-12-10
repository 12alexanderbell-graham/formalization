import Readings.kahnkalai
import OAI.Combinatorics.GraphThreshold.Main

/-! # Target O, family O98: the remarks before Theorem 1.1 (p_E ≤ p_c; attainment and positivity of p_E), closed from
OpenAI's LIBRARY (run 2026-12-10T0228Z).

Row O98 recorded these as "elementary remarks, minor coverage" with no Lean statement. The solution's library proves
attainment and positivity (`criticalThreshold_attained`, `expectationThreshold_attained`, `expectationThreshold_pos`,
`OAI/Combinatorics/GraphThreshold/Thresholds.lean`, inside the solution's import closure); p_E ≤ p_c is proved here
from attainment of p_c and the inclusion of the critical set in the expectation set (a graph containing H contains
every subgraph of H, so at least one copy of it). This module imports the library (never the challenge, which
restates the same names); the definition links are run 2026-12-02T0828Z's `Closure.lean`, copied with the challenge
import replaced. -/

open OAI.LeanBlast.SecondKahnKalai Finset

namespace TargetO.KahnKalaiRemarks

variable {n : ℕ}

open Classical in
/-- The frozen edge finset of a graph on `Fin n`. -/
noncomputable def toEdges (G : SimpleGraph (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1 ∈ G.edgeSet)

theorem mem_compl_edgeSet (G : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) :
    e ∈ Gᶜ.edgeSet ↔ e ∉ G.edgeSet ∧ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b => simp [SimpleGraph.compl_adj, and_comm]

theorem graphOfEdges_toEdges (G : SimpleGraph (Fin n)) : graphOfEdges (toEdges G) = G := by
  ext a b
  simp only [graphOfEdges, toEdges, SimpleGraph.fromEdgeSet_adj, Set.mem_image, Finset.coe_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e, he, hee⟩, -⟩
    have : s(a, b) ∈ G.edgeSet := hee ▸ he
    exact this
  · intro h
    exact ⟨⟨⟨s(a, b), by simpa using h.ne⟩, h, rfl⟩, h.ne⟩

theorem toEdges_graphOfEdges (W : Finset (Edge n)) : toEdges (graphOfEdges W) = W := by
  ext e
  simp only [toEdges, graphOfEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨⟨e', he', hee⟩, -⟩
    rwa [← Subtype.ext hee]
  · intro h
    exact ⟨⟨e, h, rfl⟩, e.2⟩

/-- Edge finsets of the complete graph and graphs on `Fin n` are in bijection. -/
noncomputable def edgesEquiv : Finset (Edge n) ≃ SimpleGraph (Fin n) where
  toFun := graphOfEdges
  invFun := toEdges
  left_inv := toEdges_graphOfEdges
  right_inv := graphOfEdges_toEdges

theorem bw (p : ℝ) (W : Finset (Edge n)) :
    bernoulliWeight p W = p ^ W.card * (1 - p) ^ (Finset.univ \ W).card := by
  classical
  rw [bernoulliWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 3
  · ext e; simp
  · ext e; simp

theorem card_edgeSet (G : SimpleGraph (Fin n)) : Nat.card G.edgeSet = (toEdges G).card := by
  classical
  rw [toEdges, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, G.not_isDiag_of_mem_edgeSet x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

theorem card_compl_edgeSet (G : SimpleGraph (Fin n)) :
    Nat.card Gᶜ.edgeSet = (Finset.univ \ toEdges G).card := by
  classical
  have hmem : ∀ e : Edge n, e ∈ Finset.univ \ toEdges G ↔ e.1 ∉ G.edgeSet := by
    intro e; simp [toEdges]
  have : (Finset.univ \ toEdges G) = Finset.univ.filter (fun e : Edge n => e.1 ∉ G.edgeSet) := by
    ext e; rw [hmem]; simp
  rw [this, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun x => ⟨⟨x.1, ((mem_compl_edgeSet G _).1 x.2).2⟩, ((mem_compl_edgeSet G _).1 x.2).1⟩
      invFun := fun y => ⟨y.1.1, (mem_compl_edgeSet G _).2 ⟨y.2, y.1.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

theorem bernoulliWeight_eq (p : ℝ) (G : SimpleGraph (Fin n)) :
    bernoulliWeight p (toEdges G) = p ^ Nat.card G.edgeSet * (1 - p) ^ Nat.card Gᶜ.edgeSet := by
  rw [bw, card_edgeSet, card_compl_edgeSet]

theorem weight_graphOfEdges (p : ℝ) (W : Finset (Edge n)) :
    bernoulliWeight p W = p ^ Nat.card (graphOfEdges W).edgeSet *
      (1 - p) ^ Nat.card (graphOfEdges W)ᶜ.edgeSet := by
  have := bernoulliWeight_eq p (graphOfEdges W)
  rwa [toEdges_graphOfEdges] at this

/-- The frozen expectation is the readers' finite sum over graphs. -/
theorem bernoulli_sum (p : ℝ) (g : SimpleGraph (Fin n) → ℝ) :
    bernoulliExpectation p (fun W => g (graphOfEdges W)) =
      ∑ G : SimpleGraph (Fin n), p ^ Nat.card G.edgeSet * (1 - p) ^ Nat.card Gᶜ.edgeSet * g G := by
  rw [bernoulliExpectation]
  refine Fintype.sum_equiv (edgesEquiv (n := n)) _ _ (fun W => ?_)
  show bernoulliWeight p W * g (graphOfEdges W) = _
  rw [weight_graphOfEdges]
  rfl

theorem bernoulli_prob (p : ℝ) (P : SimpleGraph (Fin n) → Prop) [DecidablePred P] :
    bernoulliProbability p (fun W => P (graphOfEdges W)) =
      ∑ G : SimpleGraph (Fin n), if P G then p ^ Nat.card G.edgeSet * (1 - p) ^ Nat.card Gᶜ.edgeSet else 0 := by
  classical
  rw [bernoulliProbability]
  refine Fintype.sum_equiv (edgesEquiv (n := n)) _ _ (fun W => ?_)
  simp only [edgesEquiv, Equiv.coe_fn_mk]
  by_cases h : P (graphOfEdges W)
  · simp only [h, ite_true, weight_graphOfEdges]
  · simp only [h, ite_false]

/-- Mathlib's unlabelled copy count, as reader A writes it. -/
theorem copyCount_eq_natCard {W : Type} (G : SimpleGraph (Fin n)) (F : SimpleGraph W) :
    G.copyCount F = Nat.card {G' : G.Subgraph // Nonempty (F ≃g G'.coe)} := by
  classical
  rw [SimpleGraph.copyCount, Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert rfl

/-! ## Reader A -/

theorem A_copy {W : Type} (G : SimpleGraph (Fin n)) (F : SimpleGraph W) :
    ReaderA.copyCount G F = G.copyCount F := (copyCount_eq_natCard G F).symm

theorem A_exp {W : Type} (p : ℝ) (F : SimpleGraph W) : ReaderA.expCount n p F = expectedCopies n p F := by
  rw [expectedCopies, bernoulli_sum (g := fun G => ((G.copyCount F : ℕ) : ℝ))]
  simp only [ReaderA.expCount, ReaderA.gnpWeight, A_copy]

theorem A_prob {W : Type} (p : ℝ) (F : SimpleGraph W) :
    ReaderA.probContains n p F = containmentProbability n p F := by
  rw [containmentProbability, bernoulli_prob (P := fun G => 0 < G.copyCount F)]
  simp only [ReaderA.probContains, ReaderA.gnpWeight, A_copy]

theorem A_pc {V : Type} (H : SimpleGraph V) : ReaderA.pc n H = criticalThreshold n H := by
  simp only [ReaderA.pc, criticalThreshold, A_prob]

theorem A_pE {V : Type} (H : SimpleGraph V) : ReaderA.pE n H = expectationThreshold n H := by
  simp only [ReaderA.pE, expectationThreshold, A_exp]

/-! ## Reader B (its file opens `Classical`) -/

section B
open Classical

theorem B_N {W : Type} (G : SimpleGraph (Fin n)) (F : SimpleGraph W) : ReaderB.N G F = G.copyCount F := by
  rw [copyCount_eq_natCard, ReaderB.N]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun s =>
    ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩)

theorem B_weight (p : ℝ) (G : SimpleGraph (Fin n)) :
    ReaderB.weight n p G = p ^ Nat.card G.edgeSet * (1 - p) ^ Nat.card Gᶜ.edgeSet := by
  simp only [ReaderB.weight, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

theorem B_exp {W : Type} (p : ℝ) (F : SimpleGraph W) : ReaderB.expCount n p F = expectedCopies n p F := by
  rw [expectedCopies, bernoulli_sum (g := fun G => ((G.copyCount F : ℕ) : ℝ))]
  simp only [ReaderB.expCount, B_weight, B_N]

theorem B_prob {W : Type} (p : ℝ) (F : SimpleGraph W) :
    ReaderB.probContains n p F = containmentProbability n p F := by
  rw [containmentProbability, bernoulli_prob (P := fun G => 0 < G.copyCount F)]
  simp only [ReaderB.probContains, B_weight, B_N]

theorem B_card {V : Type} [Fintype V] (H : SimpleGraph V) : H.edgeFinset.card = edgeCount H := by
  rw [edgeCount, Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card]

theorem B_e : Real.exp 1 ^ 50 = Real.exp 50 := by
  rw [← Real.exp_nat_mul]; norm_num

end B

/-! ## Reader C -/

theorem C_copies {W : Type} (G : SimpleGraph (Fin n)) (F : SimpleGraph W) :
    ReaderC.copies G F = G.copyCount F := by
  rw [ReaderC.copies, ← Nat.card_coe_set_eq]
  exact B_N G F

/-- Reader C's sum over edge sets inside `edgeUniv n` is the frozen sum over `Finset (Edge n)`. -/
theorem C_expect (p : ℝ) (g : SimpleGraph (Fin n) → ℝ) :
    ReaderC.gnpExpect n p g = bernoulliExpectation p (fun W => g (graphOfEdges W)) := by
  classical
  rw [ReaderC.gnpExpect, bernoulliExpectation]
  symm
  refine Finset.sum_nbij' (fun W => W.map (Function.Embedding.subtype _))
    (fun E => Finset.univ.filter (fun e : Edge n => e.1 ∈ E)) ?_ ?_ ?_ ?_ ?_
  · intro W _
    simp only [Finset.mem_powerset]
    intro x hx
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨e, -, rfl⟩ := hx
    simp [ReaderC.edgeUniv, e.2]
  · intro E _; simp
  · intro W _
    ext e; simp [e.2]
  · intro E hE
    simp only [Finset.mem_powerset] at hE
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨e, he, rfl⟩; exact he
    · intro hx
      have : ¬ x.IsDiag := by
        have := hE hx; simp [ReaderC.edgeUniv] at this; exact this
      exact ⟨⟨x, this⟩, hx, rfl⟩
  · intro W _
    rw [bw, ReaderC.gnpWeight]
    have hc : (W.map (Function.Embedding.subtype _)).card = W.card := Finset.card_map _
    have hd : (ReaderC.edgeUniv n \ W.map (Function.Embedding.subtype _)).card =
        (Finset.univ \ W).card := by
      rw [← Finset.card_map (Function.Embedding.subtype fun e : Sym2 (Fin n) => ¬ e.IsDiag)]
      congr 1
      ext x
      simp only [ReaderC.edgeUniv, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨hx, hW⟩
        exact ⟨⟨x, hx⟩, fun h => hW ⟨_, h, rfl⟩, rfl⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨e.2, fun ⟨e', he', hee⟩ => he (Subtype.ext hee ▸ he')⟩
    rw [hc, hd]
    congr 2
    simp [graphOfEdges, Finset.coe_map]

theorem C_exp {W : Type} (p : ℝ) (F : SimpleGraph W) : ReaderC.expCount n p F = expectedCopies n p F := by
  rw [expectedCopies, ReaderC.expCount, C_expect]
  simp only [C_copies]

theorem C_prob {W : Type} (p : ℝ) (F : SimpleGraph W) :
    ReaderC.probContain n p F = containmentProbability n p F := by
  classical
  rw [containmentProbability, ReaderC.probContain, C_expect, bernoulliExpectation, bernoulliProbability]
  refine Finset.sum_congr rfl fun W _ => ?_
  simp only [C_copies]
  split_ifs <;> simp

theorem C_pc {V : Type} (H : SimpleGraph V) : ReaderC.pc n H = criticalThreshold n H := by
  simp only [ReaderC.pc, criticalThreshold, C_prob]

theorem C_pE {V : Type} (H : SimpleGraph V) : ReaderC.pE n H = expectationThreshold n H := by
  simp only [ReaderC.pE, expectationThreshold, C_exp]

/-! ## Closures: every reader's Theorem 1.1 and its "In particular" from the frozen statement (taken as a
hypothesis, so the axioms below are those of the bridge alone). `p_E ≤ p_c` (readers A, B, C) and reader B's
attainment and positivity of `p_E` have no frozen counterpart (coverage, see `EXTERNAL_O.md`). -/


/-! ## The remarks -/

theorem weight_nonneg {X : Type} [Fintype X] [DecidableEq X] {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (W : Finset X) : 0 ≤ bernoulliWeight p W := by
  unfold bernoulliWeight
  refine Finset.prod_nonneg fun x _ => ?_
  split_ifs
  · exact hp.1
  · linarith [hp.2]

/-- At any `p ∈ [0,1]`, the expected number of copies of a subgraph of `H` is at least the probability of
containing `H`. -/
theorem prob_le_exp {V : Type} (H : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (F : H.Subgraph) :
    containmentProbability n p H ≤ expectedCopies n p F.coe := by
  classical
  unfold containmentProbability expectedCopies bernoulliProbability bernoulliExpectation
  refine Finset.sum_le_sum fun W _ => ?_
  have hw := weight_nonneg hp W
  split_ifs with h
  · have hF : 0 < (graphOfEdges W).copyCount F.coe :=
      SimpleGraph.copyCount_pos.2 (F.coe_isContained.trans (SimpleGraph.copyCount_pos.1 h))
    have : (1 : ℝ) ≤ ((graphOfEdges W).copyCount F.coe : ℝ) := by exact_mod_cast hF
    nlinarith
  · exact mul_nonneg hw (Nat.cast_nonneg _)

theorem crit_sub_exp {V : Type} (H : SimpleGraph V) {p : ℝ}
    (hp : p ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ (1 / 2 : ℝ) ≤ containmentProbability n p H}) :
    p ∈ {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∀ F : H.Subgraph, (1 / 2 : ℝ) ≤ expectedCopies n p F.coe} :=
  ⟨hp.1, fun F => hp.2.trans (prob_le_exp H hp.1 F)⟩

theorem exp_le_crit {V : Type} [Fintype V] (H : SimpleGraph V) (hV : Fintype.card V ≤ n) :
    expectationThreshold n H ≤ criticalThreshold n H :=
  csInf_le ⟨0, fun _ hq => hq.1.1⟩ (crit_sub_exp H (criticalThreshold_attained n H hV))

theorem closure_A_pE_le_pc : type_of% @ReaderA.reading_pE_le_pc := by
  intro n V _ H _ hV
  rw [A_pc, A_pE]
  exact exp_le_crit H hV

theorem closure_C_pE_le_pc : type_of% @ReaderC.reading_pE_le_pc := by
  intro n V _ H hV _
  rw [C_pc, C_pE]
  exact exp_le_crit H hV

theorem B_isPc {W : Type} {H : SimpleGraph W} {pc : ℝ} : ReaderB.IsPc n H pc ↔
    IsLeast {p : ℝ | p ∈ Set.Icc 0 1 ∧ (1 / 2 : ℝ) ≤ containmentProbability n p H} pc := by
  unfold ReaderB.IsPc; simp only [B_prob]

theorem B_isPE {W : Type} {H : SimpleGraph W} {pE : ℝ} : ReaderB.IsPE n H pE ↔
    IsLeast {p : ℝ | p ∈ Set.Icc 0 1 ∧ ∀ F : H.Subgraph, (1 / 2 : ℝ) ≤ expectedCopies n p F.coe} pE := by
  unfold ReaderB.IsPE; simp only [B_exp]

theorem closure_B_attained : type_of% @ReaderB.readingAttained := by
  intro W _ n H hn _
  refine ⟨⟨criticalThreshold n H, B_isPc.2 ⟨criticalThreshold_attained n H hn, fun p hp => ?_⟩⟩,
    ⟨expectationThreshold n H, B_isPE.2 ⟨expectationThreshold_attained n H hn, fun p hp => ?_⟩⟩⟩
  · exact csInf_le ⟨0, fun _ hq => hq.1.1⟩ hp
  · exact csInf_le ⟨0, fun _ hq => hq.1.1⟩ hp

theorem closure_B_pE_pos : type_of% @ReaderB.readingPEpos := by
  intro W _ n H hn hH pE hE
  have hpE : pE = expectationThreshold n H := by
    rw [← (B_isPE.1 hE).csInf_eq, expectationThreshold]
  rw [hpE]
  exact expectationThreshold_pos n H hn (by rw [← B_card]; exact hH)

theorem closure_B_pE_le_pc : type_of% @ReaderB.readingPE_le_pc := by
  intro W _ n H _ _ pc pE hc hE
  exact (B_isPE.1 hE).2 (crit_sub_exp H (B_isPc.1 hc).1)

end TargetO.KahnKalaiRemarks

#print axioms TargetO.KahnKalaiRemarks.closure_A_pE_le_pc
#print axioms TargetO.KahnKalaiRemarks.closure_C_pE_le_pc
#print axioms TargetO.KahnKalaiRemarks.closure_B_attained
#print axioms TargetO.KahnKalaiRemarks.closure_B_pE_pos
#print axioms TargetO.KahnKalaiRemarks.closure_B_pE_le_pc
