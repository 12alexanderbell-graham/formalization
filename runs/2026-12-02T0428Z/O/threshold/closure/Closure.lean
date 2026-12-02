import Readings.threshold
import ComparatorChallenges.SharpThreshold

/-! # Target O, family O85 (scope document 186): Theorem 1.1 of readers A, B, C closed against the frozen statement
`OAI.Problem313.sharp_threshold_width` (run 2026-12-02T0428Z).

Links: the readers' edges are non-diagonal `Sym2 (Fin n)`, the frozen edges two-element `Finset`s; `s(a, b) ↦ {a, b}`
is a bijection (`edgeEquiv`) commuting with vertex permutations (`edgeEquiv_map`). Graphs correspond by composition,
so a reader's property `P` gives the frozen Boolean function `fOf P`, vertex invariant, increasing and nontrivial when
`P` is (readers B and C state invariance as an iff, reader A one way; both directions follow from `σ` and `σ⁻¹`).
Every reader's `μ_p` equals the frozen `graphMean` (`mean_eq`), so the two quantile sets, hence the infima, agree. -/

open OAI.Problem313

namespace TargetO.Threshold

variable {n : ℕ}

abbrev REdge (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

def pairF (n : ℕ) : Sym2 (Fin n) → Finset (Fin n) :=
  Sym2.lift ⟨fun a b => ({a, b} : Finset (Fin n)), fun a b => Finset.pair_comm a b⟩

theorem pairF_mk (a b : Fin n) : pairF n s(a, b) = {a, b} := rfl

theorem card_pairF (e : REdge n) : (pairF n e.1).card = 2 := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    rw [pairF_mk, Finset.card_pair]
    exact fun h => he (Sym2.mk_isDiag_iff.mpr h)

def toG (e : REdge n) : GraphEdge n := ⟨pairF n e.1, card_pairF e⟩

theorem mem_pairF (z : Sym2 (Fin n)) (x : Fin n) : x ∈ pairF n z ↔ x ∈ z := by
  induction z using Sym2.ind with
  | h a b => simp [pairF_mk]

theorem toG_bij : Function.Bijective (toG (n := n)) := by
  constructor
  · rintro ⟨e, he⟩ ⟨e', he'⟩ h
    have h' : pairF n e = pairF n e' := congrArg Subtype.val h
    apply Subtype.ext
    apply Sym2.ext
    intro x
    rw [← mem_pairF, ← mem_pairF, h']
  · rintro ⟨s, hs⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
    exact ⟨⟨s(a, b), fun h => hab (Sym2.mk_isDiag_iff.mp h)⟩, Subtype.ext (pairF_mk a b)⟩

noncomputable def edgeEquiv (n : ℕ) : REdge n ≃ GraphEdge n := Equiv.ofBijective toG toG_bij

theorem edgeEquiv_apply (e : REdge n) : (edgeEquiv n e).1 = pairF n e.1 := rfl

/-- Permutations: `edgeEquiv (σ e) = σ (edgeEquiv e)`. -/
theorem edgeEquiv_map (σ : Equiv.Perm (Fin n)) (e : REdge n) (h : ¬ (Sym2.map σ e.1).IsDiag) :
    edgeEquiv n ⟨Sym2.map σ e.1, h⟩ = permEdge σ (edgeEquiv n e) := by
  apply Subtype.ext
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | h a b =>
    show pairF n (Sym2.map σ s(a, b)) = ({a, b} : Finset (Fin n)).map σ.toEmbedding
    rw [show Sym2.map σ s(a, b) = s(σ a, σ b) from rfl, pairF_mk]
    simp [Finset.map_insert, Finset.map_singleton]

/-- Reader graphs to frozen graphs and back. -/
noncomputable def cfgEquiv (n : ℕ) : (REdge n → Bool) ≃ GraphConfig n :=
  Equiv.arrowCongr (edgeEquiv n) (Equiv.refl Bool)

open Classical in
/-- The frozen Boolean function of a reader's property. -/
noncomputable def fOf (P : Set (REdge n → Bool)) : GraphConfig n → Bool := fun y => decide ((cfgEquiv n).symm y ∈ P)

/-- The canonical `μ_p`. -/
noncomputable def muR (P : Set (REdge n → Bool)) (p : ℝ) : ℝ := by
  classical
  exact ∑ x : REdge n → Bool, if x ∈ P then ∏ e : REdge n, (if x e = true then p else 1 - p) else 0

theorem mean_eq (P : Set (REdge n → Bool)) (p : ℝ) : graphMean p (fOf P) = muR P p := by
  classical
  unfold graphMean muR
  symm
  convert Fintype.sum_equiv (cfgEquiv n)
    (fun x => if x ∈ P then ∏ e : REdge n, (if x e = true then p else 1 - p) else 0)
    (fun y => graphWeight p y * boolReal (fOf P y)) (fun x => ?_)
  simp only [fOf, Equiv.symm_apply_apply]
  by_cases hx : x ∈ P
  · simp only [hx, if_true, decide_true, boolReal, mul_one, graphWeight]
    convert Fintype.prod_equiv (edgeEquiv n) (fun e => if x e = true then p else 1 - p)
      (fun g => if cfgEquiv n x g = true then p else 1 - p) (fun e => ?_)
    simp [cfgEquiv, Equiv.arrowCongr_apply]
  · simp [hx, boolReal]

theorem quantile_eq (P : Set (REdge n → Bool)) (a : ℝ) :
    graphQuantile a (fOf P) = sInf {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ a ≤ muR P p} := by
  unfold graphQuantile
  congr 1
  ext p
  simp only [Set.mem_setOf_eq, ge_iff_le, mean_eq]

theorem cfg_perm (σ : Equiv.Perm (Fin n)) (y : GraphConfig n) (e : REdge n) :
    (cfgEquiv n).symm (permuteConfig σ y) e =
      (cfgEquiv n).symm y ⟨Sym2.map σ.symm e.1, by rw [Sym2.isDiag_map σ.symm.injective]; exact e.2⟩ := by
  simp only [cfgEquiv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, id_eq, permuteConfig]
  rw [edgeEquiv_map]

theorem invariant_of (P : Set (REdge n → Bool))
    (h : ∀ (σ : Equiv.Perm (Fin n)) (x : REdge n → Bool), x ∈ P →
      (fun e : REdge n => x ⟨Sym2.map σ e.1, by rw [Sym2.isDiag_map σ.injective]; exact e.2⟩) ∈ P) :
    VertexInvariant (fOf P) := by
  classical
  intro σ y
  have key : (cfgEquiv n).symm (permuteConfig σ y) =
      fun e : REdge n => (cfgEquiv n).symm y ⟨Sym2.map σ.symm e.1, by rw [Sym2.isDiag_map σ.symm.injective]; exact e.2⟩ :=
    funext (cfg_perm σ y)
  simp only [fOf, key]
  congr 1
  apply propext
  constructor
  · intro hm
    have := h σ _ hm
    convert this using 2
    rename_i e
    refine congrArg _ (Subtype.ext ?_)
    show e.1 = Sym2.map σ.symm (Sym2.map σ e.1)
    rw [Sym2.map_map]; simp
  · intro hm
    exact h σ.symm _ hm

theorem increasing_of (P : Set (REdge n → Bool))
    (h : ∀ x y : REdge n → Bool, (∀ e, x e = true → y e = true) → x ∈ P → y ∈ P) :
    IncreasingGraphProperty (fOf P) := by
  classical
  intro x y hxy hx
  simp only [fOf, decide_eq_true_eq] at hx ⊢
  refine h _ _ (fun e he => ?_) hx
  simp only [cfgEquiv, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.refl_symm,
    Equiv.coe_refl, Function.comp_apply, id_eq] at he ⊢
  exact hxy _ he

theorem nontrivial_of (P : Set (REdge n → Bool)) (h1 : P.Nonempty) (h2 : P ≠ Set.univ) :
    NontrivialGraphProperty (fOf P) := by
  classical
  obtain ⟨x, hx⟩ := h1
  obtain ⟨z, hz⟩ := (Set.ne_univ_iff_exists_notMem P).mp h2
  refine ⟨⟨cfgEquiv n x, by simp [fOf, hx]⟩, ⟨cfgEquiv n z, by simp [fOf, hz]⟩⟩

/-! ## Readers -/

theorem le_iff_A (x y : REdge n → Bool) : x ≤ y ↔ ∀ e, x e = true → y e = true := by
  constructor
  · intro h e he; have := h e; rw [he] at this; exact top_unique this
  · intro h e; cases hx : x e
    · exact Bool.false_le _
    · rw [h e hx]

theorem mu_A (P : Set (REdge n → Bool)) (p : ℝ) : ReaderA.mu p P = muR P p := by
  classical
  unfold ReaderA.mu muR ReaderA.weight
  rfl

theorem closure_A (hF : type_of% @sharp_threshold_width) : type_of% @ReaderA.reading_theorem_1_1 := by
  intro n hn P hP hinc hnt ε hε0 hε1
  have h := hF n (fOf P) ε hn (invariant_of P (fun σ x hx => hP σ x hx))
    (increasing_of P (fun x y hxy hx => hinc x y ((le_iff_A x y).2 hxy) hx))
    (nontrivial_of P (Set.nonempty_iff_ne_empty.2 hnt.1) hnt.2) hε0 hε1
  rw [quantile_eq, quantile_eq] at h
  unfold ReaderA.pThreshold
  simp only [mu_A]
  exact h

theorem mu_B (P : Set (REdge n → Bool)) (p : ℝ) : ReaderB.Threshold.mu p P = muR P p := by
  classical
  unfold ReaderB.Threshold.mu muR
  rw [Finset.sum_filter]

theorem closure_B (hF : type_of% @sharp_threshold_width) : type_of% @ReaderB.Threshold.readingThreshold := by
  intro n hn P hP hinc hnt ε hε0 hε1
  have h := hF n (fOf P) ε hn
    (invariant_of P (fun σ x hx => by
      have := (hP σ⁻¹ x).1 hx
      convert this using 2
      rename_i e
      simp only [ReaderB.Threshold.Config.act, ReaderB.Threshold.Edge.act, inv_inv]))
    (increasing_of P hinc) (nontrivial_of P hnt.1 hnt.2) hε0 hε1
  rw [quantile_eq, quantile_eq] at h
  unfold ReaderB.Threshold.pa ReaderB.Threshold.thresholdSet
  simp only [mu_B]
  exact h

theorem mu_C (P : Set (REdge n → Bool)) (p : ℝ) : ReaderC.mu n p P = muR P p := by
  classical
  unfold ReaderC.mu muR ReaderC.weight
  rw [Finset.sum_filter]

theorem closure_C (hF : type_of% @sharp_threshold_width) : type_of% @ReaderC.reading_threshold := by
  intro n hn P hP hinc hnt ε hε0 hε1
  have h := hF n (fOf P) ε hn (invariant_of P (fun σ x hx => (hP σ x).1 hx))
    (increasing_of P (fun x y hxy hx => hinc x y ((le_iff_A x y).2 hxy) hx))
    (nontrivial_of P hnt.1 hnt.2) hε0 hε1
  rw [quantile_eq, quantile_eq] at h
  unfold ReaderC.pthr
  simp only [mu_C]
  exact h

end TargetO.Threshold

#print axioms TargetO.Threshold.closure_A
#print axioms TargetO.Threshold.closure_B
#print axioms TargetO.Threshold.closure_C
