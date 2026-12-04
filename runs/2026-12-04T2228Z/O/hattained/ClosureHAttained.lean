import Readings.matchings

/-!
# O154: "the maximum defining H is attained" (readers A and B), proved outright

Run 2026-12-04T2228Z. Paper 2 of OpenAI's family 113 defines `H(x)` as the **maximum** entropy of a law of perfect
matchings with mean `x`; both readers wrote it as an `sSup` and stated attainment separately
(`ReaderA.reading_H_attained`, `ReaderB.reading_H_attained`). OpenAI's frozen `maxMatchingEntropy` is an `sSup`
too and no challenge states attainment (disclosed: scope document 113), so these readings have no frozen
counterpart; `runs/2026-12-04T0428Z/O/matchings/closure/ClosureMatchingEntropyBounds.lean` left them open. Here
they are proved outright, so the sentence is checked, not only disclosed.

`attained`: for a finite family `S` of points `w a` (injective) and `x ∈ conv (w '' S)`, the laws on `S` with mean
`x` form a nonempty compact set (closed, inside the unit cube), so the continuous entropy `∑ negMulLog` has a
maximizer among them.
-/

namespace ClosureHAttained

open Set

noncomputable section

section Generic

variable {α ι : Type*} [Fintype α] [DecidableEq α]

/-- Laws on `S` with mean `x`. -/
def laws (S : Finset α) (w : α → (ι → ℝ)) (x : ι → ℝ) : Set (α → ℝ) :=
  {p | (∀ a, 0 ≤ p a) ∧ (∀ a, a ∉ S → p a = 0) ∧ ∑ a ∈ S, p a = 1 ∧ ∑ a ∈ S, p a • w a = x}

def ent (S : Finset α) (p : α → ℝ) : ℝ := ∑ a ∈ S, Real.negMulLog (p a)

theorem laws_nonempty (S : Finset α) (w : α → (ι → ℝ)) (hw : Function.Injective w) (x : ι → ℝ)
    (hx : x ∈ convexHull ℝ (w '' ↑S)) : (laws S w x).Nonempty := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  obtain ⟨c, hc0, hc1, hcx⟩ := hx
  refine ⟨fun a => if a ∈ S then c (w a) else 0, fun a => ?_, fun a ha => if_neg ha, ?_, ?_⟩
  · dsimp only
    split_ifs with ha
    · exact hc0 _ (Finset.mem_image_of_mem w ha)
    · exact le_rfl
  · rw [Finset.sum_congr rfl (fun a ha => if_pos ha), ← hc1,
      Finset.sum_image (fun a _ b _ h => hw h)]
  · show ∑ a ∈ S, (if a ∈ S then c (w a) else 0) • w a = x
    have h' : ∑ a ∈ S, (if a ∈ S then c (w a) else 0) • w a = ∑ a ∈ S, c (w a) • w a :=
      Finset.sum_congr rfl (fun a ha => by simp only [if_pos ha])
    rw [h', ← hcx, Finset.sum_image (fun a _ b _ h => hw h)]

theorem laws_isCompact (S : Finset α) (w : α → (ι → ℝ)) (x : ι → ℝ) : IsCompact (laws S w x) := by
  have hbox : IsCompact (Set.pi univ (fun _ : α => Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi (fun _ => isCompact_Icc)
  refine hbox.of_isClosed_subset ?_ ?_
  · have h1 : IsClosed {p : α → ℝ | ∀ a, 0 ≤ p a} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {p : α → ℝ | ∀ a, a ∉ S → p a = 0} := by
      simp only [setOf_forall]
      exact isClosed_iInter fun a => isClosed_iInter fun _ =>
        isClosed_eq (continuous_apply a) continuous_const
    have h3 : IsClosed {p : α → ℝ | ∑ a ∈ S, p a = 1} :=
      isClosed_eq (continuous_finset_sum _ fun a _ => continuous_apply a) continuous_const
    have h4 : IsClosed {p : α → ℝ | ∑ a ∈ S, p a • w a = x} :=
      isClosed_eq (continuous_finset_sum _ fun a _ => (continuous_apply a).smul continuous_const)
        continuous_const
    have : laws S w x = {p : α → ℝ | ∀ a, 0 ≤ p a} ∩ {p | ∀ a, a ∉ S → p a = 0} ∩
        {p | ∑ a ∈ S, p a = 1} ∩ {p | ∑ a ∈ S, p a • w a = x} := by
      ext p; simp [laws, and_assoc]
    rw [this]
    exact ((h1.inter h2).inter h3).inter h4
  · rintro p ⟨h0, hS, h1, -⟩
    simp only [mem_pi, mem_univ, mem_Icc, forall_const]
    intro a
    refine ⟨h0 a, ?_⟩
    by_cases ha : a ∈ S
    · rw [← h1]
      exact Finset.single_le_sum (fun b _ => h0 b) ha
    · rw [hS a ha]; exact zero_le_one

theorem attained (S : Finset α) (w : α → (ι → ℝ)) (hw : Function.Injective w) (x : ι → ℝ)
    (hx : x ∈ convexHull ℝ (w '' ↑S)) :
    ∃ p ∈ laws S w x, ∀ q ∈ laws S w x, ent S q ≤ ent S p := by
  have hc : ContinuousOn (ent S) (laws S w x) :=
    (continuous_finset_sum _ fun a _ => Real.continuous_negMulLog.comp (continuous_apply a)).continuousOn
  obtain ⟨p, hp, hmax⟩ := (laws_isCompact S w x).exists_isMaxOn (laws_nonempty S w hw x hx) hc
  exact ⟨p, hp, fun q hq => hmax hq⟩

/-- The entropies of laws with mean `x` have a greatest element, which is their `sSup`. -/
theorem isGreatest (S : Finset α) (w : α → (ι → ℝ)) (hw : Function.Injective w) (x : ι → ℝ)
    (hx : x ∈ convexHull ℝ (w '' ↑S)) :
    ∃ p ∈ laws S w x, IsGreatest (ent S '' laws S w x) (ent S p) := by
  obtain ⟨p, hp, hmax⟩ := attained S w hw x hx
  exact ⟨p, hp, ⟨p, hp, rfl⟩, by rintro _ ⟨q, hq, rfl⟩; exact hmax q hq⟩

end Generic

theorem ind_injective {E : Type} [DecidableEq E] (f : Finset E → E → ℝ)
    (hf : ∀ M e, f M e = if e ∈ M then 1 else 0) : Function.Injective f := by
  intro M M' h
  ext e
  have := congrFun h e
  rw [hf, hf] at this
  by_cases h1 : e ∈ M <;> by_cases h2 : e ∈ M' <;> simp_all

/-! ## Reader B -/

open Classical in
theorem closure_B_H_attained : type_of% @ReaderB.reading_H_attained := by
  intro V E _ _ ends x hx
  have hw : Function.Injective (fun M : Finset E => ReaderB.ind M) :=
    ind_injective _ (fun M e => by unfold ReaderB.ind; congr)
  have hx' : x ∈ convexHull ℝ ((fun M : Finset E => ReaderB.ind M) '' ↑(ReaderB.PM ends)) := hx
  have hset : ReaderB.entSet ends x =
      ent (ReaderB.PM ends) '' laws (ReaderB.PM ends) (fun M => ReaderB.ind M) x := by
    ext h
    constructor
    · rintro ⟨p, ⟨h0, hS, h1⟩, hm, rfl⟩
      exact ⟨p, ⟨h0, hS, h1, hm⟩, rfl⟩
    · rintro ⟨p, ⟨h0, hS, h1, hm⟩, rfl⟩
      exact ⟨p, ⟨h0, hS, h1⟩, hm, rfl⟩
  obtain ⟨p, hp, hg⟩ := isGreatest (ReaderB.PM ends) _ hw x hx'
  rw [← hset] at hg
  refine ⟨hg.nonempty, hg.bddAbove, p, ⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2, ?_⟩
  unfold ReaderB.H
  rw [hg.csSup_eq]
  rfl

/-! ## Reader A -/

theorem closure_A_H_attained : type_of% @ReaderA.reading_H_attained := by
  intro V E _ _ _ _ ends x hx
  classical
  have hw : Function.Injective (fun M : Finset E => ReaderA.indVec M) :=
    ind_injective _ (fun M e => by unfold ReaderA.indVec; congr)
  have hPMs : {M | ReaderA.IsPM ends M} = (↑(ReaderA.PMs ends) : Set (Finset E)) := by
    ext M; simp [ReaderA.PMs]
  have hx' : x ∈ convexHull ℝ ((fun M : Finset E => ReaderA.indVec M) '' ↑(ReaderA.PMs ends)) := by
    rw [← hPMs]; exact hx
  have hset : ReaderA.lawEntropies ends x =
      ent (ReaderA.PMs ends) '' laws (ReaderA.PMs ends) (fun M => ReaderA.indVec M) x := by
    ext h
    constructor
    · rintro ⟨p, ⟨h0, hS, h1⟩, hm, rfl⟩
      exact ⟨p, ⟨h0, hS, h1, hm⟩, rfl⟩
    · rintro ⟨p, ⟨h0, hS, h1, hm⟩, rfl⟩
      exact ⟨p, ⟨h0, hS, h1⟩, hm, rfl⟩
  obtain ⟨p, -, hg⟩ := isGreatest (ReaderA.PMs ends) _ hw x hx'
  rw [← hset] at hg
  unfold ReaderA.Hent
  rw [hg.csSup_eq]
  exact hg

end

end ClosureHAttained

#print axioms ClosureHAttained.closure_B_H_attained
#print axioms ClosureHAttained.closure_A_H_attained
