import Closure.BruhatFinite

/-!
# O129: `RankInvariance` proved; the corollary closed for readers A, B and C

Run 2026-12-03T0228Z closed the R part of the paper's corollary (invariance of R-polynomials on every
subinterval) for all three readers modulo the named Prop `KLClosure.RankInvariance`: an order
isomorphism of Bruhat intervals preserves `ℓ(b) − ℓ(u)` (gradedness, Björner–Brenti 2.2.6).

This file proves it in the frozen strong Bruhat order (`OAI.KLInvariance.BruhatLE`), from the strong
exchange condition (`runs/2026-12-03T1028Z/coxeter/StrongExchange.lean`):

* `KLClosure.desc_step` : a Bruhat step `a → w` with `s` a left descent of `w` is `a = s w`, or
  `s a → s w` is again a step (strong exchange on a reduced word of `w` beginning with `s`).
* `KLClosure.lift_mono` : the lifting property (Björner–Brenti 2.2.7) and its monotone companion,
  by induction on the chain: if `u ≤ w`, `s w < w`, `s u > u` then `s u ≤ w` and `u ≤ s w`; if
  `u ≤ w`, `s w > w`, `s u > u` then `s u ≤ s w`.
* `KLClosure.chain_up` : the chain property: `u < w` gives `z` with `u ≤ z ≤ w`, `ℓ z = ℓ u + 1`.
* `KLClosure.rankInvariance` : `RankInvariance` holds.
* `KLClosure.closure_A_cor_outright`, `closure_B_cor_outright`, `closure_C_cor_outright` : the three
  readers' corollaries, with no named Prop.
-/

namespace KLClosure

open OAI.KLInvariance

universe u v

section Chain

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

local prefix:100 "s " => cs.simple
local prefix:100 "ℓ " => cs.length

theorem le_of_step {x y : W} (h : BruhatStep cs x y) : BruhatLE cs x y :=
  Relation.ReflTransGen.single h

theorem step_simple_mul {x : W} {i : B} (h : ℓ x < ℓ (s i * x)) : BruhatStep cs x (s i * x) :=
  ⟨h, s i, cs.isReflection_simple i, rfl⟩

theorem le_simple_mul {x : W} {i : B} (h : ℓ x < ℓ (s i * x)) : BruhatLE cs x (s i * x) :=
  le_of_step cs (step_simple_mul cs h)

theorem simple_mul_le_of_desc {w : W} {i : B} (h : ℓ (s i * w) < ℓ w) :
    BruhatLE cs (s i * w) w := by
  have h' : ℓ (s i * w) < ℓ (s i * (s i * w)) := by
    rwa [cs.simple_mul_simple_cancel_left]
  have := le_simple_mul cs h'
  rwa [cs.simple_mul_simple_cancel_left] at this

/-- A step `a → w` with `s` a left descent of `w`: either `a = s w`, or `s a → s w` is a step. -/
theorem desc_step {a w : W} {i : B} (hs : BruhatStep cs a w) (hw : ℓ (s i * w) < ℓ w) :
    a = s i * w ∨ BruhatStep cs (s i * a) (s i * w) := by
  obtain ⟨hlt, t, ht, rfl⟩ := hs
  obtain ⟨ω₀, hred, hω₀⟩ := cs.exists_isReduced (s i * (t * a))
  set w := t * a with hwdef
  have hwω : w = cs.wordProd (i :: ω₀) := by
    rw [cs.wordProd_cons, ← hω₀, cs.simple_mul_simple_cancel_left]
  have hlenω₀ : ℓ (s i * w) + 1 = ℓ w := by
    rcases cs.length_simple_mul w i with h | h
    · omega
    · exact h
  have hta : t * w = a := by rw [hwdef, ← mul_assoc, ht.mul_self, one_mul]
  have hl : ℓ (t * cs.wordProd (i :: ω₀)) < ℓ (cs.wordProd (i :: ω₀)) := by
    rw [← hwω, hta]; exact hlt
  obtain ⟨j, hj, e⟩ := cs.exists_eraseIdx_of_length_mul_lt_left ht (i :: ω₀) hl
  rw [← hwω, hta] at e
  rcases j with _ | k
  · left
    rw [e, List.eraseIdx_cons_zero, hω₀]
  · right
    rw [List.eraseIdx_cons_succ, cs.wordProd_cons] at e
    have hk : k < ω₀.length := by simpa using hj
    have hsa : s i * a = cs.wordProd (ω₀.eraseIdx k) := by
      rw [e, cs.simple_mul_simple_cancel_left]
    have hmem : (cs.leftInvSeq ω₀)[k]'(by simpa using hk) ∈ cs.leftInvSeq ω₀ :=
      List.getElem_mem _
    have hinv := cs.isLeftInversion_of_mem_leftInvSeq hred hmem
    have hdel : (cs.leftInvSeq ω₀)[k]'(by simpa using hk) * cs.wordProd ω₀ =
        cs.wordProd (ω₀.eraseIdx k) := by
      rw [← List.getD_eq_getElem _ 1, cs.getD_leftInvSeq_mul_wordProd]
    set t' := (cs.leftInvSeq ω₀)[k]'(by simpa using hk)
    refine ⟨?_, t', hinv.1, ?_⟩
    · rw [hsa, ← hdel, hω₀]; exact hinv.2
    · rw [hsa, ← hdel, ← mul_assoc t', hinv.1.mul_self, one_mul]; exact hω₀

/-- One-step lifting. -/
theorem lift_step {a w : W} {i : B} (hs : BruhatStep cs a w) (hw : ℓ (s i * w) < ℓ w)
    (ha : ℓ a < ℓ (s i * a)) : BruhatLE cs (s i * a) w ∧ BruhatLE cs a (s i * w) := by
  rcases desc_step cs hs hw with rfl | hst
  · rw [cs.simple_mul_simple_cancel_left]
    exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  · exact ⟨(le_of_step cs hst).trans (simple_mul_le_of_desc cs hw),
      (le_simple_mul cs ha).trans (le_of_step cs hst)⟩

/-- One-step `Z`: both endpoints with descent `s`. -/
theorem z_step {a w : W} {i : B} (hs : BruhatStep cs a w) (hw : ℓ (s i * w) < ℓ w)
    (ha : ℓ (s i * a) < ℓ a) : BruhatLE cs (s i * a) (s i * w) := by
  rcases desc_step cs hs hw with rfl | hst
  · exfalso
    rw [cs.simple_mul_simple_cancel_left] at ha
    exact absurd (lt_trans ha hw) (lt_irrefl _)
  · exact le_of_step cs hst

/-- One-step monotonicity: both endpoints with ascent `s`. -/
theorem mono_step {a y : W} {i : B} (hs : BruhatStep cs a y) (ha : ℓ a < ℓ (s i * a))
    (hy : ℓ y < ℓ (s i * y)) : BruhatLE cs (s i * a) (s i * y) := by
  obtain ⟨hlt, t, ht, rfl⟩ := hs
  apply le_of_step
  refine ⟨?_, s i * t * (s i)⁻¹, ht.conj (s i), ?_⟩
  · rcases cs.length_simple_mul a i with h1 | h1 <;>
      rcases cs.length_simple_mul (t * a) i with h2 | h2 <;> omega
  · simp [mul_assoc, cs.simple_mul_simple_cancel_left]

/-- Lifting property and monotonicity, by induction on the chain. -/
theorem lift_mono {u w : W} (h : BruhatLE cs u w) (i : B) :
    (ℓ (s i * w) < ℓ w → ℓ u < ℓ (s i * u) →
        BruhatLE cs (s i * u) w ∧ BruhatLE cs u (s i * w)) ∧
      (ℓ w < ℓ (s i * w) → ℓ u < ℓ (s i * u) → BruhatLE cs (s i * u) (s i * w)) := by
  induction h with
  | refl =>
    refine ⟨fun h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _), fun _ _ => ?_⟩
    exact Relation.ReflTransGen.refl
  | @tail a w hua hstep ih =>
    have haw : BruhatLE cs a w := le_of_step cs hstep
    refine ⟨fun hw hu => ?_, fun hw hu => ?_⟩
    · rcases lt_or_gt_of_ne (cs.length_simple_mul_ne a i) with ha | ha
      · obtain ⟨h1, h2⟩ := ih.1 ha hu
        exact ⟨h1.trans haw, h2.trans (z_step cs hstep hw ha)⟩
      · obtain ⟨h1, h2⟩ := lift_step cs hstep hw ha
        exact ⟨(ih.2 ha hu).trans h1, hua.trans h2⟩
    · rcases lt_or_gt_of_ne (cs.length_simple_mul_ne a i) with ha | ha
      · obtain ⟨h1, -⟩ := ih.1 ha hu
        exact h1.trans (haw.trans (le_simple_mul cs hw))
      · exact (ih.2 ha hu).trans (mono_step cs hstep ha hw)

theorem simple_mul_lt_of_not {x : W} {i : B} (h : ℓ (s i * x) < ℓ x) :
    ℓ (s i * x) < ℓ (s i * (s i * x)) := by
  rwa [cs.simple_mul_simple_cancel_left]

/-- **Chain property** (Björner–Brenti 2.2.6, one step): if `u < w` there is `z` with `u ≤ z ≤ w`
and `ℓ z = ℓ u + 1`. -/
theorem chain_up (n : ℕ) : ∀ u w : W, ℓ w = n → BruhatLE cs u w → u ≠ w →
    ∃ z, BruhatLE cs u z ∧ BruhatLE cs z w ∧ ℓ z = ℓ u + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro u w hn huw hne
  have hlt := length_lt_of_bruhatLE_ne cs huw hne
  have hw1 : w ≠ 1 := by
    rintro rfl; simp at hlt
  obtain ⟨i, hi⟩ := cs.exists_leftDescent_of_ne_one hw1
  have hi' : ℓ (s i * w) < ℓ w := hi
  rcases cs.length_simple_mul u i with hu | hu
  · exact ⟨s i * u, le_simple_mul cs (by omega), ((lift_mono cs huw i).1 hi' (by omega)).1, hu⟩
  · -- `s u < u`
    have hsu_le : BruhatLE cs (s i * u) u := simple_mul_le_of_desc cs (by omega)
    have hsu_asc : ℓ (s i * u) < ℓ (s i * (s i * u)) := simple_mul_lt_of_not cs (by omega)
    obtain ⟨-, hsusw⟩ := (lift_mono cs (hsu_le.trans huw) i).1 hi' hsu_asc
    have hlen_sw : ℓ (s i * w) < n := by omega
    have hsw_asc : ℓ (s i * w) < ℓ (s i * (s i * w)) := simple_mul_lt_of_not cs hi'
    by_cases hu_sw : BruhatLE cs u (s i * w)
    · have hne' : u ≠ s i * w := by
        rintro rfl
        rw [cs.simple_mul_simple_cancel_left] at hu
        omega
      obtain ⟨z, h1, h2, h3⟩ := ih _ hlen_sw u (s i * w) rfl hu_sw hne'
      exact ⟨z, h1, h2.trans (simple_mul_le_of_desc cs hi'), h3⟩
    · have hne' : s i * u ≠ s i * w := by
        intro e; exact hne (mul_left_cancel e)
      obtain ⟨z', h1, h2, h3⟩ := ih _ hlen_sw (s i * u) (s i * w) rfl hsusw hne'
      rcases cs.length_simple_mul z' i with hz | hz
      · refine ⟨s i * z', ?_, ?_, by omega⟩
        · have := (lift_mono cs h1 i).2 (by omega) hsu_asc
          rwa [cs.simple_mul_simple_cancel_left] at this
        · have := (lift_mono cs h2 i).2 hsw_asc (by omega)
          rwa [cs.simple_mul_simple_cancel_left] at this
      · exfalso
        obtain ⟨h4, -⟩ := (lift_mono cs h1 i).1 (by omega) hsu_asc
        rw [cs.simple_mul_simple_cancel_left] at h4
        exact hu_sw (h4.trans h2)

/-- In the frozen order, `x < y` with `ℓ y = ℓ x + 1` leaves nothing strictly between. -/
theorem eq_of_between {x z y : W} (h1 : BruhatLE cs x z) (h2 : BruhatLE cs z y)
    (hl : ℓ y = ℓ x + 1) : z = x ∨ z = y := by
  by_cases hzx : z = x
  · exact Or.inl hzx
  by_cases hzy : z = y
  · exact Or.inr hzy
  exfalso
  have a := length_lt_of_bruhatLE_ne cs h1 (Ne.symm hzx)
  have b := length_lt_of_bruhatLE_ne cs h2 hzy
  omega

end Chain

section Rank

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}
variable {B' : Type*} {W' : Type*} [Group W'] {M' : CoxeterMatrix B'}

/-- An order isomorphism of frozen Bruhat intervals preserves length differences. -/
theorem iso_length_diff (cs : CoxeterSystem M W) (cs' : CoxeterSystem M' W') {u b : W} {u' b' : W'}
    (ι : Interval cs u b ≃o Interval cs' u' b') (n : ℕ) :
    ∀ x y : Interval cs u b, x ≤ y → cs.length y.val - cs.length x.val = n →
      (cs'.length (ι y).val : ℤ) - cs'.length (ι x).val =
        (cs.length y.val : ℤ) - cs.length x.val := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y hxy hn
  by_cases hxy' : x = y
  · subst hxy'; simp
  have hxyv : x.val ≠ y.val := fun e => hxy' (Subtype.ext e)
  have hle : BruhatLE cs x.val y.val := hxy
  obtain ⟨z, hxz, hzy, hzl⟩ := chain_up cs _ x.val y.val rfl hle hxyv
  let zi : Interval cs u b := ⟨z, x.2.1.trans hxz, hzy.trans y.2.2⟩
  have hxzi : x ≤ zi := hxz
  have hzyi : zi ≤ y := hzy
  -- the image of the cover `x ⋖ z` is a cover, hence of length one
  have hcov : cs'.length (ι zi).val = cs'.length (ι x).val + 1 := by
    have hle' : BruhatLE cs' (ι x).val (ι zi).val := ι.monotone hxzi
    have hne' : (ι x).val ≠ (ι zi).val := by
      intro e
      have := ι.injective (Subtype.ext e)
      have : x.val = z := congrArg Subtype.val this
      rw [this] at hzl; omega
    obtain ⟨z'', h1, h2, h3⟩ := chain_up cs' _ _ _ rfl hle' hne'
    let zi'' : Interval cs' u' b' := ⟨z'', (ι x).2.1.trans h1, h2.trans (ι zi).2.2⟩
    have hb1 : ι.symm zi'' ≥ x := by
      have : ι x ≤ zi'' := h1
      simpa using ι.symm.monotone this
    have hb2 : ι.symm zi'' ≤ zi := by
      have : zi'' ≤ ι zi := h2
      simpa using ι.symm.monotone this
    rcases eq_of_between cs (x := x.val) (z := (ι.symm zi'').val) (y := z) hb1 hb2 hzl with e | e
    · exfalso
      have : ι.symm zi'' = x := Subtype.ext e
      have : zi'' = ι x := by rw [← this]; simp
      have : z'' = (ι x).val := congrArg Subtype.val this
      rw [this] at h3; omega
    · have : ι.symm zi'' = zi := Subtype.ext e
      have : zi'' = ι zi := by rw [← this]; simp
      have : z'' = (ι zi).val := congrArg Subtype.val this
      rw [← this]; exact h3
  have hlen_zy : cs.length y.val - cs.length z < n := by
    have := length_le_of_bruhatLE cs hzy
    have := length_lt_of_bruhatLE_ne cs hle hxyv
    omega
  have := ih _ hlen_zy zi y hzyi rfl
  have hzl' : (cs.length z : ℤ) = cs.length x.val + 1 := by exact_mod_cast hzl
  have hcov' : (cs'.length (ι zi).val : ℤ) = cs'.length (ι x).val + 1 := by exact_mod_cast hcov
  simp only [zi] at this hcov'
  linarith

end Rank

/-- **`RankInvariance` holds.** -/
theorem rankInvariance.{a1, a2, a3, a4} : RankInvariance.{a1, a2, a3, a4} := by
  intro B W _ M B' W' _ M' cs cs' u b u' b' hub ι
  let bot : Interval cs u b := ⟨u, Relation.ReflTransGen.refl, hub⟩
  let top : Interval cs u b := ⟨b, hub, Relation.ReflTransGen.refl⟩
  have hbt : bot ≤ top := hub
  have key := iso_length_diff cs cs' ι _ bot top hbt rfl
  -- `ι bot` is `u'` and `ι top` is `b'`
  have hu'b' : BruhatLE cs' u' b' := (ι bot).2.1.trans (ι bot).2.2
  let bot' : Interval cs' u' b' := ⟨u', Relation.ReflTransGen.refl, hu'b'⟩
  let top' : Interval cs' u' b' := ⟨b', hu'b', Relation.ReflTransGen.refl⟩
  have hbot : (ι bot).val = u' := by
    have h1 : ι bot ≤ bot' := by
      have : bot ≤ ι.symm bot' := (ι.symm bot').2.1
      simpa using ι.monotone this
    have h2 : bot' ≤ ι bot := (ι bot).2.1
    exact congrArg Subtype.val (le_antisymm (α := Interval cs' u' b') h1 h2)
  have htop : (ι top).val = b' := by
    have h1 : top' ≤ ι top := by
      have : ι.symm top' ≤ top := (ι.symm top').2.2
      simpa using ι.monotone this
    have h2 : ι top ≤ top' := (ι top).2.2
    exact congrArg Subtype.val (le_antisymm (α := Interval cs' u' b') h2 h1)
  rw [hbot, htop] at key
  have l1 := length_le_of_bruhatLE cs hub
  have l2 := length_le_of_bruhatLE cs' hu'b'
  unfold rankDifference
  simp only [bot, top] at key
  omega

/-- Reader A's corollary (every subinterval, P and R), with no named Prop. -/
theorem closure_A_cor_outright.{a1, a2, a3, a4} :
    type_of% @ReaderA.reading_cor_all_subintervals.{a1, a2, a3, a4} :=
  closure_A_cor rankInvariance

/-- Reader B's corollary (every subinterval, P and R), with no named Prop. -/
theorem closure_B_cor_outright.{a1, a2, a3, a4} :
    type_of% @ReaderB.readingCorollaryAllSubintervals.{a1, a2, a3, a4} :=
  closure_B_cor_of_rank rankInvariance

/-- Reader C's corollary (every subinterval, P and R), with no named Prop. -/
theorem closure_C_cor_outright : type_of% @ReaderC.reading_cor_all_subintervals :=
  closure_C_cor rankInvariance

end KLClosure

#print axioms KLClosure.chain_up
#print axioms KLClosure.rankInvariance
#print axioms KLClosure.closure_A_cor_outright
#print axioms KLClosure.closure_B_cor_outright
#print axioms KLClosure.closure_C_cor_outright
