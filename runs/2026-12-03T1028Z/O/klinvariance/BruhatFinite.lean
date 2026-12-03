import Closure.KLInvariance
import Closure.StrongExchange

/-!
# O129: `BruhatIntervalsFinite` proved; reader B's Theorem 1.1 and uniqueness closed outright

Run 2026-12-03T0228Z closed reader B's reading of Theorem 1.1 (combinatorial invariance of
Kazhdan–Lusztig polynomials) against the frozen `OAI.KLInvariance.combinatorial_invariance` modulo the
named Prop `KLClosure.BruhatIntervalsFinite` (Bruhat intervals are finite, Björner–Brenti 2.2.9),
because B's reciprocity clause ranges over finsets enumerating the interval.

This file proves it, for every Coxeter system (any index type, finite or not):

* `KLClosure.subword_of_bruhatLE` : if `x ≤ π ω` in the frozen strong Bruhat order (`BruhatLE`,
  reflexive-transitive closure of `x → t * x` with `ℓ x < ℓ (t * x)`), then `x = π ω'` for a sublist
  `ω'` of `ω` (the subword property, one direction), by the strong exchange condition for every word
  (`CoxeterSystem.exists_eraseIdx_of_length_mul_lt_left`, run 2026-12-03T1028Z,
  `runs/2026-12-03T1028Z/coxeter/StrongExchange.lean`).
* `KLClosure.bruhatIntervalsFinite` : `BruhatIntervalsFinite` holds (every element below `y` is the
  product of one of the `2 ^ ℓ(y)` sublists of a reduced word for `y`).
* `KLClosure.closure_B_main_outright`, `closure_B_unique_outright` : reader B's Theorem 1.1 and the
  uniqueness half of B's existence-and-uniqueness reading, with no named Prop.
* `KLClosure.closure_B_cor_of_rank` : B's corollary modulo `RankInvariance` only.
-/

namespace KLClosure

open OAI.KLInvariance

universe u v

section Subword

variable {B : Type u} {W : Type v} [Group W] {M : CoxeterMatrix B}

/-- Subword property (one direction): everything below `π ω` in the frozen Bruhat order is the
product of a sublist of `ω`. -/
theorem subword_of_bruhatLE (cs : CoxeterSystem M W) (ω : List B) {x y : W}
    (hy : y = cs.wordProd ω) (h : BruhatLE cs x y) :
    ∃ ω' : List B, ω'.Sublist ω ∧ x = cs.wordProd ω' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨ω, List.Sublist.refl _, hy⟩
  | @head x' a step _ ih =>
    obtain ⟨ω', hsub, ha⟩ := ih
    obtain ⟨hlt, t, ht, hat⟩ := step
    have hx : x' = t * a := by rw [hat, ← mul_assoc, ht.mul_self, one_mul]
    have hl : cs.length (t * cs.wordProd ω') < cs.length (cs.wordProd ω') := by
      rw [← ha, ← hx]; exact hlt
    obtain ⟨j, _, e⟩ := cs.exists_eraseIdx_of_length_mul_lt_left ht ω' hl
    exact ⟨ω'.eraseIdx j, (List.eraseIdx_sublist _ _).trans hsub, by rw [hx, ha, e]⟩

/-- The lower set of `y` in the frozen Bruhat order is finite. -/
theorem bruhat_lower_finite (cs : CoxeterSystem M W) (y : W) :
    Set.Finite {z : W | BruhatLE cs z y} := by
  obtain ⟨ω, -, hω⟩ := cs.exists_isReduced y
  apply Set.Finite.subset ((ω.sublists.map cs.wordProd).finite_toSet)
  intro z hz
  obtain ⟨ω', hs, rfl⟩ := subword_of_bruhatLE cs ω hω hz
  simp only [List.mem_map, List.mem_sublists]
  exact ⟨ω', hs, rfl⟩

end Subword

/-- **`BruhatIntervalsFinite` holds** (Björner–Brenti 2.2.9), for every Coxeter system. -/
theorem bruhatIntervalsFinite.{a1, a2} : BruhatIntervalsFinite.{a1, a2} := by
  intro B W _ M cs x y
  exact (bruhat_lower_finite cs y).subset (fun z hz => hz.2)

/-- Reader B's Theorem 1.1, closed against the frozen theorem with no named Prop. -/
theorem closure_B_main_outright.{a1, a2, a3, a4} :
    type_of% @ReaderB.readingTheorem1_1.{a1, a2, a3, a4} :=
  closure_B_main.{a1, a2, a3, a4} bruhatIntervalsFinite bruhatIntervalsFinite

/-- Uniqueness half of reader B's `readingKLFamily_existsUnique`, with no named Prop. -/
theorem closure_B_unique_outright.{a1, a2} {B : Type a1} {W : Type a2} [Group W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (PR PR' : (W → W → Polynomial ℤ) × (W → W → Polynomial ℤ))
    (h : ReaderB.IsKLFamily cs PR.1 PR.2) (h' : ReaderB.IsKLFamily cs PR'.1 PR'.2) : PR = PR' :=
  closure_B_unique bruhatIntervalsFinite cs PR PR' h h'

/-- Reader B's corollary (all subintervals, P and R), modulo `RankInvariance` only. -/
theorem closure_B_cor_of_rank.{a1, a2, a3, a4} (hrank : RankInvariance.{a1, a3, a2, a4}) :
    type_of% @ReaderB.readingCorollaryAllSubintervals.{a1, a2, a3, a4} :=
  closure_B_cor.{a1, a2, a3, a4} bruhatIntervalsFinite bruhatIntervalsFinite hrank

end KLClosure

#print axioms CoxeterSystem.mem_rightInvSeq_of_length_mul_lt
#print axioms CoxeterSystem.exists_eraseIdx_of_length_mul_lt_left
#print axioms KLClosure.subword_of_bruhatLE
#print axioms KLClosure.bruhatIntervalsFinite
#print axioms KLClosure.closure_B_main_outright
#print axioms KLClosure.closure_B_unique_outright
#print axioms KLClosure.closure_B_cor_of_rank
