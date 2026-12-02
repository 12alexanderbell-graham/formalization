import Readings.matrixremoval
import ComparatorChallenges.MatrixRemoval

/- Pin fix (run 2026-12-02T1228Z) of runs/2026-12-02T0828Z/O/matrixremoval/closure/Closure.lean. The replay builds
closures with the outside project's lean options, and OpenAI's lakefile sets `autoImplicit := false`; the original
`fin2_eq` used `n` as an auto-bound implicit ("Unknown identifier `n`" at 119:37), so `closure_A` fell to sorryAx.
Only change: `fin2_eq` binds `{n : ℕ}` explicitly, and `set_option autoImplicit false` below makes local checks
(compile_closure.sh) match the replay. Statements and all other proofs are unchanged. -/
set_option autoImplicit false

/-! # Target O, family O99 (scope document 190): "no polynomial removal bound for this H" of readers A, B, C closed
against the frozen statement `OAI.Problem348.no_polynomial_removal_bound` (run 2026-12-02T0828Z).

Links.
* **The pattern.** Every reader's 66 × 66 pattern (A: `Fin 2` entries, block matrix reindexed by `finSumFinEquiv`;
  B: 1-based `H1`; C: 0-based case split) is the frozen `fixedH`, entry by entry (`decide`, 4356 entries).
* **Copies.** The frozen count (pairs of `StrictMono` subtypes) is the readers' count of pairs of strictly
  increasing maps (an explicit bijection); `Set.ncard` (reader C) and `Nat.card` (readers A, B) of the same set.
* **Distance.** Only one inequality is needed: the frozen `fixedMinEdits A` (a `min'` over all matrices `B` of
  `hamming A B` for `H`-free `B` and `n² + 1` otherwise) is at most `hamming A B` for every `H`-free `B`, so the
  frozen `fixedDistance A ≥ ε` gives every reader's `dist_H(A) ≥ ε` (A: infimum in `ℝ≥0∞`; B: infimum in `ℕ∞`; C:
  `sInf` in `ℕ` of a nonempty set: the zero matrix is `H`-free).
* **The bound.** `Real.rpow ε C` is `ε ^ C`; `n ^ 132 = n ^ (2 * 66)`. -/

open OAI.Problem348

namespace TargetO.MatrixRemoval

theorem copyCount_eq {k n : ℕ} (H : BinaryMatrix k) (A : BinaryMatrix n) :
    copyCount H A = Nat.card {rc : (Fin k → Fin n) × (Fin k → Fin n) //
      StrictMono rc.1 ∧ StrictMono rc.2 ∧ ∀ i j, A (rc.1 i) (rc.2 j) = H i j} := by
  classical
  rw [copyCount, orderedCopies, ← Nat.card_eq_finsetCard]
  exact Nat.card_congr
    { toFun := fun x => ⟨(x.1.1.1, x.1.2.1), x.1.1.2, x.1.2.2, (Finset.mem_filter.1 x.2).2⟩
      invFun := fun y => ⟨(⟨y.1.1, y.2.1⟩, ⟨y.1.2, y.2.2.1⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, y.2.2.2⟩⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl }

theorem minEdits_le {n : ℕ} (A B : BinaryMatrix n) (hB : HFree fixedH B) :
    fixedMinEdits A ≤ hammingDistance A B := by
  classical
  unfold fixedMinEdits
  have := Finset.min'_le (Finset.univ.image (fun B : BinaryMatrix n =>
      if HFree fixedH B then hammingDistance A B else n * n + 1))
    (if HFree fixedH B then hammingDistance A B else n * n + 1)
    (Finset.mem_image_of_mem _ (Finset.mem_univ B))
  exact le_of_le_of_eq (by convert this) (if_pos hB)

/-- The frozen distance bound in `ℝ≥0∞`, for anything above the frozen minimum. -/
theorem frozen_ennreal {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (A : BinaryMatrix n) (h : fixedDistance A ≥ ε)
    (X : ENNReal) (hX : (fixedMinEdits A : ENNReal) ≤ X) : ENNReal.ofReal ε ≤ X / (n : ENNReal) ^ 2 := by
  have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have e : (fixedMinEdits A : ENNReal) / (n : ENNReal) ^ 2 = ENNReal.ofReal (fixedDistance A) := by
    rw [fixedDistance, ENNReal.ofReal_div_of_pos hpos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  calc ENNReal.ofReal ε ≤ ENNReal.ofReal (fixedDistance A) := ENNReal.ofReal_le_ofReal h
    _ = (fixedMinEdits A : ENNReal) / (n : ENNReal) ^ 2 := e.symm
    _ ≤ X / (n : ENNReal) ^ 2 := ENNReal.div_le_div_right hX _

/-- The frozen distance bound in `ℝ`, for anything above the frozen minimum. -/
theorem frozen_real {n : ℕ} (hn : 1 ≤ n) (ε : ℝ) (A : BinaryMatrix n) (h : fixedDistance A ≥ ε)
    (m : ℕ) (hm : fixedMinEdits A ≤ m) : ε ≤ (m : ℝ) / ((n : ℝ) * (n : ℝ)) := by
  have hpos : (0 : ℝ) < (n : ℝ) * (n : ℝ) := by positivity
  rw [fixedDistance, ← sq] at *
  exact h.trans (div_le_div_of_nonneg_right (by exact_mod_cast hm) (by positivity))

/-! ## The patterns -/

set_option maxRecDepth 100000 in
theorem B_check : ((List.finRange 66).all fun i => (List.finRange 66).all fun j =>
    ReaderB.Hpat i j == fixedH i j) = true := by
  decide +kernel

theorem B_pattern' : ∀ i j : Fin 66, (ReaderB.Hpat i j : Bool) = (fixedH i j : Bool) := by
  have := B_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at this
  exact this

theorem B_pattern : ReaderB.Hpat = fixedH := by
  funext i j; exact B_pattern' i j

set_option maxRecDepth 100000 in
theorem C_check : ((List.finRange 66).all fun i => (List.finRange 66).all fun j =>
    ReaderC.patternH i j == fixedH i j) = true := by
  decide +kernel

theorem C_pattern' : ∀ i j : Fin 66, (ReaderC.patternH i j : Bool) = (fixedH i j : Bool) := by
  have := C_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at this
  exact this

theorem C_pattern : ReaderC.patternH = fixedH := by
  funext i j; exact C_pattern' i j

/-- `Bool → Fin 2`. -/
def b2f (b : Bool) : Fin 2 := if b then 1 else 0

theorem b2f_inj {a b : Bool} : b2f a = b2f b ↔ a = b := by
  cases a <;> cases b <;> decide

set_option maxRecDepth 100000 in
theorem A_check : ((List.finRange 66).all fun i => (List.finRange 66).all fun j =>
    ReaderA.Hpat i j == b2f (fixedH i j)) = true := by
  decide +kernel

theorem A_pattern' : ∀ i j : Fin 66, (ReaderA.Hpat i j : Fin 2) = b2f (fixedH i j) := by
  have := A_check
  simp only [List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq] at this
  exact this

/-! ## Copies -/

theorem copies_bool {k n : ℕ} (H : BinaryMatrix k) (A : BinaryMatrix n) :
    (Nat.card {rc : (Fin k → Fin n) × (Fin k → Fin n) //
      StrictMono rc.1 ∧ StrictMono rc.2 ∧ ∀ i j, A (rc.1 i) (rc.2 j) = H i j}) = copyCount H A :=
  (copyCount_eq H A).symm

theorem A_copies {n : ℕ} (A : BinaryMatrix n) :
    ReaderA.copyCount ReaderA.Hpat (fun i j => b2f (A i j)) = copyCount fixedH A := by
  rw [copyCount_eq]
  unfold ReaderA.copyCount
  refine Nat.card_congr (Equiv.subtypeEquivRight fun rc => ?_)
  simp only [ReaderA.IsOrderedCopy, A_pattern', b2f_inj]

theorem fin2_eq {n : ℕ} (B' : ReaderA.BinMat n) : B' = fun i j => b2f (decide (B' i j = 1)) := by
  funext i j
  rcases Fin.exists_fin_two.1 ⟨B' i j, rfl⟩ with h | h <;> simp [h, b2f]

/-! ## Closures -/

theorem closure_A (hF : type_of% @no_polynomial_removal_bound) : type_of% @ReaderA.reading_no_poly_removal := by
  rintro ⟨c, C, hc, hC, hP⟩
  obtain ⟨n, hn, ε, hε, hε1, A, hd, hlt⟩ := hF c C hc hC
  have hdist : ENNReal.ofReal ε ≤ ReaderA.distH ReaderA.Hpat (fun i j => b2f (A i j)) := by
    unfold ReaderA.distH
    refine frozen_ennreal hn ε A hd _ (le_iInf₂ fun B' hB' => ?_)
    rw [fin2_eq B'] at hB' ⊢
    set B : BinaryMatrix n := fun i j => decide (B' i j = 1)
    have hfree : HFree fixedH B := by
      show copyCount fixedH B = 0
      rw [← A_copies]; exact hB'
    have hh : ReaderA.hamming (fun i j => b2f (A i j)) (fun i j => b2f (B i j)) = hammingDistance A B := by
      simp only [ReaderA.hamming, hammingDistance, ne_eq, b2f_inj]
    rw [hh]; exact_mod_cast minEdits_le A B hfree
  have := hP n hn ε hε hε1 _ hdist
  rw [A_copies] at this
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

theorem B_copies {n : ℕ} (A : BinaryMatrix n) : ReaderB.NH ReaderB.Hpat A = copyCount fixedH A := by
  rw [copyCount_eq, B_pattern]; rfl

theorem closure_B (hF : type_of% @no_polynomial_removal_bound) : type_of% @ReaderB.readingNoPolyRemoval := by
  rintro ⟨c, C, hc, hC, hP⟩
  obtain ⟨n, hn, ε, hε, hε1, A, hd, hlt⟩ := hF c C hc hC
  have hdist : ENNReal.ofReal ε ≤ ReaderB.distH ReaderB.Hpat A := by
    unfold ReaderB.distH
    refine frozen_ennreal hn ε A hd _ ?_
    have : ((fixedMinEdits A : ℕ) : ℕ∞) ≤ ReaderB.distCount ReaderB.Hpat A := by
      unfold ReaderB.distCount
      refine le_iInf₂ fun B hB => ?_
      have hfree : HFree fixedH (B : BinaryMatrix n) := by
        exact (B_copies (n := n) B).symm.trans hB
      exact_mod_cast minEdits_le A B hfree
    exact_mod_cast ENat.toENNReal_le.2 this
  have := hP n hn ε hε hε1 A hdist
  rw [B_copies] at this
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

theorem C_copies {n : ℕ} (A : BinaryMatrix n) : ReaderC.copiesOrd ReaderC.patternH A = copyCount fixedH A := by
  rw [copyCount_eq, C_pattern]
  unfold ReaderC.copiesOrd
  rw [← Nat.card_coe_set_eq]; rfl

theorem closure_C (hF : type_of% @no_polynomial_removal_bound) : type_of% @ReaderC.reading_consequently := by
  rintro ⟨c, C, hc, hC, hP⟩
  obtain ⟨n, hn, ε, hε, hε1, A, hd, hlt⟩ := hF c C hc hC
  have hdist : ε ≤ ReaderC.distH ReaderC.patternH A := by
    unfold ReaderC.distH
    refine frozen_real hn ε A hd _ ?_
    unfold ReaderC.minDiff
    have h0 : ReaderC.IsHFree ReaderC.patternH (fun _ _ => false : ReaderC.BinMat n) := by
      unfold ReaderC.IsHFree ReaderC.copiesOrd
      rw [Set.ncard_eq_zero]
      ext rc
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ _ h
      have := h 0 1
      rw [C_pattern'] at this
      exact absurd this (by decide)
    refine le_csInf ⟨_, ⟨_, h0, rfl⟩⟩ ?_
    rintro m ⟨B, hB, rfl⟩
    have hfree : HFree fixedH (B : BinaryMatrix n) := by
      exact (C_copies (n := n) B).symm.trans hB
    exact minEdits_le A B hfree
  have := hP n hn ε hε hε1 A hdist
  rw [C_copies] at this
  exact absurd (lt_of_lt_of_le hlt this) (lt_irrefl _)

end TargetO.MatrixRemoval

#print axioms TargetO.MatrixRemoval.closure_A
#print axioms TargetO.MatrixRemoval.closure_B
#print axioms TargetO.MatrixRemoval.closure_C
