import Readings.ptf
import ComparatorChallenges.GotsmanLinial

/-! # Target O, family O72 (scope document 127): average sensitivity of polynomial threshold functions.
Closures of the three blind readings' Theorem 1.1 against the frozen comparator statement
`OAI.LeanBlast.GotsmanLinial.gotsmanLinialStatement` (run 2026-12-02T0028Z).

Each closure takes the frozen statement as a hypothesis and proves the reader's theorem. Bridges: the frozen cube
`Fin n → Bool` is carried to reader A's `Fin n → ℤˣ` by an equivalence and to reader C's finite set of `±1` points of
`ℝⁿ` by `cubeCoord` (injective, image the whole set); flips commute with both; the readers' sign functions differ from
the frozen `thresholdSign` exactly when the frozen one does; reader B's multilinear polynomial given by coefficients on
subsets is a Mathlib multilinear polynomial of total degree at most `d` with the same values on the cube. The
noise-sensitivity corollary has no frozen statement (`validation/EXTERNAL_O.md`, row O72). -/

open OAI.LeanBlast.GotsmanLinial

local notation "gflip" => OAI.LeanBlast.GotsmanLinial.flip

namespace TargetO.PTF

/-- Counting a predicate through an equivalence. -/
theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (q : β → Prop)
    [DecidablePred q] :
    (Finset.univ.filter q).card = (Finset.univ.filter (fun a => q (e a))).card := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr (e.subtypeEquiv (fun _ => Iff.rfl)).symm

theorem thresholdSign_ne_iff (s t : ℝ) :
    thresholdSign s ≠ thresholdSign t ↔ ((0 ≤ s) ↔ ¬ (0 ≤ t)) := by
  unfold thresholdSign
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> simp [hs, ht] <;> norm_num

/-! ## Reader A: the cube `Fin n → ℤˣ`. -/

def toUnits (b : Bool) : ℤˣ := if b then 1 else -1

def eA (n : ℕ) : (Fin n → Bool) ≃ ReaderA.Cube n where
  toFun x i := toUnits (x i)
  invFun y i := decide (y i = 1)
  left_inv x := by funext i; cases h : x i <;> simp [toUnits, h]
  right_inv y := by
    funext i
    rcases Int.units_eq_one_or (y i) with h | h <;> simp [toUnits, h]

theorem evalA {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (x : Fin n → Bool) :
    ReaderA.evalCube P (eA n x) = polynomialValue P x := by
  unfold ReaderA.evalCube polynomialValue
  have : (fun i => (((eA n x i : ℤˣ) : ℤ) : ℝ)) = cubeCoord x := by
    funext i
    simp only [eA, Equiv.coe_fn_mk, cubeCoord, toUnits]
    cases x i <;> simp
  rw [this]

theorem flipA {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    ReaderA.flipAt (eA n x) i = eA n (gflip i x) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [ReaderA.flipAt, eA, Equiv.coe_fn_mk, OAI.LeanBlast.GotsmanLinial.flip,
      Function.update_self]; cases x j <;> simp [toUnits]
  · simp [ReaderA.flipAt, eA, OAI.LeanBlast.GotsmanLinial.flip, Function.update_of_ne h]

theorem sgnA_ne_iff (s t : ℝ) : ReaderA.sgn s ≠ ReaderA.sgn t ↔ ((0 ≤ s) ↔ ¬ (0 ≤ t)) := by
  unfold ReaderA.sgn
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> simp [hs, ht] <;> decide

theorem closure_A (hF : type_of% @gotsmanLinialStatement) : type_of% @ReaderA.readingMain := by
  intro n d hn hd1 hdn P hP hdeg
  have h := hF n d hn hd1 hdn P hP hdeg
  refine le_of_eq_of_le ?_ h
  unfold ReaderA.totalInfluence averageSensitivity
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [card_filter_equiv (eA n)]
  unfold sensitiveVertices polynomialThreshold
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [flipA, evalA, evalA, sgnA_ne_iff, thresholdSign_ne_iff]

/-! ## Reader B: the cube `Fin n → Bool`, polynomials as coefficients on subsets. -/

noncomputable def polyB {n : ℕ} (c : Finset (Fin n) → ℝ) : MvPolynomial (Fin n) ℝ :=
  ∑ S : Finset (Fin n), MvPolynomial.monomial (∑ i ∈ S, Finsupp.single i 1) (c S)

theorem single_sum_apply {n : ℕ} (S : Finset (Fin n)) (i : Fin n) :
    (∑ j ∈ S, Finsupp.single j 1 : Fin n →₀ ℕ) i = if i ∈ S then 1 else 0 := by
  rw [Finsupp.finset_sum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq']

theorem polyB_multilinear {n : ℕ} (c : Finset (Fin n) → ℝ) : IsMultilinear (polyB c) := by
  intro m hm i
  have hm' := MvPolynomial.support_sum hm
  obtain ⟨S, -, hS⟩ := Finset.mem_biUnion.mp hm'
  have := MvPolynomial.support_monomial_subset hS
  rw [Finset.mem_singleton] at this
  subst this
  rw [single_sum_apply]
  split_ifs <;> omega

theorem single_sum_degree {n : ℕ} (S : Finset (Fin n)) :
    ((∑ i ∈ S, Finsupp.single i 1 : Fin n →₀ ℕ).sum fun _ => id) = S.card := by
  rw [← Finsupp.sum_finset_sum_index (fun _ => rfl) (fun _ _ _ => rfl)]
  simp

theorem polyB_degree {n d : ℕ} (c : Finset (Fin n) → ℝ)
    (hc : ∀ S : Finset (Fin n), d < S.card → c S = 0) : (polyB c).totalDegree ≤ d := by
  unfold polyB
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S _ => ?_)
  by_cases h : d < S.card
  · rw [hc S h, map_zero, MvPolynomial.totalDegree_zero]; exact Nat.zero_le _
  · refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    rw [single_sum_degree]; omega

theorem polyB_eval {n : ℕ} (c : Finset (Fin n) → ℝ) (x : Fin n → Bool) :
    polynomialValue (polyB c) x = ReaderB.evalML c x := by
  unfold polynomialValue polyB ReaderB.evalML
  rw [map_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [MvPolynomial.eval_monomial]
  congr 1
  rw [← Finsupp.prod_finset_sum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.prod_single_index (by simp), pow_one]
  simp [cubeCoord, ReaderB.pm]

theorem sgnB_ne_iff (s t : ℝ) : ReaderB.sgn s ≠ ReaderB.sgn t ↔ ((0 ≤ s) ↔ ¬ (0 ≤ t)) := by
  unfold ReaderB.sgn
  by_cases hs : 0 ≤ s <;> by_cases ht : 0 ≤ t <;> simp [hs, ht]

theorem closure_B (hF : type_of% @gotsmanLinialStatement) : type_of% @ReaderB.readingMain := by
  intro n d hn hd1 hdn c hc
  have h := hF n d hn hd1 hdn (polyB c) (polyB_multilinear c) (polyB_degree c hc)
  refine le_of_eq_of_le ?_ h
  unfold ReaderB.influence averageSensitivity
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  unfold sensitiveVertices polynomialThreshold
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← polyB_eval, ← polyB_eval, sgnB_ne_iff, thresholdSign_ne_iff]
  rfl

/-! ## Reader C: the cube as the finite set of `±1` points of `ℝⁿ`. -/

theorem cubeCoord_injective (n : ℕ) : Function.Injective (cubeCoord (n := n)) := by
  intro x y h
  funext i
  have := congrFun h i
  unfold cubeCoord at this
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy] at this ⊢ <;> norm_num at this

theorem cube_eq_image (n : ℕ) : ReaderC.cube n = Finset.univ.image (cubeCoord (n := n)) := by
  ext y
  simp only [ReaderC.cube, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hy
    refine ⟨fun i => decide (y i = 1), funext fun i => ?_⟩
    rcases hy i with h | h <;> simp [cubeCoord, h]; norm_num
  · rintro ⟨x, rfl⟩ i
    unfold cubeCoord
    cases x i <;> simp

theorem flipC {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    ReaderC.flipAt (cubeCoord x) i = cubeCoord (gflip i x) := by
  funext j
  by_cases h : j = i
  · subst h; simp only [ReaderC.flipAt, cubeCoord, OAI.LeanBlast.GotsmanLinial.flip,
      Function.update_self]; cases x j <;> simp
  · simp [ReaderC.flipAt, cubeCoord, OAI.LeanBlast.GotsmanLinial.flip, Function.update_of_ne h]

theorem closure_C (hF : type_of% @gotsmanLinialStatement) : type_of% @ReaderC.reading_ptf_thm1 := by
  intro n d hn hd1 hdn p hp hdeg
  have h := hF n d hn hd1 hdn p hp hdeg
  refine le_of_eq_of_le ?_ h
  unfold ReaderC.totalInfluence averageSensitivity
  have hcard : ((ReaderC.cube n).card : ℝ) = 2 ^ n := by
    rw [cube_eq_image, Finset.card_image_of_injective _ (cubeCoord_injective n)]
    simp
  rw [hcard]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  rw [cube_eq_image, Finset.filter_image,
    Finset.card_image_of_injective _ (cubeCoord_injective n)]
  unfold sensitiveVertices polynomialThreshold polynomialValue
  congr 1
  ext x
  simp only [Function.comp, Finset.mem_filter, Finset.mem_univ, true_and, ReaderC.ptfOf, ReaderC.sgnOne,
    flipC]
  rfl

end TargetO.PTF

#print axioms TargetO.PTF.closure_A
#print axioms TargetO.PTF.closure_B
#print axioms TargetO.PTF.closure_C
