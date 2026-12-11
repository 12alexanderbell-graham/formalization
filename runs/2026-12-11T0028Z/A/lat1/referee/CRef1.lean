import Readings.Lat1C

/-! Referee check (run 2026-12-11T0028Z, auditor): reader C's `reading_thm_1_1` is provable outright, by an
"algorithm" that does no work. Reader C's model (`QAlg I O := I → PMF (Ex O)`) lets an algorithm be any function
from inputs to laws of execution records, with the step and qubit counts written into the record by hand. The
witness below returns `V⁻¹` (for `G = Vᵀ V`) in zero steps on zero qubits. So the reading says nothing about
quantum algorithms: a Translation error of the reader (flagged by the reader itself in its comment block), not a
defect of the paper or of the frozen statement. The same witness pattern applies to every claim of reader C's file
whose valid outputs exist. -/

open Matrix

namespace CRef1
open ReaderLat1C

/-- The rows of a square integer matrix, as reader C's list encoding. -/
def rowsOf {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) : List (List ℤ) :=
  List.ofFn fun i => List.ofFn fun j => U i j

lemma matOfL_rowsOf {m : ℕ} (U : Matrix (Fin m) (Fin m) ℤ) : matOfL (m := m) (rowsOf U) = U := by
  ext i j
  simp [matOfL, entryL, rowsOf, List.getD_eq_getElem?_getD]

lemma valid11_inv (x : GramIn) (V : Matrix (Fin x.m) (Fin x.m) ℤ) (hV : IsUnit V.det)
    (hG : x.G = Vᵀ * V) : Valid11 x (rowsOf V⁻¹) := by
  refine ⟨by simp [rowsOf], ?_, ?_, ?_⟩
  · intro r hr
    simp only [rowsOf, List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    simp
  · rw [matOfL_rowsOf]; exact isUnit_nonsing_inv_det V hV
  · rw [matOfL_rowsOf, hG, Matrix.transpose_nonsing_inv]
    have h1 : Vᵀ * Vᵀ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by rw [det_transpose]; exact hV)
    calc Vᵀ⁻¹ * (Vᵀ * V) * V⁻¹ = (Vᵀ⁻¹ * Vᵀ) * (V * V⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by
        rw [Matrix.nonsing_inv_mul _ (by rw [det_transpose]; exact hV),
          Matrix.mul_nonsing_inv _ hV, Matrix.one_mul]

open Classical in
/-- The witness: on a valid input, the record "output `V⁻¹`, 0 steps, 0 qubits"; otherwise "no output". -/
noncomputable def lazyAlg : QAlg GramIn (List (List ℤ)) := fun x =>
  if h : Dom11 x then PMF.pure ⟨some (rowsOf (Classical.choose h.2.2.2)⁻¹), 0, 0⟩
  else PMF.pure ⟨none, 0, 0⟩

lemma Tb_nonneg (CT : ℝ) (m β : ℕ) : 0 ≤ Tb CT m β := by
  unfold Tb; positivity

/-- Reader C's Theorem 1.1, proved with no algorithm at all. -/
theorem readerC_thm_1_1_vacuous : ∃ CT : ℝ, ∃ A : QAlg GramIn (List (List ℤ)),
    IsLasVegas A Dom11 Valid11 ∧
    ExpStepsWithin A Dom11 (fun x => Tb CT x.m x.β) ∧
    QubitsWithin A Dom11 (fun x => Tb CT x.m x.β) := by
  refine ⟨0, lazyAlg, ?_, ?_, ?_⟩
  · intro x h
    have hc := Classical.choose_spec h.2.2.2
    simp only [lazyAlg, h, ↓reduceDIte]
    refine ⟨?_, ?_⟩
    · simp [PMF.toOuterMeasure_pure_apply]
    · intro e he o ho
      rw [PMF.support_pure, Set.mem_singleton_iff] at he
      subst he
      simp only [Option.some.injEq] at ho
      subst ho
      exact valid11_inv x _ hc.1 hc.2
  · intro x h
    simp [lazyAlg, h, ↓reduceDIte, expSteps, PMF.pure_apply]
  · intro x h e he
    simp only [lazyAlg, h, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at he
    subst he
    simpa using Tb_nonneg 0 x.m x.β

/-- The reading itself, closed by the vacuous witness. -/
theorem readerC_thm_1_1_proved : type_of% @ReaderLat1C.reading_thm_1_1 := readerC_thm_1_1_vacuous

end CRef1

#print axioms CRef1.readerC_thm_1_1_proved
