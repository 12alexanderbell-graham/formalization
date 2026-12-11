import PaperDefs.P03
import Readings.Lat3A

/-! # Reader A's gate set as a frozen `QL.GateSet` (run 2026-12-11T1028Z, A5 papers 2-3, closure gap G6)

Blind reader A (`Readings.Lat3A`) fixes the gates {H, X, CNOT, Toffoli, T, T†}. `readerAGates` is that set as a
`QL.GateSet` built from the machine's matrices `Crypto.Gate.mat` (T† is the adjoint of `Crypto.Gate.t`); `mat_eq_*`
check that reader A's matrices are exactly these under "qubit `j` = bit `j` of the index"; `basic`, `inverse` are the
corresponding fields of `QL.GateSet.Standard` and `has_htc` the hypothesis of `QL.GateSet.universalOn_of_has`. -/

open Matrix

namespace GatesA

/-- Reader A's gates as the machine's gates, with a flag "adjoint". -/
def toCrypto : ReaderLat3A.Gate → Crypto.Gate × Bool
  | .H => (.h, false)
  | .X => (.x, false)
  | .CNOT => (.cnot, false)
  | .Toffoli => (.ccx, false)
  | .T => (.t, false)
  | .Tdg => (.t, true)

/-- The numbering of reader A's gates. -/
def idx : ReaderLat3A.Gate ≃ Fin 6 where
  toFun
    | .H => 0
    | .X => 1
    | .CNOT => 2
    | .Toffoli => 3
    | .T => 4
    | .Tdg => 5
  invFun
    | ⟨0, _⟩ => .H
    | ⟨1, _⟩ => .X
    | ⟨2, _⟩ => .CNOT
    | ⟨3, _⟩ => .Toffoli
    | ⟨4, _⟩ => .T
    | ⟨5, _⟩ => .Tdg
    | ⟨_ + 6, h⟩ => absurd h (by omega)
  left_inv g := by cases g <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- The bits of a bit vector, bit `i` first. -/
def bits {a : ℕ} (x : BitVec a) : Fin a → Bool := fun i => x.getLsbD i

lemma sum_bv1 (f : BitVec 1 → ℂ) : ∑ v, f v = f 0#1 + f 1#1 := by
  have : (Finset.univ : Finset (BitVec 1)) = {0#1, 1#1} := by
    ext v; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact BitVec.eq_zero_or_eq_one v
  rw [this, Finset.sum_pair (by decide)]

lemma classicalU_conjTranspose {n : ℕ} (π : BitVec n → BitVec n) (hπ : ∀ v, π (π v) = v) :
    (Crypto.classicalU π)ᴴ = Crypto.classicalU π := by
  ext u v
  simp only [conjTranspose_apply, Crypto.classicalU, Matrix.of_apply]
  by_cases h : u = π v
  · subst h; simp [hπ]
  · have h' : ¬ v = π u := fun h' => h (by rw [h', hπ])
    simp [h, h']

lemma classicalU_unitary {n : ℕ} (π : BitVec n → BitVec n) (hπ : ∀ v, π (π v) = v) :
    Crypto.classicalU π ∈ unitaryGroup (BitVec n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, classicalU_conjTranspose π hπ]
  ext u w
  simp only [mul_apply, Crypto.classicalU, Matrix.of_apply, one_apply]
  have key : ∀ v, (u = π v) ↔ (v = π u) := fun v =>
    ⟨fun h => by rw [h, hπ], fun h => by rw [h, hπ]⟩
  simp only [key, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  by_cases h : u = w
  · subst h; simp
  · have h' : ¬ π u = π w := fun h' => h (by rw [← hπ u, h', hπ])
    simp [h, h']

lemma inv_x : ∀ v : BitVec 1, v ^^^ 1#1 ^^^ 1#1 = v := by decide
lemma inv_cnot : ∀ v : BitVec 2, (fun v : BitVec 2 => if v[0] then v ^^^ 2#2 else v)
    ((fun v : BitVec 2 => if v[0] then v ^^^ 2#2 else v) v) = v := by decide
lemma inv_ccx : ∀ v : BitVec 3, (fun v : BitVec 3 => if v[0] ∧ v[1] then v ^^^ 4#3 else v)
    ((fun v : BitVec 3 => if v[0] ∧ v[1] then v ^^^ 4#3 else v) v) = v := by decide

lemma sqrt2_sq : ((Real.sqrt 2 : ℂ)) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma sqrt2_ne : ((Real.sqrt 2 : ℂ)) ≠ 0 := by
  rw [Complex.ofReal_ne_zero]; positivity

lemma h_herm : (Crypto.Gate.h.mat)ᴴ = Crypto.Gate.h.mat := by
  ext u v
  simp only [conjTranspose_apply, Crypto.Gate.mat, Matrix.of_apply]
  rcases BitVec.eq_zero_or_eq_one u with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one v with rfl | rfl <;> simp [Complex.conj_ofReal]

lemma h_unitary : Crypto.Gate.h.mat ∈ unitaryGroup (BitVec 1) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, h_herm]
  ext u w
  rw [mul_apply, sum_bv1]
  simp only [Crypto.Gate.mat, Matrix.of_apply, one_apply]
  have := sqrt2_sq; have := sqrt2_ne
  rcases BitVec.eq_zero_or_eq_one u with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one w with rfl | rfl <;> simp <;> field_simp <;> linear_combination (-1 : ℂ) * sqrt2_sq

lemma t_unitary : Crypto.Gate.t.mat ∈ unitaryGroup (BitVec 1) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  ext u w
  rw [mul_apply, sum_bv1]
  simp only [Crypto.Gate.mat, Matrix.of_apply, one_apply, conjTranspose_apply]
  have h2 := Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rcases BitVec.eq_zero_or_eq_one u with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one w with rfl | rfl <;>
    simp [Complex.ext_iff, Complex.mul_re, Complex.mul_im] <;> nlinarith


/-- Reader A's gate set as a frozen set of gates. -/
noncomputable def readerAGates : QL.GateSet where
  card := 6
  arity g := (toCrypto (idx.symm g)).1.numQubits
  mat g := if (toCrypto (idx.symm g)).2 then ((toCrypto (idx.symm g)).1.mat)ᴴ
    else (toCrypto (idx.symm g)).1.mat
  unitary g := by
    obtain ⟨g', rfl⟩ := idx.surjective g
    rw [Equiv.symm_apply_apply]
    cases g'
    · exact h_unitary
    · exact classicalU_unitary _ inv_x
    · exact classicalU_unitary _ inv_cnot
    · exact classicalU_unitary _ inv_ccx
    · exact t_unitary
    · exact Unitary.star_mem t_unitary

theorem mat_eq_H : ∀ x y : BitVec 1,
    readerAGates.mat (idx .H) x y = ReaderLat3A.gateMat .H (bits x) (bits y) := by
  intro x y
  show Crypto.Gate.h.mat x y = ReaderLat3A.matH (bits x) (bits y)
  simp only [Crypto.Gate.mat, Matrix.of_apply, ReaderLat3A.matH, Complex.ofReal_inv]
  rcases BitVec.eq_zero_or_eq_one x with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one y with rfl | rfl <;> simp [bits]

theorem mat_eq_X : ∀ x y : BitVec 1,
    readerAGates.mat (idx .X) x y = ReaderLat3A.gateMat .X (bits x) (bits y) := by
  intro x y
  show Crypto.Gate.x.mat x y = ReaderLat3A.matX (bits x) (bits y)
  simp only [Crypto.Gate.mat, Crypto.classicalU, Matrix.of_apply, ReaderLat3A.matX, ReaderLat3A.permMat]
  congr 1
  revert x y; decide

theorem mat_eq_CNOT : ∀ x y : BitVec 2,
    readerAGates.mat (idx .CNOT) x y = ReaderLat3A.gateMat .CNOT (bits x) (bits y) := by
  intro x y
  show Crypto.Gate.cnot.mat x y = ReaderLat3A.matCNOT (bits x) (bits y)
  simp only [Crypto.Gate.mat, Crypto.classicalU, Matrix.of_apply, ReaderLat3A.matCNOT, ReaderLat3A.permMat]
  congr 1
  revert x y; decide

theorem mat_eq_Toffoli : ∀ x y : BitVec 3,
    readerAGates.mat (idx .Toffoli) x y = ReaderLat3A.gateMat .Toffoli (bits x) (bits y) := by
  intro x y
  show Crypto.Gate.ccx.mat x y = ReaderLat3A.matToffoli (bits x) (bits y)
  simp only [Crypto.Gate.mat, Crypto.classicalU, Matrix.of_apply, ReaderLat3A.matToffoli,
    ReaderLat3A.permMat]
  congr 1
  revert x y; decide

lemma exp_pi4 : Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) = ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four,
    Real.sin_pi_div_four]
  apply Complex.ext <;> simp

lemma exp_mpi4 : Complex.exp (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) =
    ⟨Real.sqrt 2 / 2, -(Real.sqrt 2 / 2)⟩ := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  apply Complex.ext <;> simp

theorem mat_eq_T : ∀ x y : BitVec 1,
    readerAGates.mat (idx .T) x y = ReaderLat3A.gateMat .T (bits x) (bits y) := by
  intro x y
  show Crypto.Gate.t.mat x y = ReaderLat3A.matPhase (Real.pi / 4) (bits x) (bits y)
  simp only [Crypto.Gate.mat, Matrix.of_apply, ReaderLat3A.matPhase, exp_pi4]
  rcases BitVec.eq_zero_or_eq_one x with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one y with rfl | rfl <;> simp [bits, funext_iff]

theorem mat_eq_Tdg : ∀ x y : BitVec 1,
    readerAGates.mat (idx .Tdg) x y = ReaderLat3A.gateMat .Tdg (bits x) (bits y) := by
  intro x y
  show (Crypto.Gate.t.mat)ᴴ x y = ReaderLat3A.matPhase (-(Real.pi / 4)) (bits x) (bits y)
  simp only [conjTranspose_apply, Crypto.Gate.mat, Matrix.of_apply, ReaderLat3A.matPhase, exp_mpi4]
  rcases BitVec.eq_zero_or_eq_one x with rfl | rfl <;>
  rcases BitVec.eq_zero_or_eq_one y with rfl | rfl <;> simp [bits, funext_iff, Complex.ext_iff]

lemma arity_eq (g : ReaderLat3A.Gate) : readerAGates.arity (idx g) = g.arity := by
  cases g <;> rfl

/-- Reader A's matrices are the frozen ones, bit `j` of an index being qubit `j`. -/
theorem mat_eq (g : ReaderLat3A.Gate) (x y : BitVec (ReaderLat3A.Gate.arity g)) :
    readerAGates.mat (idx g) (x.cast (arity_eq g).symm) (y.cast (arity_eq g).symm) =
      ReaderLat3A.gateMat g (bits x) (bits y) := by
  cases g
  · exact mat_eq_H x y
  · exact mat_eq_X x y
  · exact mat_eq_CNOT x y
  · exact mat_eq_Toffoli x y
  · exact mat_eq_T x y
  · exact mat_eq_Tdg x y

lemma has_idx {k : ℕ} (g : ReaderLat3A.Gate) (U : Matrix (BitVec k) (BitVec k) ℂ)
    (e : readerAGates.arity (idx g) = k)
    (h : ∀ x y, readerAGates.mat (idx g) x y = U (x.cast e) (y.cast e)) : readerAGates.Has U :=
  ⟨idx g, e, h⟩

theorem basic : ∀ g ∈ [Crypto.Gate.h, .x, .cnot, .ccx], readerAGates.Has g.mat := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact has_idx .H _ rfl fun x y => rfl
  · exact has_idx .X _ rfl fun x y => rfl
  · exact has_idx .CNOT _ rfl fun x y => rfl
  · exact has_idx .Toffoli _ rfl fun x y => rfl

theorem inverse : ∀ g, readerAGates.Has (readerAGates.mat g)ᴴ := by
  intro g
  obtain ⟨g', rfl⟩ := idx.surjective g
  cases g'
  · refine has_idx .H _ rfl fun x y => ?_
    show Crypto.Gate.h.mat x y = (Crypto.Gate.h.mat)ᴴ x y
    rw [h_herm]
  · refine has_idx .X _ rfl fun x y => ?_
    show Crypto.Gate.x.mat x y = (Crypto.Gate.x.mat)ᴴ x y
    rw [Crypto.Gate.mat, classicalU_conjTranspose _ inv_x]
  · refine has_idx .CNOT _ rfl fun x y => ?_
    show Crypto.Gate.cnot.mat x y = (Crypto.Gate.cnot.mat)ᴴ x y
    rw [Crypto.Gate.mat, classicalU_conjTranspose _ inv_cnot]
  · refine has_idx .Toffoli _ rfl fun x y => ?_
    show Crypto.Gate.ccx.mat x y = (Crypto.Gate.ccx.mat)ᴴ x y
    rw [Crypto.Gate.mat, classicalU_conjTranspose _ inv_ccx]
  · refine has_idx .Tdg _ rfl fun x y => ?_
    rfl
  · refine has_idx .T _ rfl fun x y => ?_
    show Crypto.Gate.t.mat x y = ((Crypto.Gate.t.mat)ᴴ)ᴴ x y
    rw [conjTranspose_conjTranspose]

theorem has_htc : ∀ g ∈ [Crypto.Gate.h, .t, .cnot], readerAGates.Has g.mat := by
  intro g hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact has_idx .H _ rfl fun x y => rfl
  · exact has_idx .T _ rfl fun x y => rfl
  · exact has_idx .CNOT _ rfl fun x y => rfl

end GatesA

#print axioms GatesA.readerAGates
#print axioms GatesA.mat_eq_H
#print axioms GatesA.mat_eq_X
#print axioms GatesA.mat_eq_CNOT
#print axioms GatesA.mat_eq_Toffoli
#print axioms GatesA.mat_eq_T
#print axioms GatesA.mat_eq_Tdg
#print axioms GatesA.mat_eq
#print axioms GatesA.basic
#print axioms GatesA.inverse
#print axioms GatesA.has_htc
