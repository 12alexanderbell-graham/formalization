import C3.CompileE
import ConsistencyDefs.Turing

/-! # X1: a polynomial-time `TM2` machine is a classical reader-A stack machine (run 2026-12-11T1828Z)

`machine_of_polyTimeStr` (statement copied verbatim from `Iface.lean`): the compiled program of
`CompileB` (`prog`), transported to reader A's `Machine` by `CompileA.transport`, halts on every input `x`
within `cP · (|x| + 2) ^ eP` steps (`CompileE.compiled_run`), with `F x` on the output stack; being
deterministic, its success probability is `1` for every `good` with `good (F x)`. -/

namespace C3

open ReaderLat3A Classical Turing

noncomputable section

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

theorem poly_bound (p : Polynomial ℕ) (n : ℕ) : p.eval n ≤ p.eval 1 * (n + 1) ^ p.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range (x := 1), Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  calc n ^ i ≤ (n + 1) ^ i := Nat.pow_le_pow_left (by omega) i
    _ ≤ (n + 1) ^ p.natDegree := Nat.pow_le_pow_right (by omega) hi'

/-- X1. -/
theorem machine_of_polyTimeStr (F : List Bool → List Bool) (hF : Crypto.Complexity.TM2.PolyTimeStr F) :
    ∃ (M : Machine) (cP eP : ℕ), IsClassical M ∧
      ∀ x : List Bool, TimeBound M none x (cP * ((x.length : ℝ) + 2) ^ eP) ∧
        ∀ good : List Bool → Prop, good (F x) → successProb M none x good = 1 := by
  obtain ⟨A⟩ := hF
  obtain ⟨M, hM, hrun⟩ := transport (prog A.tm A.inputAlphabet A.outputAlphabet) Lab.preA SI.inp SI.out
    (fun h => by cases h)
  refine ⟨M, 5 * (2 + (W A.tm + 3) + A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm)) + 4,
    A.time.natDegree + 1, hM, fun x => ?_⟩
  obtain ⟨n, hn, hh, hout⟩ := compiled_run A x
  obtain ⟨hT, hS⟩ := hrun x n hh
  refine ⟨?_, fun good hg => hS good (hout ▸ hg)⟩
  -- the polynomial bound
  set L := x.length
  set u := (L + 2) ^ (A.time.natDegree + 1)
  have hu1 : L + 2 ≤ u := by
    calc L + 2 = (L + 2) ^ 1 := (pow_one _).symm
      _ ≤ u := Nat.pow_le_pow_right (by omega) (by omega)
  have hu2 : (L + 1) ^ A.time.natDegree ≤ u :=
    calc (L + 1) ^ A.time.natDegree ≤ (L + 2) ^ A.time.natDegree := Nat.pow_le_pow_left (by omega) _
      _ ≤ u := Nat.pow_le_pow_right (by omega) (by omega)
  have hP1 : (W A.tm + 2) * L ≤ (W A.tm + 3) * u := Nat.mul_le_mul (by omega) (by omega)
  have hP2 : A.time.eval L * ((2 * W A.tm + 3) * dmax A.tm) ≤
      A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm) * u := by
    calc A.time.eval L * ((2 * W A.tm + 3) * dmax A.tm)
        ≤ (A.time.eval 1 * u) * ((2 * W A.tm + 3) * dmax A.tm) :=
          Nat.mul_le_mul_right _ ((poly_bound _ _).trans (Nat.mul_le_mul_left _ hu2))
      _ = A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm) * u := by ring
  have hN : n ≤ (5 * (2 + (W A.tm + 3) + A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm)) + 4) * u := by
    have e : (5 * (2 + (W A.tm + 3) + A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm)) + 4) * u =
        10 * u + 5 * ((W A.tm + 3) * u) + 5 * (A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm) * u) + 4 * u := by
      ring
    rw [e]
    omega
  have hR : (n : ℝ) ≤ ((5 * (2 + (W A.tm + 3) + A.time.eval 1 * ((2 * W A.tm + 3) * dmax A.tm)) + 4 : ℕ) : ℝ) *
      ((L : ℝ) + 2) ^ (A.time.natDegree + 1) := by
    have := (Nat.cast_le (α := ℝ)).2 hN
    simpa [u] using this
  intro t c hc
  exact (hT t c hc).trans hR

end

end C3

#print axioms C3.machine_of_polyTimeStr
