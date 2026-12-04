import Closure.DFVSBIface
import Closure.VCHPop
import Closure.UGamesBridgeCL

/-!
# O155 reader B, DFVS: the threshold checker `ChkK c` (run 2026-12-04T2028Z)

On `enc S ++ [false, false] ++ natBits k ++ rest` a five-state transducer writes one `true` per `true` of `S` and
one `false` per unary digit of `k`, and drops everything else; run 2028Z's count-and-compare machine `popCmp c`
then answers `#true ≤ c · #false`, i.e. `#true(S) ≤ c · k`.
-/

open Turing OAI OAI.DirectedFeedback StackMachines

namespace DFVSB

/-- 0: pair boundary of `S`; 1: the bit of a pair; 2: second separator bit; 3: unary `k`; 4: done. -/
def δk : Fin 5 → Bool → Fin 5 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, b => (0, if b then [true] else [])
  | 2, _ => (3, [])
  | 3, true => (3, [false])
  | 3, false => (4, [])
  | 4, _ => (4, [])

def fink : Fin 5 → List Bool := fun _ => []

theorem run_done : ∀ w : List Bool, runT δk fink 4 w = []
  | [] => rfl
  | b :: w => by cases b <;> simp [runT, δk, run_done w]

theorem run_k (rest : List Bool) : ∀ k : ℕ,
    runT δk fink 3 (natBits k ++ rest) = List.replicate k false
  | 0 => by simp [natBits, runT, δk, run_done]
  | k + 1 => by
    have := run_k rest k
    simp only [natBits, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]
      at this ⊢
    simp only [List.replicate_succ, List.cons_append, runT, δk, List.nil_append, this]

theorem run_S (k : ℕ) (rest : List Bool) : ∀ S : List Bool,
    runT δk fink 0 (TM2Keep.enc S ++ [false, false] ++ natBits k ++ rest) =
      S.filter id ++ List.replicate k false
  | [] => by
    simp only [TM2Keep.enc, List.flatMap_nil, List.nil_append, List.filter_nil]
    simp [runT, δk, run_k]
  | b :: S => by
    have ih := run_S k rest S
    simp only [TM2Keep.enc, List.flatMap_cons, List.append_assoc, List.cons_append, List.singleton_append,
      List.nil_append] at ih ⊢
    cases b <;> simp [runT, δk, ih]

theorem count_run (c : ℕ) (S : List Bool) (I : GapInstance) :
    VCHPop.hb c (runT δk fink 0 (TM2Keep.enc S ++ [false, false] ++ I.bits)) =
      decide (S.count true ≤ c * I.k) := by
  have e : TM2Keep.enc S ++ [false, false] ++ I.bits =
      TM2Keep.enc S ++ [false, false] ++ natBits I.k ++ I.graph.bits := by
    simp [GapInstance.bits]
  rw [e, run_S, VCHPop.hb]
  congr 2
  · rw [List.count_append, List.count_replicate]
    simp [List.count_eq_countP, List.countP_filter]
  · rw [List.count_append, List.count_replicate]
    simp [List.count_eq_countP, List.countP_eq_zero]

noncomputable def tk : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runT δk fink 0) :=
  transducer δk fink 0 1 (fun q b => by fin_cases q <;> cases b <;> simp [δk]) (fun q => by simp [fink])

/-- **The checker.** -/
noncomputable def chk (c : ℕ) : ChkK c where
  F u := VCHPop.hb c (runT δk fink 0 u)
  spec S I := count_run c S I
  comp := TM2Compose.Poly'.compPoly tk (VCHPop.popCmp c)
  fin := UGamesBridgeCL.compPoly_finite tk (VCHPop.popCmp c) (fun _ => by change Finite Bool; infer_instance)
    (VCHPop.popCmp_finite c)

end DFVSB

#print axioms DFVSB.chk
