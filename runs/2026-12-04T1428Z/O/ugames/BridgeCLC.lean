import Closure.UGamesBridgeCL
import Closure.StackMachines2

/-!
# O155 reader C: `BridgeC_cookLevin` of `ClosureOptimalMaxCut` from Cook–Levin in reader C's model

As `UGamesBridgeCL.bridgeA` (reader A) and `UGamesBridgeCLB.bridgeB` (reader B), for reader C, whose verifier
pair code is `encPair (x, c) = encNum |x| ++ x ++ c` with `encNum n = 1^k 0 b₁…b_k` (`k` big-endian binary digits
of `n`) and whose `PEqNP` is `{L | InP L} = {L | InNP L}`.

* `NP ⊆ P`: Cook–Levin in reader C's model (`UGamesNPC.cookLevin_C`, taken as the hypothesis `hCL`, exactly its
  type), `SameSAT`, then the 3SAT decider.
* `P ⊆ NP`: certificate bound `0`, so only `c = []` matters, and the verifier may be any function on the other
  pairs. It is `V (x, c) = e (x ++ c)`: a **one-counter transducer** (`StackMachines.counterTransducer`, no
  finite-state transducer can do it) strips the header `encNum |x|` (count the `k` leading ones, skip the `0` and
  `k` digits), leaving `x ++ c`; then the decider `e`. No binary arithmetic is needed: the length digits are
  skipped, never read.
-/

open Turing StackMachines

namespace UGamesBridgeCLC

/-- States: `0` counting the unary prefix, `1` skipping the binary digits, `2` copying. -/
def δh : Fin 3 → Bool → Bool → Fin 3 × List Bool × Op
  | 0, true, _ => (0, [], .inc)
  | 0, false, _ => (1, [], .keep)
  | 1, b, true => (2, [b], .keep)
  | 1, _, false => (1, [], .dec)
  | 2, b, _ => (2, [b], .keep)

def finh : Fin 3 → List Bool := fun _ => []

theorem run_copy : ∀ (n : ℕ) (r : List Bool), runC δh finh 2 n r = r
  | _, [] => rfl
  | n, b :: r => by simp [runC, δh, Op.apply, run_copy n r]

theorem run_skip0 : ∀ r : List Bool, runC δh finh 1 0 r = r
  | [] => rfl
  | b :: r => by simp [runC, δh, Op.apply, run_copy 0 r]

theorem run_skip : ∀ (l r : List Bool), runC δh finh 1 l.length (l ++ r) = r
  | [], r => run_skip0 r
  | b :: l, r => by
    have h := run_skip l r
    simp only [List.length_cons, List.cons_append, runC]
    have e : (l.length + 1 == 0) = false := by simp
    rw [e]
    simpa [δh, Op.apply] using h

theorem run_count : ∀ (k n : ℕ) (r : List Bool),
    runC δh finh 0 n (List.replicate k true ++ r) = runC δh finh 0 (n + k) r
  | 0, n, r => by simp
  | k + 1, n, r => by
    simp only [List.replicate_succ, List.cons_append, runC]
    rw [show (δh 0 true (n == 0)) = (0, [], .inc) by simp [δh]]
    simp only [List.nil_append, Op.apply]
    rw [run_count k (n + 1) r, Nat.add_right_comm, Nat.add_assoc]

/-- **The transducer strips reader C's header.** -/
theorem runh_pair (x c : List Bool) : runC δh finh 0 0 (ReaderC.encPair (x, c)) = x ++ c := by
  simp only [ReaderC.encPair, ReaderC.encNum, List.append_assoc]
  rw [run_count, Nat.zero_add]
  simp only [List.cons_append, runC]
  rw [show δh 0 false ((ReaderC.binDigits x.length).length == 0) = (1, [], .keep) by simp [δh]]
  simp only [List.nil_append, Op.apply]
  exact run_skip _ _

/-- The header stripper, in polynomial time. -/
noncomputable def strip : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (runC δh finh 0 0) :=
  counterTransducer δh finh 0 1 (fun q b z => by fin_cases q <;> cases b <;> cases z <;> simp [δh])
    (fun q => by simp [finh])

/-- **`BridgeC_cookLevin`, from Cook–Levin in reader C's model.** -/
theorem bridgeC
    (hCL : ∀ L : Set (List Bool), ReaderC.InNP L →
      ∃ (r : List Bool → List Bool)
        (c : TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) r),
        (∀ k, Finite (c.tm.Γ k)) ∧ ∀ x, x ∈ L ↔ OAI.UniqueGamesTheorem.BinaryLanguage.language (r x)) :
    ReaderC.InP {w | OAI.OptimalMaxCut.binary3SAT w} → ReaderC.PEqNP := by
  rintro ⟨d, hdL, hd, hdfin⟩
  ext L
  simp only [Set.mem_ofPred_eq]
  constructor
  · -- P ⊆ NP: bound 0, verifier `e (x ++ c)` after the header stripper
    rintro ⟨e, heL, he, hefin⟩
    refine ⟨fun p => e (p.1 ++ p.2), 0, fun x => ?_, UGamesBridgeCL.ofWordIn
      (TM2Compose.Poly'.compPoly strip he)
      (fun p => by obtain ⟨x, c⟩ := p; simp only [Function.comp]; rw [runh_pair]), ?_⟩
    · rw [← heL x]
      constructor
      · intro h; exact ⟨[], by simp, by simpa using h⟩
      · rintro ⟨c, hc, h⟩
        have : c = [] := List.eq_nil_of_length_eq_zero (by simpa using hc)
        subst this; simpa using h
    · exact UGamesBridgeCL.compPoly_finite strip he (fun _ => by change Finite Bool; infer_instance) hefin
  · -- NP ⊆ P: Cook–Levin, then the 3SAT decider
    intro hL
    obtain ⟨r, c, hcfin, hr⟩ := hCL L hL
    refine ⟨d ∘ r, fun x => ?_, TM2Compose.Poly'.compPoly c hd,
      UGamesBridgeCL.compPoly_finite c hd hcfin hdfin⟩
    rw [Function.comp, hdL, Set.mem_ofPred_eq, SameSAT.binary3SAT_iff_language]
    exact (hr x).symm

end UGamesBridgeCLC

#print axioms UGamesBridgeCLC.runh_pair
#print axioms UGamesBridgeCLC.bridgeC
