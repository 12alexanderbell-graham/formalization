import Closure.StackMachines3
import Closure.TM2Compose

/-!
# OpenAI's verifier pair code to a pair code with a binary length header (general tool, NP-definition bridge)

OpenAI's NP verifiers (`CookLevin.NPVerifier`, family BinPacking) read the pair `(x, w)` as
`pairBits (x, w) = 1^|x| 0 ++ x ++ w` (unary length header). `PairCode` (run 2026-12-04T0828Z) covers readers who
flag every bit of `x`. Readers who write the length of `x` in **binary**, self-delimited by its digit count in
unary, need this file:

* `lsbF (1^n 0 ++ z) = 1^k 0 ++ Nat.bits n ++ z`, `k = |Nat.bits n|` (least significant digit first;
  O105 reader B's `encNat`);
* `msbF (1^n 0 ++ z) = 1^k 0 ++ (Nat.bits n).reverse ++ z` (most significant digit first; O155 reader C's
  `encNum`).

Both are compositions of machines already proved polynomial-time (`StackMachines`, run 2026-12-04T0228Z): a
finite-state transducer turns the unary header into ticks and the rest into payload pairs; `countHeader` writes the
tick count in framed binary; a transducer marks each header bit as one tick plus one payload bit (for `msbF`,
after `blockReverse` has reversed the header in place); `unaryHeader` writes the ticks in unary in front.
`lsb_computable`, `msb_computable` : `TM2ComputableInPolyTime id id`; `lsb_code`, `msb_code`: the functions on
every unary-header word.
-/

open StackMachine StackMachines TM2Compose

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace PairCodeBin

/-! ## Pair-coded words: ticks and payload -/

/-- `n` ticks. -/
def tk : ℕ → List Bool
  | 0 => []
  | n + 1 => true :: true :: tk n

theorem ticks_tk (n : ℕ) (r : List Bool) : ticks (tk n ++ r) = n + ticks r := by
  induction n with
  | zero => simp [tk]
  | succ n ih => simp [tk, ticks, ih]; omega

theorem payload_tk (n : ℕ) (r : List Bool) : payload (tk n ++ r) = payload r := by
  induction n with
  | zero => simp [tk]
  | succ n ih => simp [tk, payload, ih]

theorem ticks_PE (x r : List Bool) : ticks (PE x ++ r) = ticks r := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [PE, ticks] using ih

theorem payload_PE (x r : List Bool) : payload (PE x ++ r) = x ++ payload r := by
  induction x with
  | nil => rfl
  | cons a x ih => simpa [PE, payload] using ih

theorem ticks_PE0 (x : List Bool) : ticks (PE x) = 0 := by simpa using ticks_PE x []
theorem payload_PE0 (x : List Bool) : payload (PE x) = x := by simpa using payload_PE x []

/-- Header bits marked as one tick plus one payload bit each. -/
def TP (bs : List Bool) : List Bool := bs.flatMap fun b => [true, true, false, b]

theorem ticks_TP (bs r : List Bool) : ticks (TP bs ++ r) = bs.length + ticks r := by
  induction bs with
  | nil => simp [TP]
  | cons b bs ih => simp [TP, ticks] at ih ⊢; rw [ih]; omega

theorem payload_TP (bs r : List Bool) : payload (TP bs ++ r) = bs ++ payload r := by
  induction bs with
  | nil => simp [TP]
  | cons b bs ih => simp [TP, payload] at ih ⊢; exact ih

/-- `uFun` on marked header bits followed by payload. -/
theorem uFun_TP (bs z : List Bool) :
    uFun (TP bs ++ PE z) = List.replicate bs.length true ++ false :: (bs ++ z) := by
  simp only [uFun, ticks_TP, ticks_PE0, payload_TP, payload_PE0, Nat.add_zero]

/-! ## Stage 1: unary header to ticks, the rest to payload pairs -/

def δU : Fin 2 → Bool → Fin 2 × List Bool
  | 0, true => (0, [true, true])
  | 0, false => (1, [])
  | 1, b => (1, [false, b])

def finU : Fin 2 → List Bool := fun _ => []

theorem bound_δU : ∀ q b, (δU q b).2.length ≤ 2 := by decide
theorem bound_finU : ∀ q, (finU q).length ≤ 2 := by decide

theorem runU_body : ∀ z : List Bool, runT δU finU 1 z = PE z
  | [] => rfl
  | b :: z => by simp [runT, δU, runU_body z, PE]

theorem runU_code (n : ℕ) (z : List Bool) :
    runT δU finU 0 (List.replicate n true ++ false :: z) = tk n ++ PE z := by
  induction n with
  | zero => simp [runT, δU, runU_body, tk]
  | succ n ih => simp [List.replicate_succ, runT, δU, tk, ih]

/-- Stages 1 and 2: the unary header becomes a framed binary count. -/
theorem stage2 (n : ℕ) (z : List Bool) :
    chFun (runT δU finU 0 (List.replicate n true ++ false :: z)) = frameL (Nat.bits n) ++ z := by
  have h1 := ticks_tk n (PE z)
  have h2 := payload_tk n (PE z)
  rw [ticks_PE0] at h1
  rw [payload_PE0] at h2
  simp only [chFun, runU_code, h1, h2, Nat.add_zero]

/-! ## Least significant digit first -/

/-- Header: 0 = expect `true` (bit follows) or `false` (end); 1 = header bit; 2 = body. -/
def δO : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, b => (0, [true, true, false, b])
  | 2, b => (2, [false, b])

def finO : Fin 3 → List Bool := fun _ => []

theorem bound_δO : ∀ q b, (δO q b).2.length ≤ 4 := by decide
theorem bound_finO : ∀ q, (finO q).length ≤ 4 := by decide

theorem runO_body : ∀ M : List Bool, runT δO finO 2 M = PE M
  | [] => rfl
  | b :: M => by simp [runT, δO, runO_body M, PE]

theorem runO_hdr : ∀ (bs M : List Bool), runT δO finO 0 (frameL bs ++ M) = TP bs ++ PE M
  | [], M => by simp [frameL, runT, δO, runO_body, TP]
  | b :: bs, M => by simp [frameL, runT, δO, runO_hdr bs M, TP]

/-- **The least-significant-first word function.** -/
def lsbF : List Bool → List Bool :=
  uFun ∘ runT δO finO 0 ∘ chFun ∘ runT δU finU 0

theorem lsb_code (n : ℕ) (z : List Bool) :
    lsbF (List.replicate n true ++ false :: z) =
      List.replicate (Nat.bits n).length true ++ false :: (Nat.bits n ++ z) := by
  simp only [lsbF, Function.comp, stage2, runO_hdr, uFun_TP]

/-- **Polynomial time.** -/
noncomputable def lsb_computable :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) lsbF :=
  Poly'.compPoly (Poly'.compPoly (Poly'.compPoly
    (transducer δU finU 0 2 bound_δU bound_finU) countHeader)
    (transducer δO finO 0 4 bound_δO bound_finO)) unaryHeader

/-! ## Most significant digit first -/

/-- Header to `blockReverse` input: 0 = expect flag; 1 = header bit; 2 = body (one block per bit). -/
def δM : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [true, true])
  | 1, b => (0, [false, b])
  | 2, b => (2, [false, b, true, true])

def finM : Fin 3 → List Bool := fun _ => []

theorem bound_δM : ∀ q b, (δM q b).2.length ≤ 4 := by decide
theorem bound_finM : ∀ q, (finM q).length ≤ 4 := by decide

/-- One block per body bit. -/
def BB (z : List Bool) : List Bool := z.flatMap fun b => [false, b, true, true]

theorem runM_body : ∀ z : List Bool, runT δM finM 2 z = BB z
  | [] => rfl
  | b :: z => by simp [runT, δM, runM_body z, BB]

theorem runM_hdr : ∀ (bs z : List Bool), runT δM finM 0 (frameL bs ++ z) = PE bs ++ [true, true] ++ BB z
  | [], z => by simp [frameL, runT, δM, runM_body, PE]
  | b :: bs, z => by simp [frameL, runT, δM, runM_hdr bs z, PE]

theorem br_BB : ∀ z : List Bool, brAux [] (BB z) = BB z
  | [] => by simp [BB, brAux, PE]
  | b :: z => by simp [BB, brAux, PE, br_BB z] at *; simpa [BB] using br_BB z

theorem br_PE : ∀ (bs acc r : List Bool), brAux acc (PE bs ++ r) = brAux (bs.reverse ++ acc) r
  | [], acc, r => by simp [PE]
  | b :: bs, acc, r => by
    simp only [PE, List.flatMap_cons, List.cons_append, List.nil_append, brAux] at *
    rw [show (b :: bs).reverse ++ acc = bs.reverse ++ (b :: acc) by simp]
    exact br_PE bs (b :: acc) r

theorem br_hdr (bs z : List Bool) :
    brF (PE bs ++ [true, true] ++ BB z) = PE bs.reverse ++ [true, true] ++ BB z := by
  simp only [brF, List.append_assoc, br_PE, List.append_nil, List.cons_append, List.nil_append, brAux,
    br_BB]

/-- After block reversal: 0 = expect flag of a header pair; 1 = header bit; 2 = second bit of the
separator; 3 = expect flag of a body pair; 4 = body bit; 5 = second bit of a block end. -/
def δH : Fin 6 → Bool → Fin 6 × List Bool
  | 0, false => (1, [])
  | 0, true => (2, [])
  | 1, d => (0, [true, true, false, d])
  | 2, _ => (3, [])
  | 3, false => (4, [])
  | 3, true => (5, [])
  | 4, b => (3, [false, b])
  | 5, _ => (3, [])

def finH : Fin 6 → List Bool := fun _ => []

theorem bound_δH : ∀ q b, (δH q b).2.length ≤ 4 := by decide
theorem bound_finH : ∀ q, (finH q).length ≤ 4 := by decide

theorem runH_body : ∀ z : List Bool, runT δH finH 3 (BB z) = PE z
  | [] => rfl
  | b :: z => by simp [BB, runT, δH, PE] at *; simpa [BB, PE] using runH_body z

theorem runH_hdr : ∀ (bs z : List Bool), runT δH finH 0 (PE bs ++ [true, true] ++ BB z) = TP bs ++ PE z
  | [], z => by simp [PE, runT, δH, runH_body, TP]
  | b :: bs, z => by simp [PE, runT, δH, TP] at *; simpa [PE, TP, List.append_assoc] using runH_hdr bs z

/-- **The most-significant-first word function.** -/
def msbF : List Bool → List Bool :=
  uFun ∘ runT δH finH 0 ∘ brF ∘ runT δM finM 0 ∘ chFun ∘ runT δU finU 0

theorem msb_code (n : ℕ) (z : List Bool) :
    msbF (List.replicate n true ++ false :: z) =
      List.replicate (Nat.bits n).length true ++ false :: ((Nat.bits n).reverse ++ z) := by
  simp only [msbF, Function.comp, stage2, runM_hdr, br_hdr, runH_hdr, uFun_TP, List.length_reverse]

/-- **Polynomial time.** -/
noncomputable def msb_computable :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) msbF :=
  Poly'.compPoly (Poly'.compPoly (Poly'.compPoly (Poly'.compPoly (Poly'.compPoly
    (transducer δU finU 0 2 bound_δU bound_finU) countHeader)
    (transducer δM finM 0 4 bound_δM bound_finM)) blockReverse)
    (transducer δH finH 0 4 bound_δH bound_finH)) unaryHeader

/-! ## Every stack alphabet is finite (OpenAI's `NPVerifier` requires it) -/

/-- Composition keeps every stack alphabet finite. -/
theorem comp_finite {α β γ : Type} {ea : α → List Bool} {eb : β → List Bool} {ec : γ → List Bool}
    {f : α → β} {g : β → γ} (hf : Turing.TM2ComputableInPolyTime ea eb f)
    (hg : Turing.TM2ComputableInPolyTime eb ec g) (h1 : ∀ k, Finite (hf.tm.Γ k))
    (h2 : ∀ k, Finite (hg.tm.Γ k)) : ∀ k, Finite ((Poly'.compPoly hf hg).tm.Γ k) := by
  intro k
  rcases k with k | k | k
  · exact h1 k
  · exact h2 k
  · exact h2 _

theorem lsb_finite : ∀ k, Finite (lsb_computable.tm.Γ k) := by
  unfold lsb_computable
  exact comp_finite _ _ (comp_finite _ _ (comp_finite _ _
    (fun _ => by change Finite Bool; infer_instance) (fun _ => by change Finite Bool; infer_instance))
    (fun _ => by change Finite Bool; infer_instance)) (fun _ => by change Finite Bool; infer_instance)

theorem msb_finite : ∀ k, Finite (msb_computable.tm.Γ k) := by
  unfold msb_computable
  exact comp_finite _ _ (comp_finite _ _ (comp_finite _ _ (comp_finite _ _ (comp_finite _ _
    (fun _ => by change Finite Bool; infer_instance) (fun _ => by change Finite Bool; infer_instance))
    (fun _ => by change Finite Bool; infer_instance)) (fun _ => by change Finite Bool; infer_instance))
    (fun _ => by change Finite Bool; infer_instance)) (fun _ => by change Finite Bool; infer_instance)

end PairCodeBin

#print axioms PairCodeBin.lsb_code
#print axioms PairCodeBin.lsb_computable
#print axioms PairCodeBin.msb_code
#print axioms PairCodeBin.msb_computable
#print axioms PairCodeBin.lsb_finite
#print axioms PairCodeBin.msb_finite
