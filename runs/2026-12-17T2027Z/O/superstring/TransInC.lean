import Closure.SuperstringGlueC
import Closure.StackMachines2
import Closure.TM2Transducer

/-!
# O51, reader C: the input translator `TransIn` (run 2026-12-17T2027Z)

Reader C's input code (`encStrings`: per string, per symbol `true`, then `encNat n` = `1^L 0 bits(n)` with
`L = |bits(n)|`, then `false` at the end of the string) is rewritten into OpenAI's `encodeInstance` of the
same instance with symbols `Nat.bits n` (prefix markers: `false` before each list element, `true` at the end of
each list, and each bit `b` as `false, b`). One left-to-right pass with one counter (the unary header length):
`StackMachines.counterTransducer` (run 2026-12-04T0228Z), then `TM2Transducer.ofWord`.
States: `top` (between strings), `word` (unused after the first symbol: a word's first symbol is entered from
`top`), `hdr` (reading the unary header, counting), `bits` (copying the counted bits; at zero, the next bit ends
the symbol: `true` starts the next symbol, `false` ends the string).
-/

namespace SuperstringC

open OAI.Superstring StackMachines

inductive QI | top | hdr | bits
  deriving DecidableEq

instance : Fintype QI := Fintype.ofList [.top, .hdr, .bits] (by intro x; cases x <;> simp)

/-- One step: state, input bit, counter is zero → state, output, counter operation. -/
def δI : QI → Bool → Bool → QI × List Bool × Op
  | .top, true, _ => (.hdr, [false, false], .keep)
  | .top, false, _ => (.top, [false, true], .keep)
  | .hdr, true, _ => (.hdr, [], .inc)
  | .hdr, false, _ => (.bits, [], .keep)
  | .bits, b, false => (.bits, [false, b], .dec)
  | .bits, true, true => (.hdr, [true, false], .keep)
  | .bits, false, true => (.top, [true, true], .keep)

/-- Output at the end of the input. -/
def finI : QI → List Bool
  | .top => [true]
  | _ => []

/-- Each bit as `false, b`. -/
def PE (l : List Bool) : List Bool := l.flatMap fun b => [false, b]

theorem encodeList_eq {α : Type} (enc : α → List Bool) (l : List α) :
    encodeList enc l = l.flatMap (fun a => false :: enc a) ++ [true] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [encodeList, ih]

theorem encodeSymbol_eq (s : Symbol) : encodeSymbol s = PE s ++ [true] := by
  simp [encodeSymbol, encodeList_eq, PE]

theorem run_hdr (L : ℕ) : ∀ (k : ℕ) (w : List Bool),
    runC δI finI .hdr k (List.replicate L true ++ w) = runC δI finI .hdr (k + L) w := by
  induction L with
  | zero => intro k w; simp
  | succ L ih =>
    intro k w
    rw [List.replicate_succ, List.cons_append]
    simp only [runC, δI, Op.apply, List.nil_append]
    rw [ih]
    congr 1
    omega

theorem run_bits : ∀ (l : List Bool) (m : ℕ) (rest : List Bool),
    runC δI finI .bits (m + l.length) (l ++ rest) = PE l ++ runC δI finI .bits m rest
  | [], m, rest => by simp [PE]
  | b :: l, m, rest => by
    have hz : (m + (b :: l).length == 0) = false := by simp
    simp only [List.cons_append, runC, hz, δI, Op.apply]
    have e : m + (b :: l).length - 1 = m + l.length := by
      simp only [List.length_cons]; omega
    rw [e, run_bits l m rest]
    simp [PE]

theorem run_sym (n : ℕ) (rest : List Bool) :
    runC δI finI .hdr 0 (ReaderC.encNat n ++ rest) = PE (Nat.bits n) ++ runC δI finI .bits 0 rest := by
  simp only [ReaderC.encNat, List.append_assoc, List.cons_append]
  rw [run_hdr]
  simp only [runC, δI, Op.apply, List.nil_append, Nat.zero_add]
  have := run_bits (Nat.bits n) 0 rest
  rwa [Nat.zero_add] at this

theorem run_tail : ∀ (w : List ℕ) (rest : List Bool),
    runC δI finI .bits 0 (ReaderC.encSyms w ++ false :: rest) =
      true :: (w.flatMap (fun m => false :: (PE (Nat.bits m) ++ [true]))) ++
        true :: runC δI finI .top 0 rest
  | [], rest => by simp [ReaderC.encSyms, runC, δI, Op.apply]
  | m :: w, rest => by
    simp only [ReaderC.encSyms, List.flatMap_cons, List.cons_append, List.append_assoc]
    simp only [runC, δI, Op.apply, beq_self_eq_true]
    rw [run_sym]
    have := run_tail w rest
    simp only [ReaderC.encSyms] at this
    rw [this]
    simp

theorem run_word (w : List ℕ) (rest : List Bool) :
    runC δI finI .top 0 (ReaderC.encSyms w ++ false :: rest) =
      false :: encodeWord (w.map symOf) ++ runC δI finI .top 0 rest := by
  cases w with
  | nil => simp [ReaderC.encSyms, runC, δI, Op.apply, encodeWord, encodeList]
  | cons n w =>
    simp only [ReaderC.encSyms, List.flatMap_cons, List.cons_append, List.append_assoc]
    simp only [runC, δI, Op.apply]
    rw [run_sym]
    have := run_tail w rest
    simp only [ReaderC.encSyms] at this
    rw [this]
    simp only [encodeWord, encodeList_eq, encodeSymbol_eq, symOf, List.map_cons, List.flatMap_cons]
    have hm : ∀ w : List ℕ, List.flatMap (fun m => false :: (PE (Nat.bits m) ++ [true])) w =
        List.flatMap (fun a => false :: (PE a ++ [true])) (List.map Nat.bits w) := by
      intro w; induction w <;> simp_all
    simp [hm]
    rfl

theorem run_inst : ∀ S : List (List ℕ),
    runC δI finI .top 0 (ReaderC.encStrings S) = encodeInstance (encI S)
  | [] => by simp [ReaderC.encStrings, runC, finI, encodeInstance, encodeList, encI]
  | w :: S => by
    simp only [ReaderC.encStrings, List.flatMap_cons, List.append_assoc, List.singleton_append]
    rw [run_word]
    have := run_inst S
    simp only [ReaderC.encStrings] at this
    rw [this]
    simp [encodeInstance, encodeList_eq, encI]

theorem δI_len : ∀ q b z, (δI q b z).2.1.length ≤ 2 := by
  intro q b z; cases q <;> cases b <;> cases z <;> simp [δI]

theorem finI_len : ∀ q, (finI q).length ≤ 2 := by
  intro q; cases q <;> simp [finI]

/-- **`TransIn` proved.** -/
theorem transIn : TransIn :=
  ⟨TM2Transducer.ofWord (counterTransducer δI finI .top 2 δI_len finI_len) run_inst⟩

end SuperstringC

#print axioms SuperstringC.transIn
