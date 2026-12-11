import Rev4.Tau
import Rev4.Compose
import QL.Consistency.Turing.Basic

/-! # X2: an `FP` function of a bit string is `PolyTimeStr` (run 2026-12-11T1828Z)

`QL.fp_iff_turing` gives a polynomial-time `TM2` machine `g` with `true :: bitsOf (F s) <+: g (bitsOf s)`. We compose
(`TM2Compose.Poly'.compPoly`) an encoder `s ↦ bitsOf s` before `g` and a decoder after it that reads
`true :: bitsOf l ++ junk` and returns `l`. Both are finite-state transducers, compiled to polynomial-time `TM2`
machines by run 1228Z's `Rev4.TauM.transducer`; Anthropic's code of a bit list is `Rev4.TauM.code`
(`prefixCode_enc_list`). -/

namespace C3

open Rev4 Rev4.TauM

namespace FPStrM

/-! ## The encoder `s ↦ bitsOf s` -/

/-- The encoder's transition: one state, a bit `b` is written as `true :: bitCode b`. -/
def δe : Unit → Bool → Unit × List Bool := fun _ b => ((), true :: bitCode b)

/-- The encoder writes `false` at the end. -/
def fine : Unit → List Bool := fun _ => [false]

theorem runT_enc : ∀ l : List Bool, runT δe fine () l = code l
  | [] => rfl
  | b :: l => by simp [runT, δe, code, runT_enc l]

theorem bitsOf_list (l : List Bool) : QL.bitsOf l = code l := by
  show (QL.enc l).prefixCode = code l
  exact prefixCode_enc_list l

/-- The encoder. -/
def encS (s : List Bool) : List Bool := runT δe fine () s

theorem encS_eq (s : List Bool) : encS s = QL.bitsOf s := by
  rw [encS, runT_enc, bitsOf_list]

theorem encS_poly :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) encS) :=
  ⟨transducer δe fine () 4 (fun _ b => by cases b <;> simp [δe, bitCode]) (fun _ => by simp [fine])⟩

/-! ## The decoder of `true :: bitsOf l ++ junk` -/

/-- States of the decoder. -/
inductive DQ
  | lead | r0 | rb | rk2 | rk1 | junk
  deriving DecidableEq

instance : Fintype DQ :=
  ⟨{.lead, .r0, .rb, .rk2, .rk1, .junk}, fun x => by cases x <;> simp⟩

/-- The decoder's transition: lead `true`, then the bit trees of the list until its final `false`. -/
def δd : DQ → Bool → DQ × List Bool
  | .lead, true => (.r0, [])
  | .lead, false => (.junk, [])
  | .r0, false => (.junk, [])
  | .r0, true => (.rb, [])
  | .rb, false => (.r0, [false])
  | .rb, true => (.rk2, [true])
  | .rk2, _ => (.rk1, [])
  | .rk1, _ => (.r0, [])
  | .junk, _ => (.junk, [])

/-- Nothing is written at the end of the input. -/
def find : DQ → List Bool := fun _ => []

theorem run_junk : ∀ w : List Bool, runT δd find .junk w = []
  | [] => rfl
  | b :: w => by cases b <;> simp [runT, δd, run_junk w]

theorem run_r (r rest : List Bool) : runT δd find .r0 (code r ++ rest) = r := by
  induction r with
  | nil => simp [code, runT, δd, run_junk]
  | cons b r ih => cases b <;> simp [code, bitCode, runT, δd, ih]

/-- The decoder. -/
def decS (w : List Bool) : List Bool := runT δd find .lead w

theorem decS_spec (l junk : List Bool) : decS (true :: QL.bitsOf l ++ junk) = l := by
  rw [bitsOf_list]
  simp only [decS, List.cons_append, runT, δd, run_r, List.nil_append]

theorem decS_poly :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) decS) :=
  ⟨transducer δd find DQ.lead 1 (fun q b => by cases q <;> cases b <;> simp [δd]) (fun _ => by simp [find])⟩

end FPStrM

open FPStrM

open QL in
/-- X2. -/
theorem polyTimeStr_of_fp (F : List Bool → List Bool) (h : FP (fun s : List Bool => s) F) :
    Crypto.Complexity.TM2.PolyTimeStr F := by
  obtain ⟨g, ⟨M⟩, hg⟩ := QL.fp_iff_turing.1 h
  obtain ⟨Me⟩ := encS_poly
  obtain ⟨Md⟩ := decS_poly
  have e : F = decS ∘ g ∘ encS := by
    funext s
    obtain ⟨junk, hj⟩ := hg s
    show F s = decS (g (encS s))
    rw [encS_eq, ← hj, decS_spec]
  rw [e]
  exact ⟨TM2Compose.Poly'.compPoly (TM2Compose.Poly'.compPoly Me M) Md⟩

end C3

#print axioms C3.polyTimeStr_of_fp
