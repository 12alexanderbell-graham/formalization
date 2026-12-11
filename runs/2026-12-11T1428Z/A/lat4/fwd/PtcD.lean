import Fwd4.PtcC
import Rev4.Tau

/-! W4 (run 2026-12-11T1428Z), part D: the clocked simulator as a polynomial-time `TM2` function, its output on a
run that halts, and the finite-state translators from the work tape (reader A's `encNat` / `encRat`) to
`true :: QL.bitsOf v`. -/

namespace Fwd4.PtcS

open Rev4 ReaderLat4A StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Sim

variable (M : POTM)

/-- The string function of the clocked simulator. -/
noncomputable def simW (w : List Bool) : List Bool := Classical.choose (main_runs M w)

theorem simW_poly :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) (simW M)) := by
  have := M.fintypeQ
  refine ⟨StackMachine.computable (spec M) .p0 .inp .out (simW M)
    (Polynomial.C 1000 * Polynomial.X + Polynomial.C 1000) fun w => ?_⟩
  obtain ⟨t, ht, h⟩ := (Classical.choose_spec (main_runs M w)).1
  refine ⟨t, ?_, h⟩
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact ht

theorem simW_spec (w : List Bool) (c' : Cfg M)
    (h : crun M (splitSD w).1 (splitSD w).2 (initCfg M) = some c') :
    ∃ C : List Sym, (∀ i, (C[i]?).getD none = readT c'.work i) ∧ simW M w = (encL C.reverse).reverse :=
  (Classical.choose_spec (main_runs M w)).2 c' h

theorem crun_ok (x y : List Bool) : ∀ (N : ℕ) (c : Cfg M) (r : List Bool), outputsWithin M x y N c →
    N ≤ r.length → ∃ c', crun M x r c = some c' ∧ tapeContent c'.work = y
  | 0, c, r, h, _ => by
    rcases hk : M.kind c.q with _ | _ | _ | _ | _ <;> simp only [outputsWithin, hk] at h
    · exact ⟨c, by cases r <;> simp [crun, hk], h⟩
    · exact ⟨c, by cases r <;> simp [crun, hk], h⟩
  | N + 1, c, r, h, hr => by
    obtain ⟨b, r, rfl⟩ : ∃ b r', r = b :: r' := by
      cases r with
      | nil => simp at hr
      | cons b r' => exact ⟨b, r', rfl⟩
    simp only [List.length_cons] at hr
    rcases hk : M.kind c.q with _ | _ | _ | _ | _ <;> simp only [outputsWithin, hk] at h
    · obtain ⟨c', h1, h2⟩ := crun_ok x y N _ r h (by omega)
      exact ⟨c', by simp [crun, hk, h1], h2⟩
    · obtain ⟨c', h1, h2⟩ := crun_ok x y N _ r (h false) (by omega)
      exact ⟨c', by simp [crun, hk, h1], h2⟩
    · obtain ⟨c', h1, h2⟩ := crun_ok x y N _ r (h false) (by omega)
      exact ⟨c', by simp [crun, hk, h1], h2⟩
    · exact ⟨c, by simp [crun, hk], h⟩
    · exact ⟨c, by simp [crun, hk], h⟩

end Sim

/-! ## Tape contents -/

/-- The bits written on a list of cells, up to the first blank (`tapeContent`). -/
def content (l : List Sym) : List Bool := (l.takeWhile (·.isSome)).filterMap id

@[simp] theorem content_nil : content [] = [] := rfl
@[simp] theorem content_none (l : List Sym) : content (none :: l) = [] := by simp [content]
@[simp] theorem content_some (b : Bool) (l : List Sym) : content (some b :: l) = b :: content l := by
  simp [content]

theorem content_congr : ∀ l1 l2 : List Sym, (∀ i : ℕ, (l1[i]?).getD none = (l2[i]?).getD none) →
    content l1 = content l2
  | [], [], _ => rfl
  | [], d :: l2, h => by
    have h0 := h 0
    cases d with
    | none => simp
    | some b => simp at h0
  | c :: l1, [], h => by
    have h0 := h 0
    cases c with
    | none => simp
    | some b => simp at h0
  | c :: l1, d :: l2, h => by
    have h0 : c = d := by simpa using h 0
    subst h0
    have h' : ∀ i : ℕ, (l1[i]?).getD none = (l2[i]?).getD none := fun i => by simpa using h (i + 1)
    cases c with
    | none => simp
    | some b => simp [content_congr l1 l2 h']

theorem raw_eq (C : List Sym) : (encL C.reverse).reverse = C.flatMap fun c => [c.getD false, c.isSome] := by
  induction C with
  | nil => rfl
  | cons c C ih => simp [encL_append, ih, enc]

/-! ## The translators -/

/-- States of the translator of reader A's self-delimited blocks into Anthropic's prefix code. -/
inductive CQ
  | n0 | a0 | a1 | m0 (blk : Bool) | m1 (blk : Bool) | sk | j
  deriving DecidableEq, Fintype

open TauM in
def δc : CQ → Bool → CQ × List Bool
  | .n0, true => (.m1 true, [true])
  | .n0, false => (.j, [true, false])
  | .a0, true => (.a1, [])
  | .a0, false => (.j, [])
  | .a1, s => (.m0 false, [true, true, true] ++ bitCode s)
  | .m0 blk, true => (.m1 blk, [])
  | .m0 false, false => (.sk, [false])
  | .m0 true, false => (.j, [false])
  | .m1 blk, b => (.m0 blk, true :: bitCode b)
  | .sk, _ => (.m0 true, [])
  | .j, _ => (.j, [])

def finc : CQ → List Bool := fun _ => []

theorem run_j : ∀ w : List Bool, TauM.runT δc finc .j w = []
  | [] => rfl
  | b :: w => by cases b <;> simp [δc, run_j w]

theorem run_m0 (blk : Bool) (l rest : List Bool) :
    TauM.runT δc finc (.m0 blk) (l.flatMap (fun b => [true, b]) ++ false :: false :: rest) =
      TauM.code l ++ (if blk then [] else TauM.runT δc finc (.m0 true) rest) := by
  induction l with
  | nil => cases blk <;> simp [δc, TauM.code, run_j]
  | cons b l ih => simp [δc, TauM.code, ih]

theorem bitsOf_nat (v : ℕ) : QL.bitsOf v = TauM.code v.bits := TauM.prefixCode_enc_list v.bits

theorem bitsOf_rat (r : ℚ) : QL.bitsOf r = true :: (true :: (TauM.bitCode (decide (r.num < 0)) ++
    TauM.code r.num.natAbs.bits) ++ TauM.code r.den.bits) := by
  show true :: ((QL.enc r.num).prefixCode ++ (QL.enc r.den).prefixCode) = _
  rw [show (QL.enc r.den).prefixCode = TauM.code r.den.bits from TauM.prefixCode_enc_list _]
  show true :: (true :: ((QL.BinaryTree.bit (decide (r.num < 0))).prefixCode ++
    (QL.enc r.num.natAbs.bits).prefixCode) ++ _) = _
  rw [TauM.prefixCode_enc_list]
  cases decide (r.num < 0) <;> rfl

theorem run_nat (v : ℕ) : TauM.runT δc finc .n0 (encNat v) = true :: QL.bitsOf v := by
  rw [bitsOf_nat]
  unfold encNat selfDelim
  rcases v.bits with _ | ⟨b, l⟩
  · simp [δc, TauM.code, run_j, finc]
  · have := run_m0 true l []
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    simp [δc, TauM.code, this]

theorem run_rat (r : ℚ) : TauM.runT δc finc .a0 (encRat r) = true :: QL.bitsOf r := by
  rw [bitsOf_rat]
  unfold encRat encInt encNat selfDelim
  have h1 := run_m0 false r.num.natAbs.bits (r.den.bits.flatMap (fun b => [true, b]) ++ [false, false])
  have h2 := run_m0 true r.den.bits []
  simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at h1 h2 ⊢
  simp [δc, h1, h2]

/-- The translator lifted to the cells written by the simulator (value bit, then `isSome` bit, per cell). -/
def δL : Option (CQ × Option Bool) → Bool → Option (CQ × Option Bool) × List Bool
  | some (q, none), v => (some (q, some v), [])
  | some (q, some v), true => (some ((δc q v).1, none), (δc q v).2)
  | some (_, some _), false => (none, [])
  | none, _ => (none, [])

def finL : Option (CQ × Option Bool) → List Bool := fun _ => []

theorem runL_none : ∀ w : List Bool, TauM.runT δL finL none w = []
  | [] => rfl
  | b :: w => by simp [δL, runL_none w]

theorem lift_run : ∀ (C : List Sym) (q : CQ),
    TauM.runT δL finL (some (q, none)) (C.flatMap fun c => [c.getD false, c.isSome]) =
      TauM.runT δc finc q (content C)
  | [], q => rfl
  | none :: C, q => by simp [δL, runL_none, finc]
  | some b :: C, q => by simp [δL, lift_run C]

theorem δc_len : ∀ q b, (δc q b).2.length ≤ 6 := by decide

theorem out_poly (q : CQ) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (TauM.runT δL finL (some (q, none)))) :=
  ⟨TauM.transducer δL finL (some (q, none)) 6
    (fun s b => by
      rcases s with _ | ⟨q, _ | v⟩
      · simp [δL]
      · simp [δL]
      · cases b
        · simp [δL]
        · exact δc_len q v)
    (fun _ => by simp [finL])⟩

end Fwd4.PtcS
