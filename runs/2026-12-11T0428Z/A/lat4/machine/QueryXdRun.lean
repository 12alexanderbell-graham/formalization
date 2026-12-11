import Machine4.QueryXdM

/-!
# Writer F, part 3: the parser on the strings of the samples (run 2026-12-11T0428Z)
-/

namespace Machine4
namespace QXd

open ReaderLat4A

/-! ## The parser as a function -/

/-- Read `w` from stack `k` starting at position `p`: the final position and the bits written. -/
def readG (cp : Bool) (k : Fin 5) : Pos → List Bool → Option (Pos × List Bool)
  | p, [] => some (p, [])
  | p, b :: w => if rdk cp p = k then
      match gram cp p b with
      | some (some p1, o1) => (readG cp k p1 w).map fun r => (r.1, (if cp then [b] else o1) ++ r.2)
      | _ => none
    else none

theorem readG_seq {cp : Bool} {k : Fin 5} : ∀ {w1 w2 : List Bool} {p p1 p2 : Pos} {o1 o2 : List Bool},
    readG cp k p w1 = some (p1, o1) → readG cp k p1 w2 = some (p2, o2) →
    readG cp k p (w1 ++ w2) = some (p2, o1 ++ o2)
  | [], w2, p, p1, p2, o1, o2, h1, h2 => by
    simp only [readG, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | b :: w1, w2, p, p1, p2, o1, o2, h1, h2 => by
    simp only [readG] at h1
    by_cases hk : rdk cp p = k
    · rw [if_pos hk] at h1
      rcases hg : gram cp p b with _ | ⟨_ | q1, u1⟩ <;> rw [hg] at h1
      · simp at h1
      · simp at h1
      · simp only at h1
        rcases hr : readG cp k q1 w1 with _ | ⟨q2, u2⟩ <;> rw [hr] at h1
        · simp at h1
        · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl⟩ := h1
          have := readG_seq hr h2
          simp only [List.cons_append, readG, if_pos hk, hg, this, Option.map_some, List.append_assoc]
    · rw [if_neg hk] at h1; simp at h1

theorem readG_loop {α : Type} {cp : Bool} {k : Fin 5} {p : Pos} (g h : α → List Bool) :
    ∀ L : List α, (∀ x ∈ L, readG cp k p (g x) = some (p, h x)) →
      readG cp k p (L.flatMap g) = some (p, L.flatMap h)
  | [], _ => rfl
  | x :: L, hL => by
    rw [List.flatMap_cons, List.flatMap_cons]
    exact readG_seq (hL x List.mem_cons_self) (readG_loop g h L fun y hy => hL y (List.mem_cons_of_mem _ hy))

@[simp] theorem rdk_NB (cp : Bool) (c : Ctx) : rdk cp (.NB c) = rdk cp (.NS c) := rfl
@[simp] theorem rdk_NB1 (cp : Bool) (c : Ctx) : rdk cp (.NB1 c) = rdk cp (.NS c) := rfl
@[simp] theorem rdk_NB2 (cp : Bool) (c : Ctx) : rdk cp (.NB2 c) = rdk cp (.NS c) := rfl

theorem emitIf_append (c : Ctx) (a b : List Bool) : emitIf c (a ++ b) = emitIf c a ++ emitIf c b := by
  unfold emitIf; split <;> simp

theorem readG_lcode (cp : Bool) (k : Fin 5) (c : Ctx) (hk : rdk cp (.NS c) = k) :
    ∀ l : List Bool, readG cp k (.NS c) (lcode l) = some (after c, if cp then lcode l else emitIf c (selfDelim l))
  | [] => by
    cases cp <;> simp [lcode, readG, gram, hk, selfDelim]
  | b :: l => by
    have ih := readG_lcode cp k c hk l
    have e : lcode (b :: l) = (true :: bitcode b) ++ lcode l := by simp [lcode]
    have hs : selfDelim (b :: l) = [true, b] ++ selfDelim l := by simp [selfDelim]
    rw [e, hs, emitIf_append]
    cases b
    · have h1 : readG cp k (.NS c) (true :: bitcode false) =
          some (.NS c, if cp then true :: bitcode false else emitIf c [true, false]) := by
        cases cp <;> simp [bitcode, readG, gram, hk]
      rw [readG_seq h1 ih]
      cases cp <;> simp
    · have h1 : readG cp k (.NS c) (true :: bitcode true) =
          some (.NS c, if cp then true :: bitcode true else emitIf c [true, true]) := by
        cases cp <;> simp [bitcode, readG, gram, hk]
      rw [readG_seq h1 ih]
      cases cp <;> simp

theorem readG_natcode (cp : Bool) (k : Fin 5) (c : Ctx) (hk : rdk cp (.NS c) = k) (n : ℕ) :
    readG cp k (.NS c) (natcode n) = some (after c, if cp then natcode n else emitIf c (encNat n)) :=
  readG_lcode cp k c hk n.bits

theorem readG_zcode (cp : Bool) (k : Fin 5) (s : Bool) (hk : rdk cp (.Z s) = k) (q v : ℕ) :
    readG cp k (.Z s) (zcode q v) = some (after (.v s), if cp then zcode q v else encNat v) := by
  have h1 : readG cp k (.Z s) [true] = some (.NS (.q s), if cp then [true] else []) := by
    cases cp <;> simp [readG, gram, hk]
  have h2 := readG_natcode cp k (.q s) hk q
  have h3 : readG cp k (.Z1 s) [true, false] = some (.NS (.v s), if cp then [true, false] else []) := by
    have hk' : rdk cp (.Z1 s) = k := hk
    have hk'' : rdk cp (.Z2 s) = k := hk
    cases cp <;> simp [readG, gram, hk', hk'']
  have h4 := readG_natcode cp k (.v s) hk v
  have := readG_seq h1 (readG_seq h2 (readG_seq h3 h4))
  have e : zcode q v = [true] ++ (natcode q ++ ([true, false] ++ natcode v)) := by simp [zcode]
  rw [e, this]
  cases cp <;> simp [emitIf, Ctx.isVal]

/-- The code of one entry of a row (with its list marker). -/
def cellc (q j v : ℕ) : List Bool := true :: true :: (natcode j ++ zcode q v)

theorem readG_cell (cp : Bool) (q j v : ℕ) :
    readG cp (rdk cp .CL) .CL (cellc q j v) = some (.CL, if cp then cellc q j v else encNat v) := by
  have h1 : readG cp (rdk cp .CL) .CL [true, true] = some (.NS .ci, if cp then [true, true] else []) := by
    cases cp <;> simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode cp (rdk cp .CL) .ci rfl j
  have h3 := readG_zcode cp (rdk cp .CL) false rfl q v
  have := readG_seq h1 (readG_seq h2 h3)
  rw [show cellc q j v = [true, true] ++ (natcode j ++ zcode q v) from rfl, this]
  cases cp <;> simp [emitIf, Ctx.isVal, after]

theorem readG_row {α : Type} (cp : Bool) (q i : ℕ) (jx vx : α → ℕ) (r : List α) :
    readG cp (rdk cp .CL) .RL (true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]))) =
      some (if cp then .RL else .BL, if cp then true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]))
        else r.flatMap fun x => encNat (vx x)) := by
  have h1 : readG cp (rdk cp .CL) .RL [true, true] = some (.NS .ri, if cp then [true, true] else []) := by
    cases cp <;> simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode cp (rdk cp .CL) .ri rfl i
  have h3 := readG_loop (cp := cp) (k := rdk cp .CL) (p := .CL) (fun x : α => cellc q (jx x) (vx x))
    (fun x => if cp then cellc q (jx x) (vx x) else encNat (vx x)) r (fun x _ => readG_cell cp q (jx x) (vx x))
  have h4 : readG cp (rdk cp .CL) .CL [false] = some (if cp then .RL else .BL, if cp then [false] else []) := by
    cases cp <;> simp [readG, gram, rdk, Pos.onB]
  have := readG_seq h1 (readG_seq h2 (readG_seq h3 h4))
  rw [show true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false])) =
    [true, true] ++ (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false])) from rfl, this]
  cases cp <;> simp [emitIf, Ctx.isVal]

theorem readG_b (q i v : ℕ) :
    readG false 0 .BL (true :: true :: (natcode i ++ zcode q v)) = some (.RL, encNat v) := by
  have h1 : readG false 0 .BL [true, true] = some (.NS .bi, []) := by
    simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode false 0 .bi rfl i
  have h3 := readG_zcode false 0 true rfl q v
  have := readG_seq h1 (readG_seq h2 h3)
  rw [show true :: true :: (natcode i ++ zcode q v) = [true, true] ++ (natcode i ++ zcode q v) from rfl, this]
  simp [emitIf, Ctx.isVal, after]

end QXd
end Machine4
