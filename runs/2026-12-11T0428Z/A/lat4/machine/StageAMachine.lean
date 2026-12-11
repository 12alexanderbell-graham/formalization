import Machine4.StageABase

/-!
# Writer A, stage A: the `ZTM` that runs Anthropic's machine (run 2026-12-11T0428Z)

Work tapes: the `k + 3` tapes of Anthropic's machine, over `Option (Option Bool)`: `none` is a cell the `ZTM` has
never visited, `some s` a visited cell holding Anthropic's symbol `s`. Phases:
* `cin`, `bin`: copy the input onto tape 0, return the head.
* `run σ d`: one step of Anthropic's machine in the state `σ`; on tape 1 an unvisited cell is a fresh coin if `d`
  (the head reached it by a move to the right), and then the machine flips (`flp`) and writes the coin (`wrc`).
* `h0 … h3`: the verdict `true`: accept iff the string on tape 0 is `[true, false, false]`.
* `cpy`: the verdict `false`: copy the string of tape 2 onto the query tape; `ask`: the query;
  `erl`, `err`: erase tape 2 (left end, then sweep right; the query head goes back to cell 0 on the way);
  `an2 … an4`: write the answer.
-/

noncomputable section

open QL QL.Cryptography ReaderLat4A

namespace Machine4
namespace SA

inductive St (Q : Type) where
  | cin
  | bin
  | run (σ : Q ⊕ Bool) (d : Bool)
  | flp (q : Q)
  | wrc (q : Q) (b : Bool)
  | h0
  | h1
  | h2
  | h3
  | acc
  | rej
  | cpy (d : Bool)
  | ask (d : Bool)
  | erl (b d : Bool)
  | err (b d : Bool)
  | an2 (d : Bool)
  | an3 (d : Bool)
  | an4 (d : Bool)
  deriving DecidableEq, Fintype

/-- A work cell. -/
abbrev C := Option (Option Bool)

/-- Anthropic's symbol in a work cell. -/
def jn : C → Option Bool
  | none => none
  | some s => s

@[simp] theorem jn_none : jn none = none := rfl
@[simp] theorem jn_some (s : Option Bool) : jn (some s) = s := rfl

/-- Write `a` under the head and move by `m` (as `QL.Turing.step`). -/
def mv (W : ℤ → C) (a : C) (m : SignType) : ℤ → C := fun z => Function.update W 0 a (z + m)

theorem mv_self (W : ℤ → C) (m : SignType) : mv W (W 0) m = fun z => W (z + m) := by
  funext z; simp [mv]

theorem mv_zero (W : ℤ → C) (a : C) : mv W a 0 = Function.update W 0 a := by
  funext z; simp [mv]

variable {k : ℕ} {Q : Type}

def nop (r : Fin (k + 3) → C) : Fin (k + 3) → C × SignType := fun i => (r i, 0)

def one (r : Fin (k + 3) → C) (j : Fin (k + 3)) (a : C) (m : SignType) : Fin (k + 3) → C × SignType :=
  fun i => if i = j then (a, m) else (r i, 0)

/-- The transition function. -/
def dl (M : OracleTuring k Q) :
    St Q → Sym → (Fin (k + 3) → C) → Sym → St Q × Move × (Fin (k + 3) → C × SignType) × Sym × Move
  | .cin, a, r, y =>
    match a with
    | some b => (.cin, .right, one r 0 (some (some b)) 1, y, .stay)
    | none => (.bin, .stay, one r 0 (r 0) (-1), y, .stay)
  | .bin, _, r, y =>
    if r 0 = none then (.run (.inl M.start) true, .stay, one r 0 (r 0) 1, y, .stay)
    else (.bin, .stay, one r 0 (r 0) (-1), y, .stay)
  | .run (.inl q) d, _, r, y =>
    if r 1 = none ∧ d = true then (.flp q, .stay, nop r, y, .stay)
    else (.run (M.next q fun i => jn (r i)).1 (decide (((M.next q fun i => jn (r i)).2 1).2 = 1)), .stay,
      fun i => (some ((M.next q fun i => jn (r i)).2 i).1, ((M.next q fun i => jn (r i)).2 i).2), y, .stay)
  | .run (.inr true) _, _, r, y => (.h0, .stay, nop r, y, .stay)
  | .run (.inr false) d, _, r, y => (.cpy d, .stay, nop r, y, .stay)
  | .flp q, _, r, y => (.flp q, .stay, nop r, y, .stay)
  | .wrc q b, _, r, y => (.run (.inl q) true, .stay, one r 1 (some (some b)) 0, y, .stay)
  | .h0, _, r, y =>
    if jn (r 0) = some true then (.h1, .stay, one r 0 (r 0) 1, y, .stay) else (.rej, .stay, nop r, y, .stay)
  | .h1, _, r, y =>
    if jn (r 0) = some false then (.h2, .stay, one r 0 (r 0) 1, y, .stay) else (.rej, .stay, nop r, y, .stay)
  | .h2, _, r, y =>
    if jn (r 0) = some false then (.h3, .stay, one r 0 (r 0) 1, y, .stay) else (.rej, .stay, nop r, y, .stay)
  | .h3, _, r, y =>
    if jn (r 0) = none then (.acc, .stay, nop r, y, .stay) else (.rej, .stay, nop r, y, .stay)
  | .acc, _, r, y => (.acc, .stay, nop r, y, .stay)
  | .rej, _, r, y => (.rej, .stay, nop r, y, .stay)
  | .cpy d, _, r, y =>
    match jn (r 2) with
    | some b => (.cpy d, .stay, one r 2 (r 2) 1, some b, .right)
    | none => (.ask d, .stay, one r 2 (some none) 0, none, .stay)
  | .ask d, _, r, y => (.ask d, .stay, nop r, y, .stay)
  | .erl b d, _, r, y =>
    if r 2 = none then (.err b d, .stay, one r 2 (r 2) 1, y, .stay)
    else (.erl b d, .stay, one r 2 (r 2) (-1), y, .left)
  | .err b d, _, r, y =>
    if r 2 = none then
      (if b then (.an2 d, .stay, one r 2 (some (some true)) 1, y, .stay)
       else (.run (.inl M.resume) d, .stay, one r 2 (some (some false)) 0, y, .stay))
    else (.err b d, .stay, one r 2 none 1, y, .stay)
  | .an2 d, _, r, y => (.an3 d, .stay, one r 2 (some (some false)) 1, y, .stay)
  | .an3 d, _, r, y => (.an4 d, .stay, one r 2 (some (some false)) (-1), y, .stay)
  | .an4 d, _, r, y => (.run (.inl M.resume) d, .stay, one r 2 (r 2) (-1), y, .stay)

def kd : St Q → Kind
  | .flp _ => .flip
  | .ask _ => .query
  | .acc => .accept
  | .rej => .reject
  | _ => .compute

def onF : St Q → Bool → St Q
  | .flp q, b => .wrc q b
  | s, _ => s

def onA : St Q → Bool → St Q
  | .ask d, b => .erl b d
  | s, _ => s

/-- The machine. -/
abbrev zM [Fintype Q] (M : OracleTuring k Q) : ZTM (Option Bool) where
  K := k + 3
  Q := St Q
  start := .cin
  kind := kd
  delta := dl M
  onFlip := onF
  onAnswer := onA

/-- A string on a tape of the `ZTM`: visited exactly where it is. -/
def tw (l : List Bool) : ℤ → C := fun z => (Turing.tape l z).map some

theorem jn_tw (l : List Bool) (z : ℤ) : jn (tw l z) = Turing.tape l z := by
  unfold tw; cases Turing.tape l z <;> rfl

theorem mv_shift (A : ℤ → C) (p : ℤ) (a : C) (m : SignType) :
    mv (fun z => A (z + p)) a m = fun z => Function.update A p a (z + (m + p)) := by
  funext z
  simp only [mv, Function.update_apply]
  by_cases h : z + m = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]; congr 1; ring

/-- Casts of moves and naturals, then `ring`. -/
macro "zring" : tactic => `(tactic| ((try simp only [SignType.coe_one, SignType.coe_neg_one, SignType.coe_zero,
  Nat.cast_add, Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat]); ring))

theorem upd_congr {K : ℕ} (base : Fin K → ℤ → C) (j : Fin K) {f g : ℤ → C} (h : ∀ z, f z = g z) :
    Function.update base j f = Function.update base j g := by
  rw [funext h]

theorem mv_shift_self' (A : ℤ → C) (p : ℤ) (m : SignType) :
    mv (fun z => A (z + p)) (A p) m = fun z => A (z + (m + p)) := by
  rw [mv_shift]; funext z; simp

theorem upd_shift_self {K : ℕ} (base : Fin K → ℤ → C) (j : Fin K) (A : ℤ → C) (p : ℤ) (m : SignType) :
    Function.update (Function.update base j (fun z => A (z + p))) j
      (mv (Function.update base j (fun z => A (z + p)) j) (Function.update base j (fun z => A (z + p)) j 0) m) =
      Function.update base j (fun z => A (z + (m + p))) := by
  simp only [Function.update_idem, Function.update_self, zero_add, mv_shift_self']

theorem upd_shift {K : ℕ} (base : Fin K → ℤ → C) (j : Fin K) (A : ℤ → C) (p : ℤ) (a : C) (m : SignType) :
    Function.update (Function.update base j (fun z => A (z + p))) j
      (mv (Function.update base j (fun z => A (z + p)) j) a m) =
      Function.update base j (fun z => Function.update A p a (z + (m + p))) := by
  simp only [Function.update_idem, Function.update_self, mv_shift]

theorem mv_shift_self (A : ℤ → C) (p : ℤ) (m : SignType) :
    mv (fun z => A (z + p)) (A (0 + p)) m = fun z => A (z + (m + p)) := by
  rw [mv_shift]; funext z; simp

section Steps

variable [Fintype Q] (M : OracleTuring k Q) (x : List Bool)

theorem kind_zM (s : St Q) : (zM M).kind s = kd s := rfl

theorem stepC {c : (zM M).Cfg} {q' : St Q} {mi : Move} {w : Fin (k + 3) → C × SignType} {y' : Sym}
    {mq : Move}
    (h : dl M c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) = (q', mi, w, y', mq)) :
    (zM M).stepCompute x c = ⟨q', mi.apply c.inHead,
      fun i z => Function.update (c.work i) 0 (w i).1 (z + (w i).2), writeT c.qry c.qryHead y',
      mq.apply c.qryHead⟩ := by
  have h' : (zM M).delta c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) =
      (q', mi, w, y', mq) := h
  unfold ZTM.stepCompute
  rw [h']

theorem stepC_one {c : (zM M).Cfg} {q' : St Q} {mi : Move} {j : Fin (k + 3)} {a : C} {m : SignType}
    {y' : Sym} {mq : Move}
    (h : dl M c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) =
      (q', mi, one (fun i => c.work i 0) j a m, y', mq)) :
    (zM M).stepCompute x c = ⟨q', mi.apply c.inHead, Function.update c.work j (mv (c.work j) a m),
      writeT c.qry c.qryHead y', mq.apply c.qryHead⟩ := by
  rw [stepC M x h]
  congr 1
  funext i z
  by_cases hi : i = j
  · subst hi; simp [one, mv]
  · simp [one, hi]

theorem stepC_nop {c : (zM M).Cfg} {q' : St Q} {mi : Move} {y' : Sym} {mq : Move}
    (h : dl M c.q (x[c.inHead]?) (fun i => c.work i 0) (readT c.qry c.qryHead) =
      (q', mi, nop (fun i => c.work i 0), y', mq)) :
    (zM M).stepCompute x c = ⟨q', mi.apply c.inHead, c.work, writeT c.qry c.qryHead y', mq.apply c.qryHead⟩ := by
  rw [stepC M x h]
  congr 1
  funext i z
  simp [nop]

/-! ### One Anthropic step -/

theorem m_run {c : (zM M).Cfg} {q : Q} {d : Bool} (hq : c.q = .run (.inl q) d)
    (hn : ¬ (c.work 1 0 = none ∧ d = true)) :
    ∃ c', Steps (zM M) x 1 c c' ∧
      c'.q = .run (M.next q fun i => jn (c.work i 0)).1
        (decide (((M.next q fun i => jn (c.work i 0)).2 1).2 = 1)) ∧
      c'.work = (fun i => mv (c.work i) (some ((M.next q fun i => jn (c.work i 0)).2 i).1)
        ((M.next q fun i => jn (c.work i 0)).2 i).2) ∧
      c'.qryHead = c.qryHead := by
  refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC M x (q' := .run (M.next q fun i => jn (c.work i 0)).1
        (decide (((M.next q fun i => jn (c.work i 0)).2 1).2 = 1))) (mi := .stay)
      (w := fun i => (some ((M.next q fun i => jn (c.work i 0)).2 i).1, ((M.next q fun i => jn (c.work i 0)).2 i).2))
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp only [dl]; rw [if_neg hn])), rfl, rfl, rfl⟩

theorem m_flp {c : (zM M).Cfg} {q : Q} (hq : c.q = .run (.inl q) true) (h1 : c.work 1 0 = none) :
    ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = .flp q ∧ c'.work = c.work ∧ c'.qryHead = c.qryHead := by
  refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_nop M x (q' := .flp q) (mi := .stay)
    (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp only [dl]; rw [if_pos (by simp [h1])])),
    rfl, rfl, rfl⟩

theorem m_wrc {c : (zM M).Cfg} {q : Q} {b : Bool} (hq : c.q = .wrc q b) :
    ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = .run (.inl q) true ∧
      c'.work = Function.update c.work 1 (Function.update (c.work 1) 0 (some (some b))) ∧
      c'.qryHead = c.qryHead := by
  refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .run (.inl q) true) (mi := .stay)
    (j := 1) (a := some (some b)) (m := 0)
    (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; rfl)), rfl, ?_, rfl⟩
  simp only [mv_zero]

/-! ### The verdict `true` -/

theorem m_h {c : (zM M).Cfg} {h h' : St Q} {e : Option Bool} (hq : c.q = h)
    (hdl : ∀ a r y, dl M h a r y =
      if jn (r 0) = e then (h', .stay, one r 0 (r 0) 1, y, .stay) else (.rej, .stay, nop r, y, .stay))
    (hk : kd h = .compute) :
    (jn (c.work 0 0) = e → ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = h' ∧ c'.work 0 = fun z => c.work 0 (z + 1)) ∧
    (jn (c.work 0 0) ≠ e → ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = .rej) := by
  constructor
  · intro he
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; exact hk) (stepC_one M x (q' := h') (mi := .stay)
      (j := 0) (a := c.work 0 0) (m := 1)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq, hdl, if_pos he])), rfl, ?_⟩
    simp only [Function.update_self, mv_self]
    funext z; simp
  · intro he
    exact ⟨_, Steps.one (by rw [kind_zM, hq]; exact hk) (stepC_nop M x (q' := .rej) (mi := .stay)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq, hdl, if_neg he])), rfl⟩

theorem m_h3 {c : (zM M).Cfg} (hq : c.q = .h3) :
    ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = if jn (c.work 0 0) = none then .acc else .rej := by
  by_cases he : jn (c.work 0 0) = none
  · exact ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_nop M x (q' := .acc) (mi := .stay)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp only [dl]; rw [if_pos he])),
      by rw [if_pos he]⟩
  · exact ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_nop M x (q' := .rej) (mi := .stay)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp only [dl]; rw [if_neg he])),
      by rw [if_neg he]⟩

theorem m_halt {c : (zM M).Cfg} {d : Bool} (hq : c.q = .run (.inr true) d) :
    ∃ j c', j ≤ 5 ∧ Steps (zM M) x j c c' ∧
      c'.q = if Turing.string (fun z => jn (c.work 0 z)) = [true, false, false] then .acc else .rej := by
  obtain ⟨c0, s0, q0, w0⟩ : ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = .h0 ∧ c'.work = c.work :=
    ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_nop M x (q' := .h0) (mi := .stay)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; rfl)), rfl, rfl⟩
  have hs := string_ttf (fun z => jn (c.work 0 z))
  obtain ⟨A0, B0⟩ := m_h M x (e := some true) (h' := .h1) q0 (fun _ _ _ => rfl) rfl
  by_cases e0 : jn (c.work 0 0) = some true
  swap
  · obtain ⟨c', s', q'⟩ := B0 (by rw [w0]; exact e0)
    refine ⟨2, c', by omega, s0.trans s', ?_⟩
    rw [q', if_neg]; rw [hs]; tauto
  obtain ⟨c1, s1, q1, w1⟩ := A0 (by rw [w0]; exact e0)
  rw [w0] at w1
  obtain ⟨A1, B1⟩ := m_h M x (e := some false) (h' := .h2) q1 (fun _ _ _ => rfl) rfl
  by_cases e1 : jn (c.work 0 1) = some false
  swap
  · obtain ⟨c', s', q'⟩ := B1 (by rw [w1]; simpa using e1)
    refine ⟨3, c', by omega, (s0.trans s1).trans s', ?_⟩
    rw [q', if_neg]; rw [hs]; tauto
  obtain ⟨c2, s2, q2, w2⟩ := A1 (by rw [w1]; simpa using e1)
  rw [w1] at w2
  obtain ⟨A2, B2⟩ := m_h M x (e := some false) (h' := .h3) q2 (fun _ _ _ => rfl) rfl
  by_cases e2 : jn (c.work 0 2) = some false
  swap
  · obtain ⟨c', s', q'⟩ := B2 (by rw [w2]; simp only; norm_num; exact e2)
    refine ⟨4, c', by omega, ((s0.trans s1).trans s2).trans s', ?_⟩
    rw [q', if_neg]; rw [hs]; tauto
  obtain ⟨c3, s3, q3, w3⟩ := A2 (by rw [w2]; simp only; norm_num; exact e2)
  rw [w2] at w3
  obtain ⟨c', s', q'⟩ := m_h3 M x q3
  refine ⟨5, c', le_refl _, (((s0.trans s1).trans s2).trans s3).trans s', ?_⟩
  rw [q', w3]
  have e3 : (fun z => c.work 0 (z + 1 + 1 + 1)) 0 = c.work 0 3 := by norm_num
  rw [e3]
  by_cases h3 : jn (c.work 0 3) = none
  · rw [if_pos h3, if_pos (hs.mpr ⟨e0, e1, e2, h3⟩)]
  · rw [if_neg h3, if_neg (fun h => h3 ((hs.mp h).2.2.2))]

/-! ### The verdict `false`: the call -/

theorem m_cpy0 {c : (zM M).Cfg} {d : Bool} (hq : c.q = .run (.inr false) d) :
    ∃ c', Steps (zM M) x 1 c c' ∧ c'.q = .cpy d ∧ c'.work = c.work ∧ c'.qryHead = c.qryHead :=
  ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_nop M x (q' := .cpy d) (mi := .stay)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; rfl)), rfl, rfl, rfl⟩

theorem m_cpy {d : Bool} (base : Fin (k + 3) → ℤ → C) (W : ℤ → C) (s : List Bool)
    (hs : ∀ i : ℕ, i < s.length → jn (W i) = s[i]?) (hp : jn (W s.length) = none) :
    ∀ (t : ℕ) (c : (zM M).Cfg) (j : ℕ), j + t = s.length → c.q = .cpy d →
      c.work = Function.update base 2 (fun z => W (z + j)) → c.qryHead = j →
      (∀ i : ℕ, i < j → readT c.qry i = s[i]?) →
      ∃ c', Steps (zM M) x (t + 1) c c' ∧ c'.q = .ask d ∧
        c'.work = Function.update base 2 (fun z => Function.update W s.length (some none) (z + s.length)) ∧
        c'.qryHead = s.length ∧ tapeContent c'.qry = s
  | 0, c, j, hj, hq, hw, hh, hr => by
    have hj' : j = s.length := by omega
    subst hj'
    have hread : jn (c.work 2 0) = none := by rw [hw]; simpa using hp
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .ask d) (mi := .stay)
      (j := 2) (a := some none) (m := 0) (y' := none) (mq := .stay)
      (by rw [hq]; simp only [dl, hread])), rfl, ?_, by simp [hh, Move.apply], ?_⟩
    · rw [hw, upd_shift]; congr 1; funext z; simp
    · apply tapeContent_eq
      · intro i hi
        rw [readT_writeT, if_neg (by omega), hr i hi, List.getElem?_eq_getElem hi]
      · rw [readT_writeT, if_pos hh.symm]
  | t + 1, c, j, hj, hq, hw, hh, hr => by
    have hjl : j < s.length := by omega
    have hread : jn (c.work 2 0) = some s[j] := by
      rw [hw]; simp only [Function.update_self]; rw [zero_add, hs j hjl, List.getElem?_eq_getElem hjl]
    obtain ⟨c', st, h1, h2, h3, h4⟩ := m_cpy base W s hs hp t
      ⟨.cpy d, c.inHead, Function.update base 2 (fun z => W (z + ((j + 1 : ℕ) : ℤ))),
        writeT c.qry j (some s[j]), j + 1⟩
      (j + 1) (by omega) rfl rfl rfl (by
        intro i hi
        simp only [readT_writeT]
        split_ifs with h
        · subst h; rw [List.getElem?_eq_getElem hjl]
        · exact hr i (by omega))
    refine ⟨c', Steps.trans' (Steps.one (by rw [kind_zM, hq]; rfl) ?_) st (by omega), h1, h2, h3, h4⟩
    rw [stepC_one M x (q' := .cpy d) (mi := .stay) (j := 2) (a := c.work 2 0) (m := 1) (y' := some s[j])
      (mq := .right) (by rw [hq]; simp only [dl, hread])]
    rw [hh]
    have hw' : Function.update c.work 2 (mv (c.work 2) (c.work 2 0) 1) =
        Function.update base 2 (fun z => W (z + ((j + 1 : ℕ) : ℤ))) := by
      rw [hw, upd_shift_self]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
    rw [hw']; rfl

theorem m_erl {b d : Bool} (base : Fin (k + 3) → ℤ → C) (V : ℤ → C) (L : ℤ) (hL : V (L - 1) = none) :
    ∀ (t : ℕ) (c : (zM M).Cfg), (∀ z, L ≤ z → z ≤ L - 1 + t → V z ≠ none) → c.q = .erl b d →
      c.work = Function.update base 2 (fun z => V (z + (L - 1 + t))) →
      ∃ c', Steps (zM M) x (t + 1) c c' ∧ c'.q = .err b d ∧
        c'.work = Function.update base 2 (fun z => V (z + L)) ∧ c'.qryHead = c.qryHead - t
  | 0, c, _, hq, hw => by
    have hread : c.work 2 0 = none := by rw [hw]; simpa using hL
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .err b d) (mi := .stay)
      (j := 2) (a := c.work 2 0) (m := 1) (y' := readT c.qry c.qryHead) (mq := .stay)
      (by rw [hq]; simp [dl, hread])), rfl, ?_, rfl⟩
    rw [hw, upd_shift_self]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
  | t + 1, c, hV, hq, hw => by
    have hread : c.work 2 0 ≠ none := by
      rw [hw]; simp only [Function.update_self, zero_add]; exact hV _ (by push_cast; omega) (by push_cast; omega)
    obtain ⟨c', st, h1, h2, h3⟩ := m_erl base V L hL t
      ⟨.erl b d, c.inHead, Function.update base 2 (fun z => V (z + (L - 1 + t))),
        writeT c.qry c.qryHead (readT c.qry c.qryHead), c.qryHead - 1⟩
      (fun z h h' => hV z h (by push_cast; omega)) rfl rfl
    refine ⟨c', Steps.trans' (Steps.one (by rw [kind_zM, hq]; rfl) ?_) st (by omega), h1, h2, ?_⟩
    · rw [stepC_one M x (q' := .erl b d) (mi := .stay) (j := 2) (a := c.work 2 0) (m := -1)
        (y' := readT c.qry c.qryHead) (mq := .left) (by rw [hq]; simp [dl, hread])]
      have hw' : Function.update c.work 2 (mv (c.work 2) (c.work 2 0) (-1)) =
          Function.update base 2 (fun z => V (z + (L - 1 + t))) := by
        rw [hw, upd_shift_self]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
      rw [hw']; rfl
    · rw [h3]; simp only; omega

theorem m_err {b d : Bool} (base : Fin (k + 3) → ℤ → C) :
    ∀ (t : ℕ) (X : ℤ → C) (c : (zM M).Cfg), (∀ z : ℕ, z < t → X z ≠ none) → c.q = .err b d →
      c.work = Function.update base 2 X →
      ∃ c', Steps (zM M) x t c c' ∧ c'.q = .err b d ∧
        c'.work = Function.update base 2 (fun z => if -(t : ℤ) ≤ z ∧ z < 0 then none else X (z + t)) ∧
        c'.qryHead = c.qryHead
  | 0, X, c, _, hq, hw => ⟨c, Steps.zero, hq, by
      rw [hw]; congr 1; funext z; simp only [Nat.cast_zero, neg_zero, add_zero]
      split_ifs with h
      · omega
      · rfl, rfl⟩
  | t + 1, X, c, hX, hq, hw => by
    have hread : c.work 2 0 ≠ none := by rw [hw]; simpa using hX 0 (by omega)
    obtain ⟨c', st, h1, h2, h3⟩ := m_err base t (mv X none 1)
      ⟨.err b d, c.inHead, Function.update base 2 (mv X none 1),
        writeT c.qry c.qryHead (readT c.qry c.qryHead), c.qryHead⟩ (by
        intro z hz
        have := hX (z + 1) (by omega)
        push_cast at this
        simpa [mv, Function.update_apply, show (z : ℤ) + 1 ≠ 0 by omega] using this) rfl rfl
    refine ⟨c', Steps.trans' (Steps.one (by rw [kind_zM, hq]; rfl) ?_) st (by omega), h1, ?_, h3⟩
    · rw [stepC_one M x (q' := .err b d) (mi := .stay) (j := 2) (a := none) (m := 1)
        (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp [dl, hread])]
      rw [hw]; simp only [Function.update_idem, Function.update_self]; rfl
    · rw [h2]; congr 1; funext z
      simp only [mv, Function.update_apply, SignType.coe_one, SignType.coe_neg_one, SignType.coe_zero]
      push_cast
      split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; ring)

theorem tw_false : tw [false] = Function.update (fun _ : ℤ => (none : C)) 0 (some (some false)) := by
  funext z
  unfold tw Turing.tape
  rw [Function.update_apply]
  by_cases h0 : z = 0
  · subst h0; simp
  rw [if_neg h0]
  split_ifs with h
  · rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
  · rfl

theorem tw_ttf : tw [true, false, false] = fun z =>
    if z = 0 then some (some true) else if z = 1 then some (some false) else
    if z = 2 then some (some false) else none := by
  funext z
  unfold tw Turing.tape
  by_cases h0 : z = 0
  · subst h0; simp
  by_cases h1 : z = 1
  · subst h1; simp
  by_cases h2 : z = 2
  · subst h2; simp
  rw [if_neg h0, if_neg h1, if_neg h2]
  split_ifs with h
  · rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]; rfl
  · rfl

theorem m_ans {b d : Bool} (base : Fin (k + 3) → ℤ → C) {c : (zM M).Cfg} (hq : c.q = .err b d)
    (hw : c.work = Function.update base 2 (fun _ => none)) :
    ∃ c', Steps (zM M) x (if b then 4 else 1) c c' ∧ c'.q = .run (.inl M.resume) d ∧
      c'.work = Function.update base 2 (tw (bitsOf b)) ∧ c'.qryHead = c.qryHead := by
  have hread : c.work 2 0 = none := by rw [hw]; simp
  cases b with
  | false =>
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .run (.inl M.resume) d)
      (mi := .stay) (j := 2) (a := some (some false)) (m := 0) (y' := readT c.qry c.qryHead) (mq := .stay)
      (by rw [hq]; simp [dl, hread])), rfl, ?_, rfl⟩
    rw [hw]; simp only [Function.update_idem, Function.update_self, mv_zero]
    rw [show bitsOf false = [false] from rfl, tw_false]
  | true =>
    have s1 := Steps.one (x := x) (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .an2 d)
      (mi := .stay) (j := 2) (a := some (some true)) (m := 1) (y' := readT c.qry c.qryHead) (mq := .stay)
      (by rw [hq]; simp [dl, hread]))
    set c1 := (⟨.an2 d, Move.stay.apply c.inHead, Function.update c.work 2 (mv (c.work 2) (some (some true)) 1),
      writeT c.qry c.qryHead (readT c.qry c.qryHead), Move.stay.apply c.qryHead⟩ : (zM M).Cfg)
    have s2 := Steps.one (x := x) (c := c1) rfl (stepC_one M x (q' := .an3 d)
      (mi := .stay) (j := 2) (a := some (some false)) (m := 1) (y' := readT c1.qry c1.qryHead) (mq := .stay) rfl)
    set c2 := (⟨.an3 d, Move.stay.apply c1.inHead, Function.update c1.work 2 (mv (c1.work 2) (some (some false)) 1),
      writeT c1.qry c1.qryHead (readT c1.qry c1.qryHead), Move.stay.apply c1.qryHead⟩ : (zM M).Cfg)
    have s3 := Steps.one (x := x) (c := c2) rfl (stepC_one M x (q' := .an4 d)
      (mi := .stay) (j := 2) (a := some (some false)) (m := -1) (y' := readT c2.qry c2.qryHead) (mq := .stay) rfl)
    set c3 := (⟨.an4 d, Move.stay.apply c2.inHead, Function.update c2.work 2 (mv (c2.work 2) (some (some false)) (-1)),
      writeT c2.qry c2.qryHead (readT c2.qry c2.qryHead), Move.stay.apply c2.qryHead⟩ : (zM M).Cfg)
    have s4 := Steps.one (x := x) (c := c3) rfl (stepC_one M x (q' := .run (.inl M.resume) d)
      (mi := .stay) (j := 2) (a := c3.work 2 0) (m := -1) (y' := readT c3.qry c3.qryHead) (mq := .stay) rfl)
    refine ⟨_, Steps.trans' (Steps.trans' (Steps.trans' s1 s2 rfl) s3 rfl) s4 (by simp), rfl, ?_, rfl⟩
    simp only [c3, c2, c1, hw, Function.update_idem, Function.update_self]
    rw [show bitsOf true = [true, false, false] from rfl, tw_ttf]
    congr 1
    funext z
    simp only [mv, Function.update_apply, SignType.coe_one, SignType.coe_neg_one, SignType.coe_zero]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem m_call2 {b d : Bool} (base : Fin (k + 3) → ℤ → C) (V : ℤ → C) (L R : ℤ) (p : ℕ)
    (hV : ∀ z, V z ≠ none ↔ L ≤ z ∧ z ≤ R) (hL : L ≤ 0) (hpR : (p : ℤ) ≤ R)
    {c : (zM M).Cfg} (hq : c.q = .erl b d) (hw : c.work = Function.update base 2 (fun z => V (z + p)))
    (hh : c.qryHead = p) :
    ∃ c', Steps (zM M) x ((p + 1 - L).toNat + 1 + (R + 1 - L).toNat + (if b then 4 else 1)) c c' ∧
      c'.q = .run (.inl M.resume) d ∧ c'.work = Function.update base 2 (tw (bitsOf b)) ∧ c'.qryHead = 0 := by
  have hL1 : V (L - 1) = none := by
    by_contra h; have := (hV _).mp h; omega
  obtain ⟨c1, s1, q1, w1, h1⟩ := m_erl M x base V L hL1 (p + 1 - L).toNat c
    (fun z h h' => (hV z).mpr ⟨h, by omega⟩) hq (by
      rw [hw]; congr 1; funext z; congr 1; omega)
  obtain ⟨c2, s2, q2, w2, h2⟩ := m_err M x base (R + 1 - L).toNat (fun z => V (z + L)) c1
    (fun z hz => (hV _).mpr ⟨by omega, by omega⟩) q1 w1
  have w2' : c2.work = Function.update base 2 (fun _ => none) := by
    rw [w2]; congr 1; funext z
    split_ifs with h
    · rfl
    · by_contra hc; have := (hV _).mp hc; omega
  obtain ⟨c3, s3, q3, w3, h3⟩ := m_ans M x base q2 w2'
  exact ⟨c3, (s1.trans s2).trans s3, q3, w3, by rw [h3, h2, h1, hh]; omega⟩

/-! ### The start: copy the input -/

theorem tw_take_succ (xs : List Bool) (i : ℕ) (hi : i < xs.length) :
    Function.update (tw (xs.take i)) (i : ℤ) (some (some xs[i])) = tw (xs.take (i + 1)) := by
  funext z
  unfold tw Turing.tape
  rw [Function.update_apply]
  by_cases h1 : z = (i : ℤ)
  · subst h1; simp [List.getElem?_take, hi]
  · rw [if_neg h1]
    by_cases h2 : 0 ≤ z
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h2
      have : n ≠ i := by omega
      simp only [if_pos h2, Int.toNat_natCast, List.getElem?_take]
      split_ifs <;> first | rfl | omega
    · simp [h2]

theorem m_cin (base : Fin (k + 3) → ℤ → C) :
    ∀ (t i : ℕ) (c : (zM M).Cfg), i + t = x.length → c.q = .cin → c.inHead = i →
      c.work = Function.update base 0 (fun z => tw (x.take i) (z + i)) →
      ∃ c', Steps (zM M) x (t + 1) c c' ∧ c'.q = .bin ∧
        c'.work = Function.update base 0 (fun z => tw x (z + ((x.length : ℤ) - 1))) ∧ c'.qryHead = c.qryHead
  | 0, i, c, hi, hq, hh, hw => by
    have hi' : i = x.length := by omega
    subst hi'
    have hread : x[c.inHead]? = none := by rw [hh]; simp
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .bin) (mi := .stay)
      (j := 0) (a := c.work 0 0) (m := -1) (y' := readT c.qry c.qryHead) (mq := .stay)
      (by rw [hq, hread]; rfl)), rfl, ?_, rfl⟩
    rw [hw, upd_shift_self, List.take_length]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
  | t + 1, i, c, hi, hq, hh, hw => by
    have hil : i < x.length := by omega
    have hread : x[c.inHead]? = some x[i] := by rw [hh]; simp [hil]
    obtain ⟨c', st, h1, h2, h3⟩ := m_cin base t (i + 1)
      ⟨.cin, i + 1, Function.update base 0 (fun z => tw (x.take (i + 1)) (z + ((i + 1 : ℕ) : ℤ))),
        writeT c.qry c.qryHead (readT c.qry c.qryHead), c.qryHead⟩ (by omega) rfl rfl rfl
    refine ⟨c', Steps.trans' (Steps.one (by rw [kind_zM, hq]; rfl) ?_) st (by omega), h1, h2, h3⟩
    rw [stepC_one M x (q' := .cin) (mi := .right) (j := 0) (a := some (some x[i])) (m := 1)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq, hread]; rfl)]
    have hw' : Function.update c.work 0 (mv (c.work 0) (some (some x[i])) 1) =
        Function.update base 0 (fun z => tw (x.take (i + 1)) (z + ((i + 1 : ℕ) : ℤ))) := by
      rw [hw, upd_shift, tw_take_succ x i hil]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
    rw [hw', hh]; rfl

theorem m_bin (base : Fin (k + 3) → ℤ → C) (A : ℤ → C) (hA : A (-1) = none) :
    ∀ (t : ℕ) (c : (zM M).Cfg), (∀ z : ℤ, 0 ≤ z → z < t → A z ≠ none) → c.q = .bin →
      c.work = Function.update base 0 (fun z => A (z + ((t : ℤ) - 1))) →
      ∃ c', Steps (zM M) x (t + 1) c c' ∧ c'.q = .run (.inl M.start) true ∧
        c'.work = Function.update base 0 A ∧ c'.qryHead = c.qryHead
  | 0, c, _, hq, hw => by
    have hread : c.work 0 0 = none := by rw [hw]; simpa using hA
    refine ⟨_, Steps.one (by rw [kind_zM, hq]; rfl) (stepC_one M x (q' := .run (.inl M.start) true)
      (mi := .stay) (j := 0) (a := c.work 0 0) (m := 1) (y' := readT c.qry c.qryHead) (mq := .stay)
      (by rw [hq]; simp [dl, hread])), rfl, ?_, rfl⟩
    rw [hw, upd_shift_self]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
  | t + 1, c, hA', hq, hw => by
    have hread : c.work 0 0 ≠ none := by
      rw [hw]; simp only [Function.update_self, zero_add]
      exact hA' _ (by push_cast; omega) (by push_cast; omega)
    obtain ⟨c', st, h1, h2, h3⟩ := m_bin base A hA t
      ⟨.bin, c.inHead, Function.update base 0 (fun z => A (z + ((t : ℤ) - 1))),
        writeT c.qry c.qryHead (readT c.qry c.qryHead), c.qryHead⟩
      (fun z h h' => hA' z h (by push_cast; omega)) rfl rfl
    refine ⟨c', Steps.trans' (Steps.one (by rw [kind_zM, hq]; rfl) ?_) st (by omega), h1, h2, h3⟩
    rw [stepC_one M x (q' := .bin) (mi := .stay) (j := 0) (a := c.work 0 0) (m := -1)
      (y' := readT c.qry c.qryHead) (mq := .stay) (by rw [hq]; simp [dl, hread])]
    have hw' : Function.update c.work 0 (mv (c.work 0) (c.work 0 0) (-1)) =
        Function.update base 0 (fun z => A (z + ((t : ℤ) - 1))) := by
      rw [hw, upd_shift_self]; exact upd_congr _ _ (fun z => by congr 1 <;> zring)
    rw [hw']; rfl

theorem m_init :
    ∃ c1, Steps (zM M) x (2 * x.length + 2) (zM M).initCfg c1 ∧ c1.q = .run (.inl M.start) true ∧
      c1.work = Function.update (fun _ _ => none) 0 (tw x) ∧ c1.qryHead = 0 := by
  obtain ⟨c', s1, q1, w1, h1⟩ := m_cin M x (fun _ _ => none) x.length 0 (zM M).initCfg (by omega) rfl rfl (by
    funext i z
    simp only [List.take_zero, Function.update_apply]
    split_ifs <;> simp [tw, Turing.tape, ZTM.initCfg])
  obtain ⟨c'', s2, q2, w2, h2⟩ := m_bin M x (fun _ _ => none) (tw x) (by simp [tw, Turing.tape]) x.length c'
    (fun z h h' => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      simp [tw, Turing.tape]; omega) q1 w1
  exact ⟨c'', Steps.trans' s1 s2 (by omega), q2, w2, by rw [h2, h1]; rfl⟩

end Steps

end SA
end Machine4
