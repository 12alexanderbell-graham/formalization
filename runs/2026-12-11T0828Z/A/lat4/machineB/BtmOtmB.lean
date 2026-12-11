import Machine4.BtmOtmA

/-!
# Writer O, part B: the one-tape machine `toOTM` simulating a `BTM Bool` with `K` one-way work tapes
(run 2026-12-11T0828Z; adapted from run 2026-12-11T0428Z's `OneTapeB.lean`)

Reader B's work tape is two-way over `Sym`; only the cells `n ≥ 0` are used, and a cell is seen through
`dec : Sym → Option Bool` (`blank ↦ none`, `zero ↦ some false`, `one ↦ some true`; `sep`, `neg` never written) and
written through `enc` (`view t n = dec (t n)`). Layout: super-cell `j` occupies cells `(3K+1) j + r`, `r < 3K+1`:
* `r = 0`: the flag cell (`some true` only in super-cell 0, written by the first sweep);
* `r = 3i+1`: cell `j` of tape `i`;
* `r = 3i+2`: the head mark of tape `i` (`some true` = head here; in super-cell 0 a blank also means "head here", so
  the blank initial tape represents the initial configuration);
* `r = 3i+3`: an auxiliary mark of tape `i` ("the head is in the previous super-cell"), set by the right sweep and
  cleared by the left sweep.

One simulated step of the `BTM` (any kind: its action depends on the scanned work symbols, so every step needs a sweep):
one step leaving the boundary state `bnd q`; a right sweep from cell 0 collecting the `K` scanned symbols (and setting
the auxiliary marks) until all heads are passed; at the turn-around the action `M.δ q s sym sq` is computed (`s`, `sq`
are read directly: the input and query heads are held still, the scanned query symbol is rewritten). A `halt b`
halts there. Otherwise a left sweep back to cell 0 writes the new symbols and moves the head marks (for `flip`/`ask`:
the scanned symbols are rewritten and the heads stay), and the last step at cell 0 does the action: for `step`, the
query write and the input/query moves; for `flip`/`ask`, reader B's `flip`/`ask` with continuation `bnd (k b)`.
The left-sweep state stores only `q`, the scanned symbols `sym` and the cell-0 flags `z`; the written symbols and
moves are recomputed from `M.δ q s sym sq` at every step.
-/

noncomputable section

namespace Machine4
namespace BO

open ReaderLat4A (Move)

abbrev BSym := ReaderLat4B.Sym

/-! ## Cells as `Option Bool` -/

def dec : BSym → Option Bool
  | .zero => some false
  | .one => some true
  | _ => none

def enc : Option Bool → BSym
  | none => .blank
  | some false => .zero
  | some true => .one

theorem dec_enc (v : Option Bool) : dec (enc v) = v := by
  rcases v with _ | _ | _ <;> rfl

/-- The used half of reader B's work tape, as cells over `Option Bool`. -/
def view (t : ℤ → BSym) (n : ℕ) : Option Bool := dec (t n)

theorem view_upd (t : ℤ → BSym) (i : ℕ) (v : Option Bool) (j : ℕ) :
    view (Function.update t (i : ℤ) (enc v)) j = if j = i then v else view t j := by
  unfold view
  by_cases h : j = i
  · subst h; simp [dec_enc]
  · rw [if_neg h, Function.update_of_ne (by exact_mod_cast h)]

theorem view_blank : view (fun _ => ReaderLat4B.Sym.blank) = fun _ => none := rfl

/-! ## Stages and roles -/

inductive Stage
  | nf
  | here
  | prev
  | done
  deriving DecidableEq

instance : Fintype Stage where
  elems := {Stage.nf, Stage.here, Stage.prev, Stage.done}
  complete := by intro m; cases m <;> simp

inductive Role (K : ℕ)
  | flag
  | d (i : Fin K)
  | a (i : Fin K)
  | c (i : Fin K)

def roleOf (K r : ℕ) : Role K :=
  if r = 0 then .flag else
  if h : (r - 1) / 3 < K then
    (if (r - 1) % 3 = 0 then .d ⟨_, h⟩ else if (r - 1) % 3 = 1 then .a ⟨_, h⟩ else .c ⟨_, h⟩)
  else .flag

theorem roleOf_zero (K : ℕ) : roleOf K 0 = .flag := by simp [roleOf]

theorem roleOf_d {K : ℕ} (i : Fin K) : roleOf K (3 * i.1 + 1) = .d i := by
  rw [roleOf, if_neg (by omega), dif_pos (by omega), if_pos (by omega)]
  exact congrArg Role.d (Fin.ext (by show (3 * i.1 + 1 - 1) / 3 = i.1; omega))

theorem roleOf_a {K : ℕ} (i : Fin K) : roleOf K (3 * i.1 + 2) = .a i := by
  rw [roleOf, if_neg (by omega), dif_pos (by omega), if_neg (by omega), if_pos (by omega)]
  exact congrArg Role.a (Fin.ext (by show (3 * i.1 + 2 - 1) / 3 = i.1; omega))

theorem roleOf_c {K : ℕ} (i : Fin K) : roleOf K (3 * i.1 + 3) = .c i := by
  rw [roleOf, if_neg (by omega), dif_pos (by omega), if_neg (by omega), if_neg (by omega)]
  exact congrArg Role.c (Fin.ext (by show (3 * i.1 + 3 - 1) / 3 = i.1; omega))

theorem role_cases {K r : ℕ} (hr : r < 3 * K + 1) :
    r = 0 ∨ ∃ i : Fin K, r = 3 * i.1 + 1 ∨ r = 3 * i.1 + 2 ∨ r = 3 * i.1 + 3 := by
  by_cases h0 : r = 0
  · exact Or.inl h0
  · right
    refine ⟨⟨(r - 1) / 3, by omega⟩, ?_⟩
    show r = 3 * ((r - 1) / 3) + 1 ∨ r = 3 * ((r - 1) / 3) + 2 ∨ r = 3 * ((r - 1) / 3) + 3
    omega

/-! ## Positions -/

theorem pos_div {K j r : ℕ} (hr : r < 3 * K + 1) : ((3 * K + 1) * j + r) / (3 * K + 1) = j := by
  rw [add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

theorem pos_mod {K j r : ℕ} (hr : r < 3 * K + 1) : ((3 * K + 1) * j + r) % (3 * K + 1) = r := by
  rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem pos_inj {K j r j' r' : ℕ} (hr : r < 3 * K + 1) (hr' : r' < 3 * K + 1) :
    (3 * K + 1) * j + r = (3 * K + 1) * j' + r' ↔ j = j' ∧ r = r' := by
  constructor
  · intro h
    have h1 := congrArg (· / (3 * K + 1)) h
    have h2 := congrArg (· % (3 * K + 1)) h
    simp only [pos_div hr, pos_div hr', pos_mod hr, pos_mod hr'] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Lexicographic order on (super-cell, offset). -/
abbrev lexlt (j r j' r' : ℕ) : Prop := j < j' ∨ (j = j' ∧ r < r')

theorem lex_iff {K j r j' r' : ℕ} (hr : r < 3 * K + 1) (hr' : r' < 3 * K + 1) :
    lexlt j r j' r' ↔ (3 * K + 1) * j + r < (3 * K + 1) * j' + r' := by
  constructor
  · rintro (h | ⟨rfl, h⟩)
    · have : (3 * K + 1) * (j + 1) ≤ (3 * K + 1) * j' := Nat.mul_le_mul_left _ h
      rw [Nat.mul_succ] at this; omega
    · omega
  · intro h
    rcases lt_trichotomy j j' with h1 | rfl | h1
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by omega⟩
    · have : (3 * K + 1) * (j' + 1) ≤ (3 * K + 1) * j := Nat.mul_le_mul_left _ h1
      rw [Nat.mul_succ] at this; omega

/-! ## States -/

inductive St (Q : Type) (K : ℕ)
  | bnd (q : Q)
  | rd (q : Q) (r : Fin (3 * K + 1)) (first : Bool) (buf : Option Bool) (stg : Fin K → Stage)
      (sym : Fin K → Option Bool) (z : Fin K → Bool)
  | lf (q : Q) (sym : Fin K → Option Bool) (z : Fin K → Bool) (pend : Fin K → Bool) (wf : Bool)
      (r : Fin (3 * K + 1))

def St.equiv (Q : Type) (K : ℕ) : St Q K ≃
    Q ⊕ (Q × Fin (3 * K + 1) × Bool × Option Bool × (Fin K → Stage) × (Fin K → Option Bool) × (Fin K → Bool)) ⊕
      (Q × (Fin K → Option Bool) × (Fin K → Bool) × (Fin K → Bool) × Bool × Fin (3 * K + 1)) where
  toFun s := match s with
    | .bnd q => .inl q
    | .rd q r f b s y z => .inr (.inl (q, r, f, b, s, y, z))
    | .lf q y z p wf r => .inr (.inr (q, y, z, p, wf, r))
  invFun s := match s with
    | .inl q => .bnd q
    | .inr (.inl (q, r, f, b, s, y, z)) => .rd q r f b s y z
    | .inr (.inr (q, y, z, p, wf, r)) => .lf q y z p wf r
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with q | ⟨q, r, f, b, s, y, z⟩ | ⟨q, y, z, p, wf, r⟩ <;> rfl

instance (Q : Type) [Fintype Q] (K : ℕ) : Fintype (St Q K) := Fintype.ofEquiv _ (St.equiv Q K).symm

/-! ## Moves -/

/-- Decidable equality of reader A's moves (a local instance only: no global instance on a reader's type). -/
def moveDecEq : DecidableEq Move := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (by intro h; cases h)

attribute [local instance] moveDecEq

/-- The move actually performed by a one-way head (`z`: the head is at cell 0). -/
def eff (m : Move) (z : Bool) : Move :=
  match z, m with
  | true, .left => .stay
  | _, m => m

theorem eff_apply (m : Move) (h : ℕ) : (eff m (decide (h = 0))).apply h = m.apply h := by
  by_cases h0 : h = 0
  · subst h0; cases m <;> rfl
  · have : decide (h = 0) = false := by simp [h0]
    rw [this]; cases m <;> rfl

theorem eff_left {m : Move} {z : Bool} (h : eff m z = Move.left) : m = Move.left ∧ z = false := by
  cases z <;> cases m <;> first | exact ⟨rfl, rfl⟩ | cases h

def rnext {K : ℕ} (r : Fin (3 * K + 1)) : Fin (3 * K + 1) :=
  if h : r.1 + 1 < 3 * K + 1 then ⟨r.1 + 1, h⟩ else ⟨0, by omega⟩

def rprev {K : ℕ} (r : Fin (3 * K + 1)) : Fin (3 * K + 1) := ⟨r.1 - 1, by omega⟩

def rlast (K : ℕ) : Fin (3 * K + 1) := ⟨3 * K, by omega⟩

def rdGo {Q : Type} {K : ℕ} (q : Q) (r : Fin (3 * K + 1)) (first : Bool) (buf : Option Bool)
    (stg : Fin K → Stage) (sym : Fin K → Option Bool) (z : Fin K → Bool) : St Q K :=
  .rd q (rnext r) (first && decide (r.1 + 1 < 3 * K + 1)) buf stg sym z

/-! ## The machine -/

/-- The symbols written by an action (for `flip`/`ask`/`halt`: the scanned symbols). -/
def actWs {K : ℕ} {Q : Type} : BAct Bool K Q → (Fin K → Option Bool) → Fin K → Option Bool
  | .step _ wv _ _ _, _ => fun i => (wv i).1
  | _, sym => sym

/-- The moves actually performed by an action (for `flip`/`ask`/`halt`: none). -/
def actMv {K : ℕ} {Q : Type} : BAct Bool K Q → (Fin K → Bool) → Fin K → Move
  | .step _ wv _ _ _, z => fun i => eff (wv i).2 (z i)
  | _, _ => fun _ => .stay

variable (M : BTM Bool)

def lfWs (q : M.Q) (s : BSym) (sym : Fin M.K → Option Bool) (sq : BSym) : Fin M.K → Option Bool :=
  actWs (M.δ q s sym sq) sym

def lfMv (q : M.Q) (s : BSym) (sym : Fin M.K → Option Bool) (z : Fin M.K → Bool) (sq : BSym) : Fin M.K → Move :=
  actMv (M.δ q s sym sq) z

/-- The turn-around: halt, or start the left sweep. -/
def turnAct (q : M.Q) (s : BSym) (sym : Fin M.K → Option Bool) (z : Fin M.K → Bool) (v : Option Bool)
    (sq : BSym) : ReaderLat4B.Action (St M.Q M.K) :=
  match M.δ q s sym sq with
  | .halt b => .halt b
  | _ => .step (.lf q sym z (fun _ => false) false (rlast M.K)) (enc v) sq .stay .left .stay

/-- The last step, at cell 0. -/
def endAct (q : M.Q) (s : BSym) (sym : Fin M.K → Option Bool) (v : Option Bool) (sq : BSym) :
    ReaderLat4B.Action (St M.Q M.K) :=
  match M.δ q s sym sq with
  | .halt b => .halt b
  | .step q' _ b mi mq => .step (.bnd q') (enc v) b mi .stay mq
  | .flip k => .flip (fun b => .bnd (k b))
  | .ask k => .ask (fun b => .bnd (k b))

/-- The transition function, with the scanned work cell seen as `v = dec sw`. -/
def pdelta : St M.Q M.K → BSym → Option Bool → BSym → ReaderLat4B.Action (St M.Q M.K)
  | .bnd q, _, v, sq =>
    .step (.rd q ⟨0, by omega⟩ true none (fun _ => .nf) (fun _ => none) (fun _ => false)) (enc v) sq
      .stay .stay .stay
  | .rd q r first buf stg sym z, s, v, sq =>
    match roleOf M.K r.1 with
    | .flag =>
      if (∀ i, stg i = .done) ∧ first = false then turnAct M q s sym z v sq
      else .step (rdGo q r first v stg sym z) (enc (some first)) sq .stay .right .stay
    | .d _ => .step (rdGo q r first v stg sym z) (enc v) sq .stay .right .stay
    | .a i =>
      if v = some true ∨ (first = true ∧ v = none) then
        .step (rdGo q r first v (Function.update stg i .here) (Function.update sym i buf)
          (Function.update z i first)) (enc (some true)) sq .stay .right .stay
      else .step (rdGo q r first v (if stg i = .here then Function.update stg i .prev else stg) sym z)
        (enc (some false)) sq .stay .right .stay
    | .c i =>
      if stg i = .prev then
        .step (rdGo q r first v (Function.update stg i .done) sym z) (enc (some true)) sq .stay .right .stay
      else .step (rdGo q r first v stg sym z) (enc v) sq .stay .right .stay
  | .lf q sym z pend wf r, s, v, sq =>
    match roleOf M.K r.1 with
    | .flag =>
      if v = some true then endAct M q s sym v sq
      else .step (.lf q sym z pend false (rlast M.K)) (enc v) sq .stay .left .stay
    | .c i =>
      if v = some true then
        .step (.lf q sym z (Function.update pend i (decide (lfMv M q s sym z sq i = .right))) false (rprev r))
          (enc (some false)) sq .stay .left .stay
      else .step (.lf q sym z pend false (rprev r)) (enc v) sq .stay .left .stay
    | .a i =>
      if v = some true then
        .step (.lf q sym z (Function.update pend i (decide (lfMv M q s sym z sq i = .left))) true (rprev r))
          (enc (some (decide (lfMv M q s sym z sq i = .stay)))) sq .stay .left .stay
      else if pend i = true then
        .step (.lf q sym z (Function.update pend i false) false (rprev r)) (enc (some true)) sq
          .stay .left .stay
      else .step (.lf q sym z pend false (rprev r)) (enc v) sq .stay .left .stay
    | .d i =>
      .step (.lf q sym z pend false (rprev r)) (enc (if wf = true then lfWs M q s sym sq i else v)) sq
        .stay .left .stay

/-- The one-tape machine. -/
def toOTM : ReaderLat4B.OracleTM where
  Q := St M.Q M.K
  fin := by haveI := M.fintypeQ; infer_instance
  init := .bnd M.init
  δ q s sw sq := pdelta M q s (dec sw) sq

/-! ## Steps of `toOTM` -/

abbrev OCfg := ReaderLat4B.Cfg (toOTM M).Q

section Steps

variable {M} (w : List BSym) (c' : OCfg M) {p : ℕ} (hp : c'.wp = p)
include hp

theorem otm_step {q' : St M.Q M.K} {a b : BSym} {mi mw mq : ReaderLat4B.Mv}
    (h : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work p) (c'.qt c'.qp) = .step q' a b mi mw mq) :
    ReaderLat4B.next (toOTM M) w c' =
      .det { st := q', ip := c'.ip + mi.val, work := Function.update c'.work c'.wp a,
             wp := c'.wp + mw.val, qt := Function.update c'.qt c'.qp b, qp := c'.qp + mq.val } := by
  have h' : (toOTM M).δ c'.st (ReaderLat4B.inputTape w c'.ip) (c'.work c'.wp) (c'.qt c'.qp) =
      .step q' a b mi mw mq := by
    show pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (dec (c'.work c'.wp)) (c'.qt c'.qp) = _
    rw [hp]; exact h
  unfold ReaderLat4B.next; rw [h']

theorem otm_halt {b : Bool}
    (h : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work p) (c'.qt c'.qp) = .halt b) :
    ReaderLat4B.next (toOTM M) w c' = .halted b := by
  have h' : (toOTM M).δ c'.st (ReaderLat4B.inputTape w c'.ip) (c'.work c'.wp) (c'.qt c'.qp) = .halt b := by
    show pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (dec (c'.work c'.wp)) (c'.qt c'.qp) = _
    rw [hp]; exact h
  unfold ReaderLat4B.next; rw [h']

theorem otm_flip {k : Bool → St M.Q M.K}
    (h : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work p) (c'.qt c'.qp) = .flip k) :
    ReaderLat4B.next (toOTM M) w c' = .coin (fun b => { c' with st := k b }) := by
  have h' : (toOTM M).δ c'.st (ReaderLat4B.inputTape w c'.ip) (c'.work c'.wp) (c'.qt c'.qp) = .flip k := by
    show pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (dec (c'.work c'.wp)) (c'.qt c'.qp) = _
    rw [hp]; exact h
  unfold ReaderLat4B.next; rw [h']

theorem otm_ask {k : Bool → St M.Q M.K}
    (h : pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (view c'.work p) (c'.qt c'.qp) = .ask k) :
    ReaderLat4B.next (toOTM M) w c' = .ask (ReaderLat4B.wordFrom c'.qt)
      (fun b => { c' with st := k b, qt := fun _ => ReaderLat4B.Sym.blank, qp := 0 }) := by
  have h' : (toOTM M).δ c'.st (ReaderLat4B.inputTape w c'.ip) (c'.work c'.wp) (c'.qt c'.qp) = .ask k := by
    show pdelta M c'.st (ReaderLat4B.inputTape w c'.ip) (dec (c'.work c'.wp)) (c'.qt c'.qp) = _
    rw [hp]; exact h
  unfold ReaderLat4B.next; rw [h']

end Steps

/-! ## The representation of a configuration at a step boundary -/

/-- The cells `f` represent the `K` tapes `tp` (as functions `ℕ → Option Bool`) and the heads `hd`. -/
def TapeRep (K : ℕ) (tp : Fin K → ℕ → Option Bool) (hd : Fin K → ℕ) (f : ℕ → Option Bool) : Prop :=
  (∀ (i : Fin K) (j : ℕ), f ((3 * K + 1) * j + (3 * i.1 + 1)) = tp i j) ∧
  (∀ (i : Fin K) (j : ℕ), (f ((3 * K + 1) * j + (3 * i.1 + 2)) = some true ∨
      (j = 0 ∧ f ((3 * K + 1) * j + (3 * i.1 + 2)) = none)) ↔ hd i = j) ∧
  (∀ (i : Fin K) (j : ℕ), f ((3 * K + 1) * j + (3 * i.1 + 3)) ≠ some true) ∧
  (∀ j : ℕ, j ≠ 0 → f ((3 * K + 1) * j + 0) ≠ some true)

variable {M}

/-- The boundary relation. -/
def Rep (c : M.Cfg) (c' : OCfg M) : Prop :=
  c'.st = St.bnd c.st ∧ c'.ip = c.ip ∧ c'.wp = 0 ∧ c'.qt = c.qt ∧ c'.qp = c.qp ∧
  TapeRep M.K (fun i => rd (c.work i)) c.wh (view c'.work)

theorem rep_init : Rep M.initCfg (ReaderLat4B.initCfg (toOTM M)) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i j; simp [ReaderLat4B.initCfg, BTM.initCfg, view, dec, rd]
  · intro i j; simp [ReaderLat4B.initCfg, BTM.initCfg, view, dec]; omega
  · intro i j; simp [ReaderLat4B.initCfg, view, dec]
  · intro j _; simp [ReaderLat4B.initCfg, view, dec]

/-- The super-cell where the right sweep turns. -/
def Jc (c : M.Cfg) : ℕ := max 1 (Finset.univ.sup fun i => c.wh i + 2)

theorem Jc_pos (c : M.Cfg) : 1 ≤ Jc c := le_max_left _ _

theorem Jc_ge (c : M.Cfg) (i : Fin M.K) : c.wh i + 2 ≤ Jc c :=
  le_trans (Finset.le_sup (f := fun i => c.wh i + 2) (Finset.mem_univ i)) (le_max_right _ _)

theorem Jc_exists (c : M.Cfg) {j : ℕ} (hj : j < Jc c) (h1 : j ≠ 0) : ∃ i, j < c.wh i + 2 := by
  by_contra h
  push_neg at h
  have : Jc c ≤ j := max_le (by omega) (Finset.sup_le fun i _ => h i)
  omega

theorem Jc_le (c : M.Cfg) {B : ℕ} (h : ∀ i, c.wh i ≤ B) : Jc c ≤ B + 2 :=
  max_le (by omega) (Finset.sup_le fun i _ => by have := h i; omega)

end BO
end Machine4
