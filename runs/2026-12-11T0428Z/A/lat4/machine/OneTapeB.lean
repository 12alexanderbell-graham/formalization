import Machine4.OneTapeA

/-!
# Writer B2, part B: the one-tape machine simulating an `NTM Bool` with `K` tapes

Layout of reader A's work tape: super-cell `j` occupies cells `(3K+1) j + r`, `r < 3K+1`:
* `r = 0`: the flag cell (`some true` only in super-cell 0, written by the first sweep);
* `r = 3i+1`: cell `j` of tape `i` (the symbol itself, blank = blank);
* `r = 3i+2`: the head mark of tape `i` (`some true` = head here; in super-cell 0 a blank also
  means "head here", so the blank initial tape represents the initial configuration);
* `r = 3i+3`: an auxiliary mark of tape `i` ("the head is in the previous super-cell"), set by
  the right sweep and cleared by the left sweep.

One simulated compute step: one step leaving the boundary state; a right sweep from cell 0 that
collects the `K` symbols under the heads (and sets the auxiliary marks), until all heads are
passed; a turn-around step computing `M.delta`; a left sweep back to cell 0 writing the symbols
and moving the head marks; a last step at cell 0 doing the input and query tape actions.
-/

noncomputable section

namespace Machine4

open ReaderLat4A

deriving instance DecidableEq for Move

instance : Fintype Move where
  elems := {Move.left, Move.stay, Move.right}
  complete := by intro m; cases m <;> simp

inductive Stage
  | nf
  | here
  | prev
  | done
  deriving DecidableEq

instance : Fintype Stage where
  elems := {Stage.nf, Stage.here, Stage.prev, Stage.done}
  complete := by intro m; cases m <;> simp

/-! ## Roles of the cells of a super-cell -/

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
  | rd (q : Q) (r : Fin (3 * K + 1)) (first : Bool) (buf : Sym) (stg : Fin K → Stage)
      (sym : Fin K → Sym) (z : Fin K → Bool)
  | lf (q : Q) (mi : Move) (y : Sym) (mq : Move) (ws : Fin K → Sym) (mv : Fin K → Move)
      (pend : Fin K → Bool) (wf : Bool) (r : Fin (3 * K + 1))

def St.equiv (Q : Type) (K : ℕ) : St Q K ≃
    Q ⊕ (Q × Fin (3 * K + 1) × Bool × Sym × (Fin K → Stage) × (Fin K → Sym) × (Fin K → Bool)) ⊕
      (Q × Move × Sym × Move × (Fin K → Sym) × (Fin K → Move) × (Fin K → Bool) × Bool × Fin (3 * K + 1)) where
  toFun s := match s with
    | .bnd q => .inl q
    | .rd q r f b s y z => .inr (.inl (q, r, f, b, s, y, z))
    | .lf q mi y mq ws mv p wf r => .inr (.inr (q, mi, y, mq, ws, mv, p, wf, r))
  invFun s := match s with
    | .inl q => .bnd q
    | .inr (.inl (q, r, f, b, s, y, z)) => .rd q r f b s y z
    | .inr (.inr (q, mi, y, mq, ws, mv, p, wf, r)) => .lf q mi y mq ws mv p wf r
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with q | ⟨q, r, f, b, s, y, z⟩ | ⟨q, mi, y, mq, ws, mv, p, wf, r⟩ <;> rfl

instance (Q : Type) [Fintype Q] (K : ℕ) : Fintype (St Q K) := Fintype.ofEquiv _ (St.equiv Q K).symm

/-! ## The machine -/

def eff (m : Move) (z : Bool) : Move := if z = true ∧ m = Move.left then Move.stay else m

theorem eff_apply (m : Move) (h : ℕ) : (eff m (decide (h = 0))).apply h = m.apply h := by
  unfold eff
  split_ifs with h1
  · obtain ⟨h1, rfl⟩ := h1
    simp at h1; subst h1; rfl
  · rfl

theorem eff_left {m : Move} {z : Bool} (h : eff m z = Move.left) : m = Move.left ∧ z = false := by
  unfold eff at h
  by_cases h1 : z = true ∧ m = Move.left
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h; subst h; refine ⟨rfl, ?_⟩; cases z <;> simp_all

def rnext {K : ℕ} (r : Fin (3 * K + 1)) : Fin (3 * K + 1) :=
  if h : r.1 + 1 < 3 * K + 1 then ⟨r.1 + 1, h⟩ else ⟨0, by omega⟩

def rprev {K : ℕ} (r : Fin (3 * K + 1)) : Fin (3 * K + 1) := ⟨r.1 - 1, by omega⟩

def rlast (K : ℕ) : Fin (3 * K + 1) := ⟨3 * K, by omega⟩

def rdGo {Q : Type} {K : ℕ} (q : Q) (r : Fin (3 * K + 1)) (first : Bool) (buf : Sym)
    (stg : Fin K → Stage) (sym : Fin K → Sym) (z : Fin K → Bool) : St Q K :=
  .rd q (rnext r) (first && decide (r.1 + 1 < 3 * K + 1)) buf stg sym z

variable (M : NTM Bool)

def pdelta : St M.Q M.K → Sym → Sym → Sym → St M.Q M.K × Sym × Sym × Move × Move × Move
  | .bnd q, _, sw, sq =>
    (.rd q ⟨0, by omega⟩ true none (fun _ => .nf) (fun _ => none) (fun _ => false), sw, sq,
      .stay, .stay, .stay)
  | .rd q r first buf stg sym z, s, sw, sq =>
    match roleOf M.K r.1 with
    | .flag =>
      if (∀ i, stg i = .done) ∧ first = false then
        (.lf (M.delta q s sym sq).1 (M.delta q s sym sq).2.1 (M.delta q s sym sq).2.2.2.1
          (M.delta q s sym sq).2.2.2.2 (fun i => ((M.delta q s sym sq).2.2.1 i).1)
          (fun i => eff ((M.delta q s sym sq).2.2.1 i).2 (z i)) (fun _ => false) false (rlast M.K),
          sw, sq, .stay, .left, .stay)
      else (rdGo q r first sw stg sym z, some first, sq, .stay, .right, .stay)
    | .d _ => (rdGo q r first sw stg sym z, sw, sq, .stay, .right, .stay)
    | .a i =>
      if sw = some true ∨ (first = true ∧ sw = none) then
        (rdGo q r first sw (Function.update stg i .here) (Function.update sym i buf)
          (Function.update z i first), some true, sq, .stay, .right, .stay)
      else (rdGo q r first sw (if stg i = .here then Function.update stg i .prev else stg) sym z,
        some false, sq, .stay, .right, .stay)
    | .c i =>
      if stg i = .prev then
        (rdGo q r first sw (Function.update stg i .done) sym z, some true, sq, .stay, .right, .stay)
      else (rdGo q r first sw stg sym z, sw, sq, .stay, .right, .stay)
  | .lf q mi y mq ws mv pend wf r, _, sw, sq =>
    match roleOf M.K r.1 with
    | .flag =>
      if sw = some true then (.bnd q, sw, y, mi, .stay, mq)
      else (.lf q mi y mq ws mv pend false (rlast M.K), sw, sq, .stay, .left, .stay)
    | .c i =>
      if sw = some true then
        (.lf q mi y mq ws mv (Function.update pend i (decide (mv i = .right))) false (rprev r),
          some false, sq, .stay, .left, .stay)
      else (.lf q mi y mq ws mv pend false (rprev r), sw, sq, .stay, .left, .stay)
    | .a i =>
      if sw = some true then
        (.lf q mi y mq ws mv (Function.update pend i (decide (mv i = .left))) true (rprev r),
          some (decide (mv i = .stay)), sq, .stay, .left, .stay)
      else if pend i = true then
        (.lf q mi y mq ws mv (Function.update pend i false) false (rprev r), some true, sq,
          .stay, .left, .stay)
      else (.lf q mi y mq ws mv pend false (rprev r), sw, sq, .stay, .left, .stay)
    | .d i =>
      (.lf q mi y mq ws mv pend false (rprev r), if wf = true then ws i else sw, sq,
        .stay, .left, .stay)

/-- The one-tape machine. -/
def toPOTM : POTM where
  Q := St M.Q M.K
  fintypeQ := by haveI := M.fintypeQ; infer_instance
  start := .bnd M.start
  kind s := match s with
    | .bnd q => M.kind q
    | _ => .compute
  delta := pdelta M
  onFlip s b := match s with
    | .bnd q => .bnd (M.onFlip q b)
    | s => s
  onAnswer s b := match s with
    | .bnd q => .bnd (M.onAnswer q b)
    | s => s

/-! ## Runs of compute steps -/

theorem potm_step (M' : POTM) (x : List Bool) (c' : Cfg M') {q' : M'.Q} {w y : Sym} {mi mw mq : Move}
    (h : M'.delta c'.q (x[c'.inHead]?) (readT c'.work c'.workHead) (readT c'.qry c'.qryHead) =
      (q', w, y, mi, mw, mq)) :
    stepCompute M' x c' = ⟨q', mi.apply c'.inHead, writeT c'.work c'.workHead w, mw.apply c'.workHead,
      writeT c'.qry c'.qryHead y, mq.apply c'.qryHead⟩ := by
  unfold stepCompute; rw [h]

/-- `n` compute steps lead from `c` to `d`. -/
def CRun (M' : POTM) (x : List Bool) : ℕ → Cfg M' → Cfg M' → Prop
  | 0, c, d => c = d
  | n + 1, c, d => M'.kind c.q = .compute ∧ CRun M' x n (stepCompute M' x c) d

theorem CRun.trans {M' : POTM} {x : List Bool} :
    ∀ {a b : ℕ} {c d e : Cfg M'}, CRun M' x a c d → CRun M' x b d e → CRun M' x (a + b) c e := by
  intro a
  induction a with
  | zero => intro b c d e h1 h2; cases h1; simpa using h2
  | succ a ih =>
    intro b c d e h1 h2
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨h1.1, ih h1.2 h2⟩

/-! ## The representation of a configuration at a step boundary -/

section Rep

variable {M}

/-- The tape of reader A's machine represents the `K` tapes and heads of `c`. -/
def TapeRep (c : M.Cfg) (f : ℕ → Sym) : Prop :=
  (∀ (i : Fin M.K) (j : ℕ), f ((3 * M.K + 1) * j + (3 * i.1 + 1)) = rd (c.work i) j) ∧
  (∀ (i : Fin M.K) (j : ℕ), (f ((3 * M.K + 1) * j + (3 * i.1 + 2)) = some true ∨
      (j = 0 ∧ f ((3 * M.K + 1) * j + (3 * i.1 + 2)) = none)) ↔ c.workHead i = j) ∧
  (∀ (i : Fin M.K) (j : ℕ), f ((3 * M.K + 1) * j + (3 * i.1 + 3)) ≠ some true) ∧
  (∀ j : ℕ, j ≠ 0 → f ((3 * M.K + 1) * j + 0) ≠ some true)

/-- The boundary relation. -/
def Rep (c : M.Cfg) (c' : Cfg (toPOTM M)) : Prop :=
  c'.q = St.bnd c.q ∧ c'.inHead = c.inHead ∧ c'.workHead = 0 ∧ readT c'.qry = readT c.qry ∧
  c'.qryHead = c.qryHead ∧ TapeRep c (readT c'.work)

/-- The super-cell where the right sweep turns. -/
def Jc (c : M.Cfg) : ℕ := max 1 (Finset.univ.sup fun i => c.workHead i + 2)

theorem Jc_pos (c : M.Cfg) : 1 ≤ Jc c := le_max_left _ _

theorem Jc_ge (c : M.Cfg) (i : Fin M.K) : c.workHead i + 2 ≤ Jc c :=
  le_trans (Finset.le_sup (f := fun i => c.workHead i + 2) (Finset.mem_univ i)) (le_max_right _ _)

theorem Jc_exists (c : M.Cfg) {j : ℕ} (hj : j < Jc c) (h1 : j ≠ 0) : ∃ i, j < c.workHead i + 2 := by
  by_contra h
  push_neg at h
  have : Jc c ≤ j := max_le (by omega) (Finset.sup_le fun i _ => h i)
  omega

theorem Jc_le (c : M.Cfg) {B : ℕ} (h : ∀ i, c.workHead i ≤ B) : Jc c ≤ B + 2 :=
  max_le (by omega) (Finset.sup_le fun i _ => by have := h i; omega)

end Rep

end Machine4
