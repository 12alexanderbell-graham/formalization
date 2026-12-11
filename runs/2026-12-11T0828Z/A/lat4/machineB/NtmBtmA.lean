import Machine4.BDefs

/-!
# Writer N, part A: the machine `NB.toB M` (a `BTM` simulating an `NTM` run on `bEnc w`), views of
configurations, and generic lemmas on `BTM` runs.

Layout of `toB M` (`M.K + 2` one-way work tapes over `Option (G Γ)`, `G Γ = Γ ⊕ (Option Bool × Bool × Bool)`):
* tapes `wi i` (`i < M.K`): the `NTM`'s work tape `i`, symbols `s.map inl`;
* tape `iI`: a copy of the bit string `bEnc w` (cells `inr (some b, false, false)`), the `NTM`'s input tape;
* tape `iQ`: the `NTM`'s query tape, cell `j` holding `(symbol, j = 0, head mark)` (read through `dq`).
Reader B's query tape is blank with head at cell 0 whenever an `NTM` step is simulated.

Phases: `cp`/`cp1`/`cp2` copy `w` onto tape `iI` (three bits per symbol), `rc`/`r1`/`r2` bring that head back to
cell 0 (moving reader B's input head back in step, until it reads the blank at cell `-1`), the last step marks
cell 0 of tape `iQ`; `sim q` simulates the `NTM` state `q` (a compute step is one step); a query is a macro: mark the
query head cell, go left to cell 0 (`gl`), scan right decoding three bits into one symbol of reader B's query
tape (`s0`/`s1`/`s2`), ask at the first blank, go left to cell 0 again, go right to the head mark (`gr`), unmark.
-/

noncomputable section

namespace Machine4

namespace NB

open ReaderLat4A (Move Kind)

abbrev BS := ReaderLat4B.Sym

/-- The alphabet of `toB M`. -/
abbrev G (Γ : Type) := Γ ⊕ (Option Bool × Bool × Bool)

variable {Γ : Type}

def decW : Option (G Γ) → Option Γ
  | some (.inl g) => some g
  | _ => none

def decI : Option (G Γ) → Option Bool
  | some (.inr t) => t.1
  | _ => none

def dq : Option (G Γ) → Option Bool × Bool × Bool
  | some (.inr t) => t
  | _ => (none, false, false)

def eq3 (t : Option Bool × Bool × Bool) : Option (G Γ) := some (.inr t)

def bitc (b : Bool) : G Γ := .inr (some b, false, false)

theorem decW_map (s : Option Γ) : decW (s.map Sum.inl) = s := by cases s <;> rfl

theorem dq_eq3 (t : Option Bool × Bool × Bool) : dq (eq3 (Γ := Γ) t) = t := rfl

theorem decI_map (o : Option Bool) : decI (o.map (bitc (Γ := Γ))) = o := by cases o <;> rfl

/-- The three bits of a symbol of reader B. -/
def b3 : BS → Bool × Bool × Bool
  | .zero => (false, false, false)
  | .one => (false, false, true)
  | .sep => (false, true, false)
  | .neg => (false, true, true)
  | .blank => (true, false, false)

theorem cB_eq (s : BS) : cB s = [(b3 s).1, (b3 s).2.1, (b3 s).2.2] := by cases s <;> rfl

/-- The states of `toB M`. -/
inductive St (Q : Type)
  | cp
  | cp1 (b c : Bool)
  | cp2 (c : Bool)
  | rc
  | r1
  | r2
  | sim (q : Q)
  | gl (q : Q) (ret : Option Bool)
  | s0 (q : Q)
  | s1 (q : Q) (a : Bool)
  | s2 (q : Q) (a b : Bool)
  | gr (q : Q) (b : Bool)
  deriving Fintype

def wi {K : ℕ} (i : Fin K) : Fin (K + 2) := ⟨i.1, by omega⟩

def iI (K : ℕ) : Fin (K + 2) := ⟨K, by omega⟩

def iQ (K : ℕ) : Fin (K + 2) := ⟨K + 1, by omega⟩

/-- Write `s` and move `m` on tape `i0`, rewrite the scanned symbol and stay on every other tape. -/
def act1 {α : Type} {K : ℕ} (r : Fin K → Option α) (i0 : Fin K) (s : Option α) (m : Move) :
    Fin K → Option α × Move := fun i => if i = i0 then (s, m) else (r i, .stay)

/-- After going left to cell 0: scan (before the query) or go to the head mark (after it). -/
def glNext {Q : Type} (q : Q) : Option Bool → St Q
  | none => .s0 q
  | some b => .gr q b

variable (M : NTM Γ)

/-- The tape actions of a simulated compute step. -/
def simW (r : Fin (M.K + 2) → Option (G Γ))
    (d : M.Q × Move × (Fin M.K → Option Γ × Move) × Option Bool × Move) :
    Fin (M.K + 2) → Option (G Γ) × Move := fun j =>
  if h : j.1 < M.K then (((d.2.2.1 ⟨j.1, h⟩).1).map Sum.inl, (d.2.2.1 ⟨j.1, h⟩).2)
  else if j.1 = M.K then (r j, d.2.1)
  else (eq3 (d.2.2.2.1, (dq (r j)).2.1, false), d.2.2.2.2)

/-- The `NTM`'s transition on the decoded symbols. -/
def dres (q : M.Q) (r : Fin (M.K + 2) → Option (G Γ)) :
    M.Q × Move × (Fin M.K → Option Γ × Move) × Option Bool × Move :=
  M.delta q (decI (r (iI M.K))) (fun i => decW (r (wi i))) (dq (r (iQ M.K))).1

def simDelta (q : M.Q) (r : Fin (M.K + 2) → Option (G Γ)) : BAct (G Γ) (M.K + 2) (St M.Q) :=
  match M.kind q with
  | .accept => .halt true
  | .reject => .halt false
  | .flip => .flip (fun b => .sim (M.onFlip q b))
  | .query => .step (.gl q none)
      (act1 r (iQ M.K) (eq3 ((dq (r (iQ M.K))).1, (dq (r (iQ M.K))).2.1, true)) .stay) .blank .stay .stay
  | .compute => .step (.sim (dres M q r).1) (simW M r (dres M q r)) .blank .stay .stay

def scanD (q : M.Q) (r : Fin (M.K + 2) → Option (G Γ)) (k : Bool → St M.Q) : BAct (G Γ) (M.K + 2) (St M.Q) :=
  match (dq (r (iQ M.K))).1 with
  | none => .ask (fun b => .gl q (some b))
  | some a => .step (k a) (act1 r (iQ M.K) (r (iQ M.K)) .right) .blank .stay .stay

def bdelta : St M.Q → BS → (Fin (M.K + 2) → Option (G Γ)) → BS → BAct (G Γ) (M.K + 2) (St M.Q)
  | .cp, a, r, _ =>
    if a = .blank then .step .rc (act1 r (iI M.K) (r (iI M.K)) .stay) .blank .left .stay
    else .step (.cp1 (b3 a).2.1 (b3 a).2.2) (act1 r (iI M.K) (some (bitc (b3 a).1)) .right) .blank .stay .stay
  | .cp1 b c, _, r, _ => .step (.cp2 c) (act1 r (iI M.K) (some (bitc b)) .right) .blank .stay .stay
  | .cp2 c, _, r, _ => .step .cp (act1 r (iI M.K) (some (bitc c)) .right) .blank .right .stay
  | .rc, a, r, _ =>
    if a = .blank then .step (.sim M.start) (act1 r (iQ M.K) (eq3 (none, true, false)) .stay) .blank .stay .stay
    else .step .r1 (act1 r (iI M.K) (r (iI M.K)) .left) .blank .left .stay
  | .r1, _, r, _ => .step .r2 (act1 r (iI M.K) (r (iI M.K)) .left) .blank .stay .stay
  | .r2, _, r, _ => .step .rc (act1 r (iI M.K) (r (iI M.K)) .left) .blank .stay .stay
  | .sim q, _, r, _ => simDelta M q r
  | .gl q o, _, r, _ =>
    if (dq (r (iQ M.K))).2.1 then .step (glNext q o) (act1 r (iQ M.K) (r (iQ M.K)) .stay) .blank .stay .stay
    else .step (.gl q o) (act1 r (iQ M.K) (r (iQ M.K)) .left) .blank .stay .stay
  | .s0 q, _, r, _ => scanD M q r (fun a => .s1 q a)
  | .s1 q a, _, r, _ => scanD M q r (fun b => .s2 q a b)
  | .s2 q a b, _, r, _ =>
    match (dq (r (iQ M.K))).1 with
    | none => .ask (fun b => .gl q (some b))
    | some c => .step (.s0 q) (act1 r (iQ M.K) (r (iQ M.K)) .right) (dec3 a b c) .stay .right
  | .gr q b, _, r, _ =>
    if (dq (r (iQ M.K))).2.2 then
      .step (.sim (M.onAnswer q b))
        (act1 r (iQ M.K) (eq3 ((dq (r (iQ M.K))).1, (dq (r (iQ M.K))).2.1, false)) .stay) .blank .stay .stay
    else .step (.gr q b) (act1 r (iQ M.K) (r (iQ M.K)) .right) .blank .stay .stay

/-- The simulating machine. -/
abbrev toB : BTM (G Γ) where
  K := M.K + 2
  Q := St M.Q
  fintypeQ := by haveI := M.fintypeQ; infer_instance
  init := .cp
  δ := bdelta M

/-! ## Views of configurations (tapes as functions) -/

/-- A configuration seen through `rd`. -/
structure View (Γ' : Type) (K : ℕ) (Q : Type) where
  st : Q
  ip : ℤ
  tp : Fin K → ℕ → Option Γ'
  wh : Fin K → ℕ
  qt : ℤ → BS
  qp : ℤ

def view {Γ' : Type} {M' : BTM Γ'} (c : M'.Cfg) : View Γ' M'.K M'.Q :=
  ⟨c.st, c.ip, fun i => rd (c.work i), c.wh, c.qt, c.qp⟩

/-! ## Generic lemmas -/

theorem rd_wr {Γ' : Type} (t : List (Option Γ')) (i : ℕ) (s : Option Γ') (j : ℕ) :
    rd (wr t i s) j = if j = i then s else rd t j := by
  unfold rd wr
  by_cases hi : i < t.length
  · rw [if_pos hi, List.getElem?_set]
    by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [Ne.symm hji, hji]
  · rw [if_neg hi]
    by_cases hji : j = i
    · subst hji
      rw [List.getElem?_append_right (by simp; omega)]
      simp
      rw [show j - (t.length + (j - t.length)) = 0 by omega]
      rfl
    · rw [if_neg hji]
      by_cases hjl : j < t.length
      · rw [List.append_assoc, List.getElem?_append_left hjl]
      · rw [List.append_assoc, List.getElem?_append_right (by omega)]
        have h1 : t[j]? = none := List.getElem?_eq_none (by omega)
        rw [h1]
        rcases Nat.lt_or_gt_of_ne hji with h | h
        · rw [List.getElem?_append_left (by simp; omega)]
          simp [List.getElem?_replicate]
          split_ifs <;> rfl
        · rw [List.getElem?_append_right (by simp; omega)]
          simp
          try rw [List.getElem?_eq_none (by simp; omega)]
          try rfl

theorem rd_nil {Γ' : Type} : rd ([] : List (Option Γ')) = fun _ => none := by
  funext j; rfl

theorem upd_self {α : Type} (f : ℕ → α) (h : ℕ) : (fun j => if j = h then f h else f j) = f := by
  funext j; split_ifs with hj <;> simp [hj]

variable {Γ' : Type} {M' : BTM Γ'} (w : List BS)

/-- `n` deterministic steps lead from `c` to `d`. -/
def DRun (M' : BTM Γ') (w : List BS) : ℕ → M'.Cfg → M'.Cfg → Prop
  | 0, c, d => c = d
  | n + 1, c, d => ∃ c1, M'.next w c = .det c1 ∧ DRun M' w n c1 d

theorem DRun.trans : ∀ {a b : ℕ} {c d e : M'.Cfg}, DRun M' w a c d → DRun M' w b d e → DRun M' w (a + b) c e := by
  intro a
  induction a with
  | zero => intro b c d e h1 h2; cases h1; simpa using h2
  | succ a ih =>
    intro b c d e h1 h2
    obtain ⟨c1, h, h1'⟩ := h1
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨c1, h, ih h1' h2⟩

theorem DRun.one {c c1 : M'.Cfg} (h : M'.next w c = .det c1) : DRun M' w 1 c c1 := ⟨c1, h, rfl⟩

theorem DRun.pOut (O : List BS → ℝ) (t : Bool) :
    ∀ {n : ℕ} {c d : M'.Cfg}, DRun M' w n c d → ∀ f, M'.pOut w O t (n + f) c = M'.pOut w O t f d := by
  intro n
  induction n with
  | zero => intro c d h f; cases h; simp
  | succ n ih =>
    intro c d h f
    obtain ⟨c1, hn, h'⟩ := h
    rw [show n + 1 + f = (n + f) + 1 by omega, BTM.pOut, hn]
    exact ih h' f

theorem DRun.haltsBy : ∀ {n : ℕ} {c d : M'.Cfg}, DRun M' w n c d → ∀ f, (M'.haltsBy w (n + f) c ↔ M'.haltsBy w f d) := by
  intro n
  induction n with
  | zero => intro c d h f; cases h; simp
  | succ n ih =>
    intro c d h f
    obtain ⟨c1, hn, h'⟩ := h
    rw [show n + 1 + f = (n + f) + 1 by omega, BTM.haltsBy, hn]
    exact ih h' f

/-- One `step` action, through views. -/
theorem next_step {c : M'.Cfg} {V : View Γ' M'.K M'.Q} (hV : view c = V) {q' : M'.Q}
    {wv : Fin M'.K → Option Γ' × Move} {b : BS} {mi mq : ReaderLat4B.Mv}
    (h : M'.δ V.st (ReaderLat4B.inputTape w V.ip) (fun i => V.tp i (V.wh i)) (V.qt V.qp) = .step q' wv b mi mq) :
    ∃ c1, M'.next w c = .det c1 ∧ view c1 = ⟨q', V.ip + mi.val, fun i j => if j = V.wh i then (wv i).1 else V.tp i j,
      fun i => (wv i).2.apply (V.wh i), Function.update V.qt V.qp b, V.qp + mq.val⟩ := by
  subst hV
  refine ⟨(⟨q', c.ip + mi.val, fun i => wr (c.work i) (c.wh i) (wv i).1,
    fun i => (wv i).2.apply (c.wh i), Function.update c.qt c.qp b, c.qp + mq.val⟩ : M'.Cfg), ?_, ?_⟩
  · unfold BTM.next
    simp only [view] at h
    rw [h]
  · simp only [view, View.mk.injEq, true_and, and_true]
    funext i j
    rw [rd_wr]
    by_cases hj : j = c.wh i <;> simp [hj]

end NB

end Machine4
