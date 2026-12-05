import Closure.StackMachine
import Closure.TM2Keep

/-!
# Indicator of a list of naturals (general tool for target O; run 2026-12-05T0228Z)

An approximation algorithm of reader A or C returns a LIST of vertices, possibly with repeats; its size is the size of
the list's `toFinset`. This machine turns the list (reader A's / C's flagged binary `true :: frame v.bits` items, the
whole list pair-coded with `TM2Keep.enc` and followed by `[false, false]`) and `n` (OpenAI's `frame n.bits`, followed
by a rest of length at least `n`) into the indicator word `(List.range n).map (· ∈ l)`. A counting checker (`VCHPop`)
then compares `|toFinset l|` (the `true` count) with `n`.

Stacks (`Fin 8`): 0 input, 1 list (reversed), 2 list, 3 `R` (bits of a frame), 4 `A` (Horner accumulator, unary),
5 `B` (Horner scratch), 6 the bitmap (the output), 7 scratch. Phases: read the pair-coded list; restore its order;
frame of `n` and Horner (unary `n` on `A`); drain the rest; `n` falses on the bitmap; per item: frame, Horner (unary
`v`), move `v` bitmap entries aside, set the next one, move them back. Typed domain: every item below `n`, rest at
least `n` long, so every unary count is at most the input length.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IndM

/-! ## Typed `StackMachine.computable` (copy of `UGA.computableT`) -/

section Typed
variable {K : Type} [Fintype K] [DecidableEq K] {Q : Type} [Fintype Q] [DecidableEq Q]

noncomputable def computableT {α β : Type} (ea : α → List Bool) (eb : β → List Bool) (f : α → β)
    (M : Spec K Q) (q₀ : Q) (k₀ k₁ : K) (p : Polynomial ℕ)
    (h : ∀ a, ∃ t ≤ p.eval (ea a).length, Runs M (.run q₀ (Function.update (fun _ => []) k₀ (ea a)))
      (.done (Function.update (fun _ => []) k₁ (eb (f a)))) t) :
    Turing.TM2ComputableInPolyTime ea eb f where
  tm := tm M q₀ k₀ k₁
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := p
  outputsFun a := by
    refine ⟨⟨Classical.choose (h a), ?_⟩, ?_⟩
    · simp only [Option.map_some]
      have e1 : (List.map (Equiv.refl Bool).invFun (ea a) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₀)) = ea a := List.map_id _
      have e2 : (List.map (Equiv.refl Bool).invFun (eb (f a)) :
          List ((tm M q₀ k₀ k₁).Γ (tm M q₀ k₀ k₁).k₁)) = eb (f a) := List.map_id _
      rw [e1, e2, init_eq, halt_eq]
      have := (Classical.choose_spec (h a)).2
      unfold Runs at this
      exact (tm2_iter M _ _).trans (congrArg (Option.map emb) this)
    · have hm : ∀ l : List Bool, l.map (Equiv.refl Bool).invFun = l := fun l => List.map_id l
      simpa only [hm] using (Classical.choose_spec (h a)).1

end Typed

/-! ## Words -/

/-- OpenAI's `frame` (= reader A's `encNat` of a number's bits). -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

/-- A list of naturals: `true :: frame v.bits` per item, then `false` (reader A's `encList encNat`). -/
def Lw (l : List ℕ) : List Bool := (l.flatMap fun a => true :: frm a.bits) ++ [false]

/-- The typed domain. -/
structure In where
  l : List ℕ
  n : ℕ
  rest : List Bool
  lt : ∀ a ∈ l, a < n
  big : n ≤ rest.length

def In.enc (x : In) : List Bool := TM2Keep.enc (Lw x.l) ++ [false, false] ++ frm x.n.bits ++ x.rest

/-- The indicator word. -/
def ind (l : List ℕ) (n : ℕ) : List Bool := (List.range n).map fun i => decide (i ∈ l)

def In.out (x : In) : List Bool := ind x.l x.n

/-! ## The machine -/

inductive IQ
  | c0 | c1 | c2 | r1 | fA (s : Bool) | fB (s : Bool) | hR (s : Bool) | db (s d : Bool) | ad (s d : Bool)
  | cb (s : Bool) | dr | bm | nx | mk0 | mk1 | st | rs
  deriving DecidableEq, Fintype

def Pk (k : Fin 8) (l : List Bool) : Fin 8 → List Bool := fun j => if j = k then l else []
def Pk0 : Fin 8 → List Bool := fun _ => []

def spec : Spec (Fin 8) IQ where
  rd q := match q with
    | .c0 | .c1 | .c2 | .dr | .fA false | .fB false => some 0
    | .r1 => some 1
    | .fA true | .fB true | .nx => some 2
    | .hR _ => some 3
    | .db _ _ | .bm | .mk0 => some 4
    | .ad _ _ => none
    | .cb _ => some 5
    | .mk1 | .st => some 6
    | .rs => some 7
  δ q o := match q, o with
    | .c0, some true => some (.c1, Pk0)
    | .c0, _ => some (.c2, Pk0)
    | .c1, some b => some (.c0, Pk 1 [b])
    | .c1, none => some (.c0, Pk0)
    | .c2, _ => some (.r1, Pk0)
    | .r1, some b => some (.r1, Pk 2 [b])
    | .r1, none => some (.fA false, Pk0)
    | .fA s, some true => some (.fB s, Pk0)
    | .fA s, _ => some (.hR s, Pk0)
    | .fB s, some b => some (.fA s, Pk 3 [b])
    | .fB s, none => some (.hR s, Pk0)
    | .hR s, some d => some (.db s d, Pk0)
    | .hR false, none => some (.dr, Pk0)
    | .hR true, none => some (.mk0, Pk0)
    | .db s d, some _ => some (.db s d, Pk 5 [true, true])
    | .db s d, none => some (.ad s d, Pk0)
    | .ad s d, _ => some (.cb s, if d then Pk 5 [true] else Pk0)
    | .cb s, some _ => some (.cb s, Pk 4 [true])
    | .cb s, none => some (.hR s, Pk0)
    | .dr, some _ => some (.dr, Pk0)
    | .dr, none => some (.bm, Pk0)
    | .bm, some _ => some (.bm, Pk 6 [false])
    | .bm, none => some (.nx, Pk0)
    | .nx, some true => some (.fA true, Pk0)
    | .nx, _ => none
    | .mk0, some _ => some (.mk1, Pk0)
    | .mk0, none => some (.st, Pk0)
    | .mk1, some x => some (.mk0, Pk 7 [x])
    | .mk1, none => some (.mk0, Pk0)
    | .st, _ => some (.rs, Pk 6 [true])
    | .rs, some x => some (.rs, Pk 6 [x])
    | .rs, none => some (.nx, Pk0)

/-! ## Runs with a step bound -/

def RL (c c' : Cfg (Fin 8) IQ) (T : ℕ) : Prop := ∃ t ≤ T, Runs spec c c' t

theorem RL.trans {a b c : Cfg (Fin 8) IQ} {T₁ T₂ : ℕ} (h1 : RL a b T₁) (h2 : RL b c T₂) : RL a c (T₁ + T₂) := by
  obtain ⟨t1, ht1, h1⟩ := h1; obtain ⟨t2, ht2, h2⟩ := h2; exact ⟨_, by omega, h1.trans h2⟩

theorem RL.refl (a : Cfg (Fin 8) IQ) : RL a a 0 := ⟨0, le_rfl, Runs.refl _ _⟩

theorem RL.single {a b : Cfg (Fin 8) IQ} (h : step spec a = some b) : RL a b 1 := ⟨1, le_rfl, Runs.single h⟩

theorem RL.mono {a b : Cfg (Fin 8) IQ} {T T' : ℕ} (h : RL a b T) (e : T ≤ T') : RL a b T' := by
  obtain ⟨t, ht, h⟩ := h; exact ⟨t, by omega, h⟩

theorem RL.cast {a b b' : Cfg (Fin 8) IQ} {T : ℕ} (h : RL a b T) (e : b = b') : RL a b' T := e ▸ h

macro "cs" : tactic => `(tactic| (
  apply RL.single
  simp [step, popS, spec, Pk, Pk0, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [Pk, Pk0])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true

/-! ## Phase c: read the pair-coded list -/

theorem ph_c (s1 s2 s3 s4 s5 s6 s7 : List Bool) (s0 : List Bool) : ∀ (x : List Bool) (s1 : List Bool),
    RL (.run .c0 ![TM2Keep.enc x ++ [false, false] ++ s0, s1, s2, s3, s4, s5, s6, s7])
      (.run .r1 ![s0, x.reverse ++ s1, s2, s3, s4, s5, s6, s7]) (2 * x.length + 2)
  | [], s1 => by
    simp only [TM2Keep.enc, List.flatMap_nil, List.nil_append, List.cons_append, List.reverse_nil,
      List.length_nil]
    exact RL.mono (RL.trans (b := .run .c2 ![false :: s0, s1, s2, s3, s4, s5, s6, s7]) (by cs) (by cs)) (by simp)
  | b :: x, s1 => by
    have h := ph_c s1 s2 s3 s4 s5 s6 s7 s0 x (b :: s1)
    have e : TM2Keep.enc (b :: x) ++ [false, false] ++ s0 = true :: b :: (TM2Keep.enc x ++ [false, false] ++ s0) := by
      simp [TM2Keep.enc]
    rw [e]
    refine RL.mono (((RL.trans (b := .run .c1 ![b :: (TM2Keep.enc x ++ [false, false] ++ s0), s1, s2, s3, s4, s5,
      s6, s7]) (by cs) (by cs)).trans h).cast (by simp)) (by simp; omega)

theorem ph_r1 (s0 s3 s4 s5 s6 s7 : List Bool) : ∀ (y s2 : List Bool),
    RL (.run .r1 ![s0, y, s2, s3, s4, s5, s6, s7])
      (.run (.fA false) ![s0, [], y.reverse ++ s2, s3, s4, s5, s6, s7]) (y.length + 1)
  | [], s2 => by cs
  | b :: y, s2 => by
    have h := ph_r1 s0 s3 s4 s5 s6 s7 y (b :: s2)
    refine RL.mono ((RL.trans (by cs) h).cast (by simp)) (by simp; omega)

/-! ## Frames and Horner's rule -/

/-- A frame read from stack 0 (`s = false`) or stack 2 (`s = true`): its bits onto `R`. -/
def put (s : Bool) (w s0 s2 : List Bool) : List Bool × List Bool := if s then (s0, w) else (w, s2)

theorem ph_frame (s : Bool) (s1 s4 s5 s6 s7 : List Bool) : ∀ (bs s0 s2 s3 : List Bool),
    RL (.run (.fA s) ![(put s (frm bs ++ (if s then s2 else s0)) s0 s2).1, s1,
        (put s (frm bs ++ (if s then s2 else s0)) s0 s2).2, s3, s4, s5, s6, s7])
      (.run (.hR s) ![s0, s1, s2, bs.reverse ++ s3, s4, s5, s6, s7]) (2 * bs.length + 1)
  | [], s0, s2, s3 => by cases s <;> simp only [put, frm, if_true, if_false] <;> cs
  | b :: bs, s0, s2, s3 => by
    have h := ph_frame s s1 s4 s5 s6 s7 bs s0 s2 (b :: s3)
    cases s
    · simp only [put, frm, if_false, Bool.false_eq_true, List.cons_append] at h ⊢
      refine RL.mono (((RL.trans (b := .run (.fB false) ![b :: (frm bs ++ s0), s1, s2, s3, s4, s5, s6, s7])
        (by cs) (by cs)).trans h).cast (by simp)) (by simp; omega)
    · simp only [put, frm, if_true, List.cons_append] at h ⊢
      refine RL.mono (((RL.trans (b := .run (.fB true) ![s0, s1, b :: (frm bs ++ s2), s3, s4, s5, s6, s7])
        (by cs) (by cs)).trans h).cast (by simp)) (by simp; omega)

def horner (v : ℕ) (ds : List Bool) : ℕ := ds.foldl (fun v d => 2 * v + d.toNat) v

theorem horner_ge : ∀ (ds : List Bool) (v : ℕ), v ≤ horner v ds
  | [], v => le_rfl
  | d :: ds, v => by
    simp only [horner, List.foldl_cons]
    exact le_trans (by omega) (horner_ge ds (2 * v + d.toNat))

theorem horner_bits (n : ℕ) : horner 0 n.bits.reverse = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [horner]
  | bit b n h ih =>
    rw [Nat.bits_append_bit _ _ h, List.reverse_cons]
    simp only [horner, List.foldl_append, List.foldl_cons, List.foldl_nil] at ih ⊢
    rw [ih]; cases b <;> simp [Nat.bit] <;> omega

theorem ph_db (s d : Bool) (s0 s1 s2 s3 s6 s7 : List Bool) : ∀ (a b : ℕ),
    RL (.run (.db s d) ![s0, s1, s2, s3, rep a, rep b, s6, s7])
      (.run (.ad s d) ![s0, s1, s2, s3, [], rep (b + 2 * a), s6, s7]) (a + 1)
  | 0, b => by cs
  | a + 1, b => by
    refine RL.mono ((RL.trans (b := .run (.db s d) ![s0, s1, s2, s3, rep a, rep (b + 2), s6, s7]) (by cs)
      (ph_db s d s0 s1 s2 s3 s6 s7 a (b + 2))).cast (by congr 2; ring_nf)) (by omega)

theorem ph_cb (s : Bool) (s0 s1 s2 s3 s6 s7 : List Bool) : ∀ (a b : ℕ),
    RL (.run (.cb s) ![s0, s1, s2, s3, rep a, rep b, s6, s7])
      (.run (.hR s) ![s0, s1, s2, s3, rep (a + b), [], s6, s7]) (b + 1)
  | a, 0 => by cs
  | a, b + 1 => by
    refine RL.mono ((RL.trans (b := .run (.cb s) ![s0, s1, s2, s3, rep (a + 1), rep b, s6, s7]) (by cs)
      (ph_cb s s0 s1 s2 s3 s6 s7 (a + 1) b)).cast (by congr 2; ring_nf)) (by omega)

theorem ph_digit (s d : Bool) (ds s0 s1 s2 s6 s7 : List Bool) (v : ℕ) :
    RL (.run (.hR s) ![s0, s1, s2, d :: ds, rep v, [], s6, s7])
      (.run (.hR s) ![s0, s1, s2, ds, rep (2 * v + d.toNat), [], s6, s7]) (3 * v + 5) := by
  have h1 : RL (.run (.hR s) ![s0, s1, s2, d :: ds, rep v, [], s6, s7])
      (.run (.ad s d) ![s0, s1, s2, ds, [], rep (2 * v), s6, s7]) (v + 2) :=
    RL.mono ((RL.trans (b := .run (.db s d) ![s0, s1, s2, ds, rep v, [], s6, s7]) (by cs)
      (ph_db s d s0 s1 s2 ds s6 s7 v 0)).cast (by simp)) (by omega)
  have h2 : RL (.run (.ad s d) ![s0, s1, s2, ds, [], rep (2 * v), s6, s7])
      (.run (.cb s) ![s0, s1, s2, ds, [], rep (2 * v + d.toNat), s6, s7]) 1 := by
    cases d
    · simp only [Bool.toNat_false, Nat.add_zero]; cs
    · simp only [Bool.toNat_true]; cs
  refine RL.mono (((h1.trans h2).trans (ph_cb s s0 s1 s2 ds s6 s7 0 (2 * v + d.toNat))).cast
    (by simp)) (by cases d <;> simp <;> omega)

theorem ph_horner (s : Bool) (s0 s1 s2 s6 s7 : List Bool) : ∀ (ds : List Bool) (v : ℕ),
    RL (.run (.hR s) ![s0, s1, s2, ds, rep v, [], s6, s7])
      (.run (.hR s) ![s0, s1, s2, [], rep (horner v ds), [], s6, s7])
      (ds.length * (3 * horner v ds + 5))
  | [], v => by simpa [horner] using RL.refl _
  | d :: ds, v => by
    have h1 := ph_digit s d ds s0 s1 s2 s6 s7 v
    have h2 := ph_horner s s0 s1 s2 s6 s7 ds (2 * v + d.toNat)
    have hv : 2 * v + d.toNat ≤ horner (2 * v + d.toNat) ds := horner_ge ds _
    refine RL.mono (h1.trans h2) ?_
    simp only [horner, List.foldl_cons, List.length_cons] at hv ⊢
    have : 3 * v + 5 ≤ 3 * List.foldl (fun v d => 2 * v + d.toNat) (2 * v + d.toNat) ds + 5 := by omega
    nlinarith

/-- A whole number: frame then Horner, `v` in unary on `A`. -/
theorem ph_num (s : Bool) (s0 s1 s2 s6 s7 : List Bool) (v : ℕ) :
    RL (.run (.fA s) ![(put s (frm v.bits ++ (if s then s2 else s0)) s0 s2).1, s1,
        (put s (frm v.bits ++ (if s then s2 else s0)) s0 s2).2, [], [], [], s6, s7])
      (.run (.hR s) ![s0, s1, s2, [], rep v, [], s6, s7]) (v.bits.length * (3 * v + 7) + 1) := by
  have h1 := ph_frame s s1 [] [] s6 s7 v.bits s0 s2 []
  have h2 := ph_horner s s0 s1 s2 s6 s7 v.bits.reverse 0
  rw [horner_bits] at h2
  simp only [List.append_nil, List.length_reverse] at h1 h2
  refine RL.mono (h1.trans (h2.cast (by rfl))) ?_
  nlinarith

/-! ## Drain, bitmap, marking -/

theorem ph_dr (s1 s2 s3 s4 s5 s6 s7 : List Bool) : ∀ (z : List Bool),
    RL (.run .dr ![z, s1, s2, s3, s4, s5, s6, s7]) (.run .bm ![[], s1, s2, s3, s4, s5, s6, s7]) (z.length + 1)
  | [] => by cs
  | b :: z => by
    refine RL.mono (RL.trans (by cs) (ph_dr s1 s2 s3 s4 s5 s6 s7 z)) (by simp; omega)

theorem ph_bm (s1 s2 s3 s5 s7 : List Bool) : ∀ (a : ℕ) (X : List Bool),
    RL (.run .bm ![[], s1, s2, s3, rep a, s5, X, s7])
      (.run .nx ![[], s1, s2, s3, [], s5, List.replicate a false ++ X, s7]) (a + 1)
  | 0, X => by cs
  | a + 1, X => by
    have h := ph_bm s1 s2 s3 s5 s7 a (false :: X)
    refine RL.mono ((RL.trans (by cs) h).cast ?_) (by omega)
    simp [List.replicate_succ']

theorem ph_mk (s2 : List Bool) : ∀ (a : ℕ) (X T : List Bool), a ≤ X.length →
    RL (.run .mk0 ![[], [], s2, [], rep a, [], X, T])
      (.run .st ![[], [], s2, [], [], [], X.drop a, (X.take a).reverse ++ T]) (2 * a + 1)
  | 0, X, T, _ => by cs
  | a + 1, [], T, h => by simp at h
  | a + 1, x :: X, T, h => by
    have h' := ph_mk s2 a X (x :: T) (by simp at h; omega)
    refine RL.mono (((RL.trans (b := .run .mk1 ![[], [], s2, [], rep a, [], x :: X, T]) (by cs) (by cs)).trans h').cast
      (by simp)) (by omega)

theorem ph_rs (s2 : List Bool) : ∀ (T X : List Bool),
    RL (.run .rs ![[], [], s2, [], [], [], X, T]) (.run .nx ![[], [], s2, [], [], [], T.reverse ++ X, []])
      (T.length + 1)
  | [], X => by cs
  | t :: T, X => by
    have h := ph_rs s2 T (t :: X)
    refine RL.mono ((RL.trans (by cs) h).cast (by simp)) (by simp; omega)

/-- Mark item `v`: the bitmap `X` gets `true` at `v`. -/
theorem ph_mark (s2 : List Bool) (v : ℕ) (X : List Bool) (hv : v < X.length) :
    RL (.run .mk0 ![[], [], s2, [], rep v, [], X, []])
      (.run .nx ![[], [], s2, [], [], [], X.set v true, []]) (3 * v + 3) := by
  have h1 := ph_mk s2 v X [] hv.le
  obtain ⟨x, Y, hY⟩ : ∃ x Y, X.drop v = x :: Y := by
    cases h : X.drop v with
    | nil => simp at h; omega
    | cons x Y => exact ⟨x, Y, rfl⟩
  rw [hY] at h1
  have h2 : RL (.run .st ![[], [], s2, [], [], [], x :: Y, (X.take v).reverse ++ []])
      (.run .rs ![[], [], s2, [], [], [], true :: Y, (X.take v).reverse]) 1 := by cs
  have h3 := ph_rs s2 (X.take v).reverse (true :: Y)
  refine RL.mono (((h1.trans h2).trans h3).cast ?_) ?_
  · congr 2
    simp only [List.reverse_reverse]
    have hd : X.drop (v + 1) = Y := by
      have : X.drop (v + 1) = (X.drop v).drop 1 := by simp [List.drop_drop]
      rw [this, hY]; rfl
    rw [List.set_eq_take_append_cons_drop, if_pos hv, hd]
  · simp only [List.length_reverse, List.length_take]; omega

/-! ## The items -/

def bnd (l : List ℕ) : ℕ := (l.map fun a => a.bits.length * (3 * a + 7) + 3 * a + 8).sum

theorem ph_items : ∀ (l : List ℕ) (X : List Bool), (∀ a ∈ l, a < X.length) →
    RL (.run .nx ![[], [], Lw l, [], [], [], X, []])
      (.done ![[], [], [], [], [], [], l.foldl (fun X a => X.set a true) X, []]) (bnd l + 1)
  | [], X, _ => by
    simp only [Lw, List.flatMap_nil, List.nil_append, List.foldl_nil]
    apply RL.single
    simp [step, popS, spec]
    funext k; fin_cases k <;> simp
  | a :: l, X, h => by
    have ha : a < X.length := h a (by simp)
    have h0 : RL (.run .nx ![[], [], Lw (a :: l), [], [], [], X, []])
        (.run (.fA true) ![[], [], frm a.bits ++ Lw l, [], [], [], X, []]) 1 := by
      simp only [Lw, List.flatMap_cons, List.cons_append, List.append_assoc]; cs
    have h1 := ph_num true [] [] (Lw l) X [] a
    simp only [put, if_true] at h1
    have h2 : RL (.run (.hR true) ![[], [], Lw l, [], rep a, [], X, []])
        (.run .mk0 ![[], [], Lw l, [], rep a, [], X, []]) 1 := by cs
    have h3 := ph_mark (Lw l) a X ha
    have h4 := ph_items l (X.set a true) (fun b hb => by simpa using h b (by simp [hb]))
    refine RL.mono ((((h0.trans h1).trans h2).trans h3).trans h4) ?_
    simp [bnd]; omega

/-! ## Correctness of the bitmap -/

theorem foldl_set (n : ℕ) : ∀ (l : List ℕ) (p : ℕ → Bool), (∀ a ∈ l, a < n) →
    l.foldl (fun X a => X.set a true) ((List.range n).map p) =
      (List.range n).map fun i => p i || decide (i ∈ l)
  | [], p, _ => by simp
  | a :: l, p, h => by
    have ha : a < n := h a (by simp)
    have e : ((List.range n).map p).set a true = (List.range n).map fun i => p i || decide (i = a) := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hi : a = i
      · subst hi; simp
      · simp [hi, Ne.symm hi]
    simp only [List.foldl_cons]
    rw [e, foldl_set n l _ (fun b hb => h b (by simp [hb]))]
    congr 1; funext i; simp [Bool.or_assoc]

theorem ind_eq (l : List ℕ) (n : ℕ) (h : ∀ a ∈ l, a < n) :
    l.foldl (fun X a => X.set a true) (List.replicate n false) = ind l n := by
  have := foldl_set n l (fun _ => false) h
  simp only [List.map_const', List.length_range, Bool.false_or] at this
  simpa [ind] using this

/-! ## The whole run -/

theorem enc_length : ∀ x : List Bool, (TM2Keep.enc x).length = 2 * x.length
  | [] => rfl
  | b :: x => by
    have := enc_length x
    simp only [TM2Keep.enc, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    simp only [List.length_nil] at this ⊢; omega

theorem frm_length : ∀ l : List Bool, (frm l).length = 2 * l.length + 1
  | [] => rfl
  | b :: l => by simp [frm, frm_length l]; ring

theorem bits_length_le (a : ℕ) : a.bits.length ≤ a := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr Nat.lt_two_pow_self

theorem bnd_le (l : List ℕ) (n : ℕ) (h : ∀ a ∈ l, a < n) : bnd l ≤ l.length * (n * (3 * n + 7) + 3 * n + 8) := by
  induction l with
  | nil => simp [bnd]
  | cons a l ih =>
    have ha : a < n := h a (by simp)
    have hb : a.bits.length ≤ n := (bits_length_le a).trans ha.le
    have ih' := ih (fun b hb => h b (by simp [hb]))
    simp only [bnd, List.map_cons, List.sum_cons, List.length_cons] at ih' ⊢
    have : a.bits.length * (3 * a + 7) ≤ n * (3 * n + 7) := Nat.mul_le_mul hb (by omega)
    nlinarith

theorem run_all (x : In) :
    RL (.run .c0 (Function.update (fun _ => []) 0 x.enc))
      (.done (Function.update (fun _ => []) 6 x.out))
      ((2 * (Lw x.l).length + 2) + ((Lw x.l).length + 1) + (x.n.bits.length * (3 * x.n + 7) + 1) + 1 +
        (x.rest.length + 1) + (x.n + 1) + (bnd x.l + 1)) := by
  have e0 : Function.update (fun _ => ([] : List Bool)) (0 : Fin 8) x.enc =
      ![TM2Keep.enc (Lw x.l) ++ [false, false] ++ (frm x.n.bits ++ x.rest), [], [], [], [], [], [], []] := by
    funext k; fin_cases k <;> simp [In.enc]
  have e6 : Function.update (fun _ => ([] : List Bool)) (6 : Fin 8) x.out =
      ![[], [], [], [], [], [], x.out, []] := by funext k; fin_cases k <;> simp
  rw [e0, e6]
  have h1 := ph_c [] [] [] [] [] [] [] (frm x.n.bits ++ x.rest) (Lw x.l) []
  have h2 := ph_r1 (frm x.n.bits ++ x.rest) [] [] [] [] [] ((Lw x.l).reverse ++ []) []
  have h3 := ph_num false x.rest [] (Lw x.l) [] [] x.n
  simp only [put, if_false, Bool.false_eq_true] at h3
  have h4 : RL (.run (.hR false) ![x.rest, [], Lw x.l, [], rep x.n, [], [], []])
      (.run .dr ![x.rest, [], Lw x.l, [], rep x.n, [], [], []]) 1 := by cs
  have h5 := ph_dr [] (Lw x.l) [] (rep x.n) [] [] [] x.rest
  have h6 := ph_bm [] (Lw x.l) [] [] [] x.n []
  have h7 := ph_items x.l (List.replicate x.n false) (by simpa using x.lt)
  rw [ind_eq _ _ x.lt] at h7
  rw [List.append_nil] at h6
  refine (((((((h1.trans h2).cast ?_).trans h3).trans h4).trans h5).trans h6).trans h7).mono ?_
  · simp
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]; omega

/-- **The indicator machine is a polynomial-time TM2 computation on typed words.** -/
noncomputable def indComp : Turing.TM2ComputableInPolyTime In.enc (id : List Bool → List Bool) In.out :=
  computableT In.enc (id : List Bool → List Bool) In.out spec .c0 0 6
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 3) fun x => by
    obtain ⟨t, ht, hr⟩ := run_all x
    refine ⟨t, ?_, hr⟩
    have hL : (x.enc).length = 2 * (Lw x.l).length + 2 + (2 * x.n.bits.length + 1) + x.rest.length := by
      simp [In.enc, enc_length, frm_length]; omega
    have hlw : x.l.length ≤ (Lw x.l).length := by
      simp [Lw, List.length_flatMap]
      induction x.l with
      | nil => simp
      | cons a l ih => simp [List.sum_cons]; omega
    have hb := bnd_le x.l x.n x.lt
    have hnb : x.n.bits.length ≤ x.n := bits_length_le _
    have hn := x.big
    set W := (x.enc).length
    have hnW : x.n ≤ W := by omega
    have hlW : x.l.length ≤ W := by omega
    have hLW : (Lw x.l).length ≤ W := by omega
    have hrW : x.rest.length ≤ W := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have k1 : x.n.bits.length * (3 * x.n + 7) ≤ W * (3 * W + 7) := Nat.mul_le_mul (by omega) (by omega)
    have k2 : x.l.length * (x.n * (3 * x.n + 7) + 3 * x.n + 8) ≤ W * (W * (3 * W + 7) + 3 * W + 8) :=
      Nat.mul_le_mul hlW (by nlinarith)
    nlinarith

theorem indComp_fin : ∀ k, Finite (indComp.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end IndM

#print axioms IndM.indComp
