import Closure.VCHAInd

/-!
# A sign list fitted to `n` entries (general tool for target O; run 2026-12-05T0228Z)

Reader A's approximation algorithms return a SIGN LIST `l` (`encList encBool`, any length); the side it describes is
`{v < n | l.getD v false}` (`ReaderA.SGraph.sideSet`). This machine turns the pair-coded list and `n` (OpenAI's
`frame n.bits`, followed by a rest at least `n` long) into the cut word `(List.range n).map (l.getD · false)`, which
reader B's uncut checker reads as `List.ofFn S`.

Stacks (`Fin 8`): 0 input, 1 list (reversed), 2 list, 3 frame bits, 4 `A` (Horner accumulator: unary `n`), 5 Horner
scratch, 6 output (reversed), 7 output. Phases: read the pair-coded list, restore its order, frame of `n` and Horner
(copied from `IndM`), drain the rest; then `n` times: pop one tick of `A`, read one entry of the list (`true, b` gives
`b`; the end marker or an empty stack gives `false`); drain the list; reverse the output.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MUXF

/-- OpenAI's `frame`. -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

/-- Reader A's sign-list code (`encList encBool`). -/
def wl (l : List Bool) : List Bool := (l.flatMap fun b => [true, b]) ++ [false]

/-- The typed domain. -/
structure In where
  l : List Bool
  n : ℕ
  rest : List Bool
  big : n ≤ rest.length

def In.enc (x : In) : List Bool := TM2Keep.enc (wl x.l) ++ [false, false] ++ frm x.n.bits ++ x.rest

/-- The fitted cut word. -/
def fit (l : List Bool) (n : ℕ) : List Bool := (List.range n).map fun v => l.getD v false

def In.out (x : In) : List Bool := fit x.l x.n

/-! ## The machine -/

inductive IQ
  | c0 | c1 | c2 | r1 | fA (s : Bool) | fB (s : Bool) | hR (s : Bool) | db (s d : Bool) | ad (s d : Bool)
  | cb (s : Bool) | dr | em | lh | lb | dl | rv
  deriving DecidableEq

instance : Fintype IQ where
  elems := {.c0, .c1, .c2, .r1, .fA false, .fA true, .fB false, .fB true, .hR false, .hR true,
    .db false false, .db false true, .db true false, .db true true,
    .ad false false, .ad false true, .ad true false, .ad true true, .cb false, .cb true,
    .dr, .em, .lh, .lb, .dl, .rv}
  complete x := by
    cases x <;> simp
    all_goals (rename_i a; cases a <;> simp)
    all_goals (rename_i a; cases a <;> simp)

def Pk (k : Fin 8) (l : List Bool) : Fin 8 → List Bool := fun j => if j = k then l else []
def Pk0 : Fin 8 → List Bool := fun _ => []

def spec : Spec (Fin 8) IQ where
  rd q := match q with
    | .c0 | .c1 | .c2 | .dr | .fA false | .fB false => some 0
    | .r1 => some 1
    | .fA true | .fB true | .lh | .lb | .dl => some 2
    | .hR _ => some 3
    | .db _ _ | .em => some 4
    | .ad _ _ => none
    | .cb _ => some 5
    | .rv => some 6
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
    | .hR _, none => some (.dr, Pk0)
    | .db s d, some _ => some (.db s d, Pk 5 [true, true])
    | .db s d, none => some (.ad s d, Pk0)
    | .ad s d, _ => some (.cb s, if d then Pk 5 [true] else Pk0)
    | .cb s, some _ => some (.cb s, Pk 4 [true])
    | .cb s, none => some (.hR s, Pk0)
    | .dr, some _ => some (.dr, Pk0)
    | .dr, none => some (.em, Pk0)
    | .em, some _ => some (.lh, Pk0)
    | .em, none => some (.dl, Pk0)
    | .lh, some true => some (.lb, Pk0)
    | .lh, _ => some (.em, Pk 6 [false])
    | .lb, some b => some (.em, Pk 6 [b])
    | .lb, none => some (.em, Pk 6 [false])
    | .dl, some _ => some (.dl, Pk0)
    | .dl, none => some (.rv, Pk0)
    | .rv, some x => some (.rv, Pk 7 [x])
    | .rv, none => none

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


/-! ## Drain the rest, fit the list, drain, reverse -/

theorem ph_dr (s1 s2 s3 s4 s5 s6 s7 : List Bool) : ∀ (z : List Bool),
    RL (.run .dr ![z, s1, s2, s3, s4, s5, s6, s7]) (.run .em ![[], s1, s2, s3, s4, s5, s6, s7]) (z.length + 1)
  | [] => by cs
  | b :: z => by
    refine RL.mono (RL.trans (by cs) (ph_dr s1 s2 s3 s4 s5 s6 s7 z)) (by simp; omega)

def st (l : List Bool) (e : Bool) : List Bool := if e then [] else wl l

theorem fit_cons (b : Bool) (l : List Bool) (a : ℕ) : fit (b :: l) (a + 1) = b :: fit l a := by
  simp [fit, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem fit_nil (a : ℕ) : fit [] (a + 1) = false :: fit [] a := by
  simp [fit, List.range_succ_eq_map, List.map_map, Function.comp_def]

theorem wl_length_cons (b : Bool) (l : List Bool) : (wl (b :: l)).length = (wl l).length + 2 := by
  simp [wl]

theorem ph_em : ∀ (a : ℕ) (l : List Bool) (e : Bool) (O : List Bool), (e = true → l = []) →
    ∃ S', S'.length ≤ (st l e).length ∧ RL (.run .em ![[], [], st l e, [], rep a, [], O, []])
      (.run .em ![[], [], S', [], [], [], (fit l a).reverse ++ O, []]) (3 * a)
  | 0, l, e, O, _ => ⟨st l e, le_rfl, by simpa [fit] using RL.refl _⟩
  | a + 1, l, true, O, h => by
    obtain rfl := h rfl
    obtain ⟨S', hS', hr⟩ := ph_em a [] true (false :: O) (fun _ => rfl)
    refine ⟨S', hS', ?_⟩
    simp only [st, if_true] at hr hS' ⊢
    have h1 : RL (.run .em ![[], [], [], [], rep (a + 1), [], O, []])
        (.run .em ![[], [], [], [], rep a, [], false :: O, []]) 2 :=
      RL.mono (RL.trans (b := .run .lh ![[], [], [], [], rep a, [], O, []]) (by cs) (by cs)) le_rfl
    refine ((h1.trans hr).cast ?_).mono (by omega)
    rw [fit_nil]; simp
  | a + 1, [], false, O, _ => by
    obtain ⟨S', hS', hr⟩ := ph_em a [] true (false :: O) (fun _ => rfl)
    refine ⟨S', ?_, ?_⟩
    · simp only [st, if_true, Bool.false_eq_true, if_false, List.length_nil] at hS' ⊢
      simp only [wl, List.flatMap_nil, List.nil_append, List.length_singleton]; omega
    simp only [st, if_true, Bool.false_eq_true, if_false, wl, List.flatMap_nil, List.nil_append] at hr ⊢
    have h1 : RL (.run .em ![[], [], [false], [], rep (a + 1), [], O, []])
        (.run .em ![[], [], [], [], rep a, [], false :: O, []]) 2 :=
      RL.mono (RL.trans (b := .run .lh ![[], [], [false], [], rep a, [], O, []]) (by cs) (by cs)) le_rfl
    refine ((h1.trans hr).cast ?_).mono (by omega)
    rw [fit_nil]; simp
  | a + 1, b :: l, false, O, _ => by
    obtain ⟨S', hS', hr⟩ := ph_em a l false (b :: O) (fun h => by simp at h)
    refine ⟨S', by simp only [st, Bool.false_eq_true, if_false] at hS' ⊢; rw [wl_length_cons]; omega, ?_⟩
    simp only [st, Bool.false_eq_true, if_false] at hr ⊢
    have e : wl (b :: l) = true :: b :: wl l := by simp [wl]
    rw [e]
    have h1 : RL (.run .em ![[], [], true :: b :: wl l, [], rep (a + 1), [], O, []])
        (.run .em ![[], [], wl l, [], rep a, [], b :: O, []]) 3 :=
      RL.mono (RL.trans (b := .run .lh ![[], [], true :: b :: wl l, [], rep a, [], O, []]) (by cs)
        (RL.trans (b := .run .lb ![[], [], b :: wl l, [], rep a, [], O, []]) (by cs) (by cs))) le_rfl
    refine ((h1.trans hr).cast ?_).mono (by omega)
    rw [fit_cons]; simp

theorem ph_dl (T : List Bool) : ∀ S : List Bool,
    RL (.run .dl ![[], [], S, [], [], [], T, []]) (.run .rv ![[], [], [], [], [], [], T, []]) (S.length + 1)
  | [] => by cs
  | b :: S => by
    refine RL.mono (RL.trans (by cs) (ph_dl T S)) (by simp; omega)

theorem ph_rv : ∀ (T X : List Bool),
    RL (.run .rv ![[], [], [], [], [], [], T, X]) (.done ![[], [], [], [], [], [], [], T.reverse ++ X]) (T.length + 1)
  | [], X => by
    apply RL.single
    simp [step, popS, spec]
  | t :: T, X => by
    have h := ph_rv T (t :: X)
    refine RL.mono ((RL.trans (by cs) h).cast (by simp)) (by simp; omega)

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

theorem run_all (x : In) :
    RL (.run .c0 (Function.update (fun _ => []) 0 x.enc))
      (.done (Function.update (fun _ => []) 7 x.out))
      ((2 * (wl x.l).length + 2) + ((wl x.l).length + 1) + (x.n.bits.length * (3 * x.n + 7) + 1) + 1 +
        (x.rest.length + 1) + 3 * x.n + 1 + ((wl x.l).length + 1) + (x.n + 1)) := by
  have e0 : Function.update (fun _ => ([] : List Bool)) (0 : Fin 8) x.enc =
      ![TM2Keep.enc (wl x.l) ++ [false, false] ++ (frm x.n.bits ++ x.rest), [], [], [], [], [], [], []] := by
    funext k; fin_cases k <;> simp [In.enc]
  have e7 : Function.update (fun _ => ([] : List Bool)) (7 : Fin 8) x.out =
      ![[], [], [], [], [], [], [], x.out] := by funext k; fin_cases k <;> simp
  rw [e0, e7]
  have h1 := ph_c [] [] [] [] [] [] [] (frm x.n.bits ++ x.rest) (wl x.l) []
  have h2 := ph_r1 (frm x.n.bits ++ x.rest) [] [] [] [] [] ((wl x.l).reverse ++ []) []
  have h3 := ph_num false x.rest [] (wl x.l) [] [] x.n
  simp only [put, if_false, Bool.false_eq_true] at h3
  have h4 : RL (.run (.hR false) ![x.rest, [], wl x.l, [], rep x.n, [], [], []])
      (.run .dr ![x.rest, [], wl x.l, [], rep x.n, [], [], []]) 1 := by cs
  have h5 := ph_dr [] (wl x.l) [] (rep x.n) [] [] [] x.rest
  obtain ⟨S', hS', h6⟩ := ph_em x.n x.l false [] (fun h => by simp at h)
  simp only [st, Bool.false_eq_true, if_false, List.append_nil] at h6 hS'
  have h7 : RL (.run .em ![[], [], S', [], [], [], (fit x.l x.n).reverse, []])
      (.run .dl ![[], [], S', [], [], [], (fit x.l x.n).reverse, []]) 1 := by cs
  have h8 := ph_dl (fit x.l x.n).reverse S'
  have h9 := ph_rv (fit x.l x.n).reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h9
  have hfl : (fit x.l x.n).length = x.n := by simp [fit]
  rw [hfl] at h9
  refine (((((((((h1.trans h2).cast ?_).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans
    (h9.cast (by simp [In.out]))).mono ?_
  · simp
  · simp only [List.length_append, List.length_reverse, List.length_nil, Nat.add_zero]; omega

/-- **The fitting machine is a polynomial-time TM2 computation on typed words.** -/
noncomputable def fitComp : Turing.TM2ComputableInPolyTime In.enc (id : List Bool → List Bool) In.out :=
  IndM.computableT In.enc (id : List Bool → List Bool) In.out spec .c0 0 7
    (Polynomial.C 20 * (Polynomial.X + 1) ^ 2) fun x => by
    obtain ⟨t, ht, hr⟩ := run_all x
    refine ⟨t, ?_, hr⟩
    have hL : (x.enc).length = 2 * (wl x.l).length + 2 + (2 * x.n.bits.length + 1) + x.rest.length := by
      simp [In.enc, enc_length, frm_length]; omega
    have hnb : x.n.bits.length ≤ x.n := bits_length_le _
    have hn := x.big
    set W := (x.enc).length
    have hnW : x.n ≤ W := by omega
    have hLW : (wl x.l).length ≤ W := by omega
    have hrW : x.rest.length ≤ W := by omega
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one]
    have k1 : x.n.bits.length * (3 * x.n + 7) ≤ W * (3 * W + 7) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith

theorem fitComp_fin : ∀ k, Finite (fitComp.tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end MUXF

#print axioms MUXF.fitComp
