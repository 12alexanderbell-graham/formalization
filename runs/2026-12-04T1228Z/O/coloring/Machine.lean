import Closure.ColorModel
import Closure.StackMachine
import Closure.StackMachines

/-!
# The proper-colouring checker as a polynomial-time stack machine (general tool for target O)

`ColorCheck.computable c : TM2ComputableInPolyTime id id (fun u => [ColorModel.chk c u])`.

Stacks (`Fin 6`): 0 input, 1 the matrix `y` (in order), 2 the colours `C` (unary codes
`replicate k true ++ [false]`, in vertex order), 3 a temporary `D`, 4 the row colours still to check `R`,
5 the output. Phases follow `ColorModel.spY`, `rdW`, `rowOK` and `allOK` exactly (including their failure
cases); every verdict goes through a drain chain that empties stacks 0–4 before writing it.
Time: quadratic, `(2c + 20) (|u| + 1)²` steps.
-/

open StackMachine StackMachines ColorModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ColorCheck

variable (c : ℕ) [NeZero c]

inductive Q (c : ℕ)
  | rA | rB | rF | pY
  | rW (j : Fin c) (found : Option (Fin c))
  | pC (k : Fin c)
  | rR (k : Fin c)
  | rC (ci k : Fin c)
  | rY (ci cj : Fin c)
  | bk (k : Fin c)
  | fY
  | dr (v : Bool) (i : Fin 5)
  | hl
  deriving DecidableEq, Fintype

/-- Saturating increment of a counter. -/
def inc {c : ℕ} (k : Fin c) : Fin c := if h : k.val + 1 < c then ⟨k.val + 1, h⟩ else k

/-- Unary code of a colour. -/
def code {c : ℕ} (k : Fin c) : List Bool := List.replicate k.val true ++ [false]

def codes {c : ℕ} (l : List (Fin c)) : List Bool := l.flatMap code

/-- Empty pushes. -/
abbrev E : Fin 6 → List Bool := ![[], [], [], [], [], []]

@[simp] def spec : Spec (Fin 6) (Q c) where
  rd q := match q with
    | .rA | .rB | .rF => some 0
    | .rW _ _ => some 0
    | .pY => some 3
    | .pC _ => some 3
    | .rR _ => some 4
    | .rC _ _ => some 2
    | .rY _ _ => some 1
    | .bk _ => some 3
    | .fY => some 1
    | .dr _ i => some i.castSucc
    | .hl => none
  δ q o := match q, o with
    | .rA, none => some (.dr false 0, E)
    | .rA, some true => some (.rB, E)
    | .rA, some false => some (.rF, E)
    | .rB, none => some (.dr false 0, E)
    | .rB, some b => some (.rA, ![[], [], [], [b], [], []])
    | .rF, none => some (.dr false 0, E)
    | .rF, some _ => some (.pY, E)
    | .pY, some b => some (.pY, ![[], [b], [], [], [], []])
    | .pY, none => some (.rW 0 none, E)
    | .rW j _, none => if j.val = 0 then some (.pC 0, E) else some (.dr false 0, E)
    | .rW j found, some b =>
      if b && found.isSome then some (.dr false 0, E)
      else if h : j.val + 1 = c then
        match (if b then some j else found) with
        | none => some (.dr false 0, E)
        | some k => some (.rW 0 none, ![[], [], [], code k, [], []])
      else some (.rW ⟨j.val + 1, by have := j.isLt; omega⟩ (if b then some j else found), E)
    | .pC k, some true => some (.pC (inc k), E)
    | .pC k, some false => some (.pC 0, ![[], [], code k, [], code k, []])
    | .pC _, none => some (.rR 0, E)
    | .rR k, some true => some (.rR (inc k), E)
    | .rR k, some false => some (.rC k 0, E)
    | .rR _, none => some (.fY, E)
    | .rC ci k, some true => some (.rC ci (inc k), E)
    | .rC ci k, some false => some (.rY ci k, E)
    | .rC _ _, none => some (.bk 0, E)
    | .rY _ _, none => some (.dr false 0, E)
    | .rY ci cj, some b =>
      if b && decide (ci = cj) then some (.dr false 0, E)
      else some (.rC ci 0, ![[], [], [], code cj, [], []])
    | .bk k, some true => some (.bk (inc k), E)
    | .bk k, some false => some (.bk 0, ![[], [], code k, [], [], []])
    | .bk _, none => some (.rR 0, E)
    | .fY, none => some (.dr true 0, E)
    | .fY, some _ => some (.dr false 0, E)
    | .dr v i, some _ => some (.dr v i, E)
    | .dr v i, none =>
      if i.val = 4 then some (.hl, ![[], [], [], [], [], [v]]) else some (.dr v (i + 1), E)
    | .hl, _ => none

/-- The output configuration. -/
abbrev out (v : Bool) : Cfg (Fin 6) (Q c) := .done ![[], [], [], [], [], [v]]

/-! ## Drain -/

theorem d0 (v : Bool) (b cc d e : List Bool) : ∀ a : List Bool,
    Runs (spec c) (.run (.dr v 0) ![a, b, cc, d, e, []]) (.run (.dr v 1) ![[], b, cc, d, e, []]) (a.length + 1)
  | [] => by sm_step
  | x :: a => by
    have h1 : Runs (spec c) (.run (.dr v 0) ![x :: a, b, cc, d, e, []])
        (.run (.dr v 0) ![a, b, cc, d, e, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d0 v b cc d e a)

theorem d1 (v : Bool) (cc d e : List Bool) : ∀ b : List Bool,
    Runs (spec c) (.run (.dr v 1) ![[], b, cc, d, e, []]) (.run (.dr v 2) ![[], [], cc, d, e, []]) (b.length + 1)
  | [] => by sm_step
  | x :: b => by
    have h1 : Runs (spec c) (.run (.dr v 1) ![[], x :: b, cc, d, e, []])
        (.run (.dr v 1) ![[], b, cc, d, e, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d1 v cc d e b)

theorem d2 (v : Bool) (d e : List Bool) : ∀ cc : List Bool,
    Runs (spec c) (.run (.dr v 2) ![[], [], cc, d, e, []]) (.run (.dr v 3) ![[], [], [], d, e, []]) (cc.length + 1)
  | [] => by sm_step
  | x :: cc => by
    have h1 : Runs (spec c) (.run (.dr v 2) ![[], [], x :: cc, d, e, []])
        (.run (.dr v 2) ![[], [], cc, d, e, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d2 v d e cc)

theorem d3 (v : Bool) (e : List Bool) : ∀ d : List Bool,
    Runs (spec c) (.run (.dr v 3) ![[], [], [], d, e, []]) (.run (.dr v 4) ![[], [], [], [], e, []]) (d.length + 1)
  | [] => by sm_step
  | x :: d => by
    have h1 : Runs (spec c) (.run (.dr v 3) ![[], [], [], x :: d, e, []])
        (.run (.dr v 3) ![[], [], [], d, e, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d3 v e d)

theorem d4 (v : Bool) : ∀ e : List Bool,
    Runs (spec c) (.run (.dr v 4) ![[], [], [], [], e, []]) (out c v) (e.length + 2)
  | [] => by
    have h1 : Runs (spec c) (.run (.dr v 4) ![[], [], [], [], [], []])
        (.run .hl ![[], [], [], [], [], [v]]) 1 := by sm_step
    have h2 : Runs (spec c) (.run .hl ![[], [], [], [], [], [v]]) (out c v) 1 := by sm_step
    exact h1.trans h2
  | x :: e => by
    have h1 : Runs (spec c) (.run (.dr v 4) ![[], [], [], [], x :: e, []])
        (.run (.dr v 4) ![[], [], [], [], e, []]) 1 := by sm_step
    exact (h1.trans (d4 v e)).cast (by simp; omega)

/-- **Drain**: from the first drain state, every stack is emptied and the verdict written. -/
theorem drain (v : Bool) (a b cc d e : List Bool) :
    Runs (spec c) (.run (.dr v 0) ![a, b, cc, d, e, []]) (out c v)
      (a.length + b.length + cc.length + d.length + e.length + 6) := by
  have := ((((d0 c v b cc d e a).trans (d1 c v cc d e b)).trans (d2 c v d e cc)).trans
    (d3 c v e d)).trans (d4 c v e)
  exact this.cast (by omega)

/-! ## Codes and counters -/

variable {c}

theorem inc_of_lt {k : Fin c} (h : k.val + 1 < c) : inc k = ⟨k.val + 1, h⟩ := by simp [inc, h]

theorem code_length (k : Fin c) : (code k).length = k.val + 1 := by simp [code]

theorem codes_cons (k : Fin c) (l : List (Fin c)) :
    codes (k :: l) = List.replicate k.val true ++ false :: codes l := by simp [codes, code]

theorem codes_append (a b : List (Fin c)) : codes (a ++ b) = codes a ++ codes b := by simp [codes]

theorem codes_nil : codes ([] : List (Fin c)) = [] := rfl

theorem codes_length_le : ∀ l : List (Fin c), (codes l).length ≤ c * l.length
  | [] => by simp [codes]
  | k :: l => by
    have := codes_length_le l
    have := k.isLt
    rw [codes_cons]; simp only [List.length_append, List.length_replicate, List.length_cons]
    rw [Nat.mul_succ]; omega

theorem length_le_codes : ∀ l : List (Fin c), l.length ≤ (codes l).length
  | [] => by simp [codes]
  | k :: l => by
    have := length_le_codes l
    rw [codes_cons]; simp only [List.length_append, List.length_replicate, List.length_cons]; omega

variable (c)

/-- Counting a unary code on stack 3 in state `pC`. -/
theorem cnt_pC (Y C R : List Bool) (rest : List Bool) : ∀ (j : ℕ) (k k' : Fin c), k'.val = k.val + j →
    Runs (spec c) (.run (.pC k) ![[], Y, C, List.replicate j true ++ rest, R, []])
      (.run (.pC k') ![[], Y, C, rest, R, []]) j
  | 0, k, k', h => by
    have : k' = k := Fin.ext (by simpa using h)
    subst this; exact Runs.refl _ _
  | j + 1, k, k', h => by
    have hl : k.val + 1 < c := by have := k'.isLt; omega
    have h1 : Runs (spec c) (.run (.pC k) ![[], Y, C, List.replicate (j + 1) true ++ rest, R, []])
        (.run (.pC ⟨k.val + 1, hl⟩) ![[], Y, C, List.replicate j true ++ rest, R, []]) 1 := by
      apply Runs.single
      simp [step, popS, List.replicate_succ, inc_of_lt hl]
      funext i; fin_cases i <;> simp
    exact (h1.trans (cnt_pC Y C R rest j ⟨k.val + 1, hl⟩ k' (by simp; omega))).cast (by omega)

theorem cnt_bk (Y C R : List Bool) (rest : List Bool) : ∀ (j : ℕ) (k k' : Fin c), k'.val = k.val + j →
    Runs (spec c) (.run (.bk k) ![[], Y, C, List.replicate j true ++ rest, R, []])
      (.run (.bk k') ![[], Y, C, rest, R, []]) j
  | 0, k, k', h => by
    have : k' = k := Fin.ext (by simpa using h)
    subst this; exact Runs.refl _ _
  | j + 1, k, k', h => by
    have hl : k.val + 1 < c := by have := k'.isLt; omega
    have h1 : Runs (spec c) (.run (.bk k) ![[], Y, C, List.replicate (j + 1) true ++ rest, R, []])
        (.run (.bk ⟨k.val + 1, hl⟩) ![[], Y, C, List.replicate j true ++ rest, R, []]) 1 := by
      apply Runs.single
      simp [step, popS, List.replicate_succ, inc_of_lt hl]
      funext i; fin_cases i <;> simp
    exact (h1.trans (cnt_bk Y C R rest j ⟨k.val + 1, hl⟩ k' (by simp; omega))).cast (by omega)

theorem cnt_rR (Y C D : List Bool) (rest : List Bool) : ∀ (j : ℕ) (k k' : Fin c), k'.val = k.val + j →
    Runs (spec c) (.run (.rR k) ![[], Y, C, D, List.replicate j true ++ rest, []])
      (.run (.rR k') ![[], Y, C, D, rest, []]) j
  | 0, k, k', h => by
    have : k' = k := Fin.ext (by simpa using h)
    subst this; exact Runs.refl _ _
  | j + 1, k, k', h => by
    have hl : k.val + 1 < c := by have := k'.isLt; omega
    have h1 : Runs (spec c) (.run (.rR k) ![[], Y, C, D, List.replicate (j + 1) true ++ rest, []])
        (.run (.rR ⟨k.val + 1, hl⟩) ![[], Y, C, D, List.replicate j true ++ rest, []]) 1 := by
      apply Runs.single
      simp [step, popS, List.replicate_succ, inc_of_lt hl]
      funext i; fin_cases i <;> simp
    exact (h1.trans (cnt_rR Y C D rest j ⟨k.val + 1, hl⟩ k' (by simp; omega))).cast (by omega)

theorem cnt_rC (ci : Fin c) (Y D R : List Bool) (rest : List Bool) : ∀ (j : ℕ) (k k' : Fin c),
    k'.val = k.val + j →
    Runs (spec c) (.run (.rC ci k) ![[], Y, List.replicate j true ++ rest, D, R, []])
      (.run (.rC ci k') ![[], Y, rest, D, R, []]) j
  | 0, k, k', h => by
    have : k' = k := Fin.ext (by simpa using h)
    subst this; exact Runs.refl _ _
  | j + 1, k, k', h => by
    have hl : k.val + 1 < c := by have := k'.isLt; omega
    have h1 : Runs (spec c) (.run (.rC ci k) ![[], Y, List.replicate (j + 1) true ++ rest, D, R, []])
        (.run (.rC ci ⟨k.val + 1, hl⟩) ![[], Y, List.replicate j true ++ rest, D, R, []]) 1 := by
      apply Runs.single
      simp [step, popS, List.replicate_succ, inc_of_lt hl]
      funext i; fin_cases i <;> simp
    exact (h1.trans (cnt_rC ci Y D R rest j ⟨k.val + 1, hl⟩ k' (by simp; omega))).cast (by omega)

/-! ## Phase 1: the matrix -/

theorem p1_some : ∀ (u y w D : List Bool), spY u = some (y, w) →
    Runs (spec c) (.run .rA ![u, [], [], D, [], []]) (.run .pY ![w, [], [], y.reverse ++ D, [], []])
      (2 * y.length + 2)
  | true :: b :: r, y, w, D, h => by
    simp only [spY] at h
    cases hr : spY r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨y', w'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      have h1 : Runs (spec c) (.run .rA ![true :: b :: r, [], [], D, [], []]) (.run .rB ![b :: r, [], [], D, [], []]) 1 := by
        sm_step
      have h2 : Runs (spec c) (.run .rB ![b :: r, [], [], D, [], []]) (.run .rA ![r, [], [], b :: D, [], []]) 1 := by
        sm_step
      have h3 := p1_some r y' w' (b :: D) hr
      have e : (b :: y').reverse ++ D = y'.reverse ++ b :: D := by simp
      rw [e]
      exact ((h1.trans h2).trans h3).cast (by simp; omega)
  | false :: x :: r, y, w, D, h => by
    simp only [spY, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : Runs (spec c) (.run .rA ![false :: x :: r, [], [], D, [], []]) (.run .rF ![x :: r, [], [], D, [], []]) 1 := by
      sm_step
    have h2 : Runs (spec c) (.run .rF ![x :: r, [], [], D, [], []]) (.run .pY ![r, [], [], D, [], []]) 1 := by
      sm_step
    simpa using h1.trans h2
  | [], _, _, _, h => by simp [spY] at h
  | [true], _, _, _, h => by simp [spY] at h
  | [false], _, _, _, h => by simp [spY] at h

theorem p1_none : ∀ (u D : List Bool), spY u = none →
    ∃ t ≤ 2 * u.length + D.length + 8, Runs (spec c) (.run .rA ![u, [], [], D, [], []]) (out c false) t
  | true :: b :: r, D, h => by
    simp only [spY] at h
    have hr : spY r = none := by
      cases hr : spY r with
      | none => rfl
      | some p => rw [hr] at h; simp at h
    have h1 : Runs (spec c) (.run .rA ![true :: b :: r, [], [], D, [], []]) (.run .rB ![b :: r, [], [], D, [], []]) 1 := by
      sm_step
    have h2 : Runs (spec c) (.run .rB ![b :: r, [], [], D, [], []]) (.run .rA ![r, [], [], b :: D, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, h3⟩ := p1_none r (b :: D) hr
    exact ⟨1 + 1 + t, by simp at ht ⊢; omega, (h1.trans h2).trans h3⟩
  | false :: x :: r, D, h => by simp [spY] at h
  | [], D, h => by
    have h1 : Runs (spec c) (.run .rA ![[], [], [], D, [], []]) (.run (.dr false 0) ![[], [], [], D, [], []]) 1 := by
      sm_step
    exact ⟨1 + (D.length + 6), by simp; omega, h1.trans ((drain c false [] [] [] D []).cast (by simp))⟩
  | [true], D, h => by
    have h1 : Runs (spec c) (.run .rA ![[true], [], [], D, [], []]) (.run .rB ![[], [], [], D, [], []]) 1 := by
      sm_step
    have h2 : Runs (spec c) (.run .rB ![[], [], [], D, [], []]) (.run (.dr false 0) ![[], [], [], D, [], []]) 1 := by
      sm_step
    exact ⟨1 + 1 + (D.length + 6), by simp; omega, (h1.trans h2).trans ((drain c false [] [] [] D []).cast (by simp))⟩
  | [false], D, h => by
    have h1 : Runs (spec c) (.run .rA ![[false], [], [], D, [], []]) (.run .rF ![[], [], [], D, [], []]) 1 := by
      sm_step
    have h2 : Runs (spec c) (.run .rF ![[], [], [], D, [], []]) (.run (.dr false 0) ![[], [], [], D, [], []]) 1 := by
      sm_step
    exact ⟨1 + 1 + (D.length + 6), by simp; omega, (h1.trans h2).trans ((drain c false [] [] [] D []).cast (by simp))⟩

theorem pY_run (w : List Bool) : ∀ D Y : List Bool,
    Runs (spec c) (.run .pY ![w, Y, [], D, [], []]) (.run (.rW 0 none) ![w, D.reverse ++ Y, [], [], [], []])
      (D.length + 1)
  | [], Y => by sm_step
  | b :: D, Y => by
    have h1 : Runs (spec c) (.run .pY ![w, Y, [], b :: D, [], []]) (.run .pY ![w, b :: Y, [], D, [], []]) 1 := by
      sm_step
    have := h1.trans (pY_run w D (b :: Y))
    simpa [Nat.add_comm, List.reverse_cons, List.append_assoc] using this

/-! ## Phase 2: the colouring -/

theorem rW_some (Y : List Bool) : ∀ (w : List Bool) (j : Fin c) (found : Option (Fin c)) (D : List Bool)
    (cs : List (Fin c)), rdW c j found w = some cs →
    Runs (spec c) (.run (.rW j found) ![w, Y, [], D, [], []])
      (.run (.pC 0) ![[], Y, [], codes cs.reverse ++ D, [], []]) (w.length + 1)
  | [], j, found, D, cs, h => by
    by_cases hj : j.val = 0
    · simp only [rdW, hj, ite_true, Option.some.injEq] at h
      subst h
      have hj' : j = 0 := Fin.ext (by simpa using hj)
      apply Runs.single
      simp [step, popS, hj', codes]
      funext i; fin_cases i <;> simp
    · simp [rdW, hj] at h
  | b :: w, j, found, D, cs, h => by
    simp only [rdW] at h
    by_cases hb : (b && found.isSome) = true
    · simp [hb] at h
    have hb' : ¬(b = true ∧ found.isSome = true) := by simpa using hb
    by_cases hc : j.val + 1 = c
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_true] at h
      generalize hf : (if b = true then some j else found) = f' at h
      cases f' with
      | none => simp at h
      | some k =>
        cases hw : rdW c 0 none w with
        | none => rw [hw] at h; simp at h
        | some cs' =>
          rw [hw] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
              (.run (.rW 0 none) ![w, Y, [], code k ++ D, [], []]) 1 := by
            apply Runs.single
            simp [step, popS, hb', hc, hf]
            funext i; fin_cases i <;> simp
          have h2 := rW_some Y w 0 none (code k ++ D) cs' hw
          have e : codes (k :: cs').reverse ++ D = codes cs'.reverse ++ (code k ++ D) := by
            simp [codes]
          rw [e]
          exact (h1.trans h2).cast (by simp; omega)
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_false] at h
      have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
          (.run (.rW ⟨j.val + 1, by have := j.isLt; omega⟩ (if b = true then some j else found))
            ![w, Y, [], D, [], []]) 1 := by
        apply Runs.single
        simp [step, popS, hb', hc]
        funext i; fin_cases i <;> simp
      exact (h1.trans (rW_some Y w _ _ D cs h)).cast (by simp; omega)

theorem rW_none (Y : List Bool) : ∀ (w : List Bool) (j : Fin c) (found : Option (Fin c)) (D : List Bool),
    rdW c j found w = none →
    ∃ t ≤ (c + 2) * (w.length + 1) + Y.length + D.length + 6,
      Runs (spec c) (.run (.rW j found) ![w, Y, [], D, [], []]) (out c false) t
  | [], j, found, D, h => by
    by_cases hj : j.val = 0
    · simp [rdW, hj] at h
    · have hj' : j ≠ 0 := fun e => hj (by simp [e])
      have h1 : Runs (spec c) (.run (.rW j found) ![[], Y, [], D, [], []])
          (.run (.dr false 0) ![[], Y, [], D, [], []]) 1 := by
        apply Runs.single
        simp [step, popS, hj']
        funext i; fin_cases i <;> simp
      refine ⟨1 + ([].length + Y.length + [].length + D.length + [].length + 6), ?_,
        h1.trans (drain c false [] Y [] D [])⟩
      simp; nlinarith
  | b :: w, j, found, D, h => by
    simp only [rdW] at h
    have rej : Runs (spec c) (.run (.dr false 0) ![w, Y, [], D, [], []]) (out c false)
        (w.length + Y.length + [].length + D.length + [].length + 6) := drain c false w Y [] D []
    by_cases hb : (b && found.isSome) = true
    · have hb2 : b = true ∧ found.isSome = true := by simpa using hb
      have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
          (.run (.dr false 0) ![w, Y, [], D, [], []]) 1 := by
        apply Runs.single
        simp [step, popS, hb2]
        funext i; fin_cases i <;> simp
      exact ⟨_, by simp; nlinarith, h1.trans rej⟩
    have hb' : ¬(b = true ∧ found.isSome = true) := by simpa using hb
    by_cases hc : j.val + 1 = c
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_true] at h
      generalize hf : (if b = true then some j else found) = f' at h
      cases f' with
      | none =>
        have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
            (.run (.dr false 0) ![w, Y, [], D, [], []]) 1 := by
          apply Runs.single
          simp [step, popS, hb', hc, hf]
          funext i; fin_cases i <;> simp
        exact ⟨_, by simp; nlinarith, h1.trans rej⟩
      | some k =>
        have hw : rdW c 0 none w = none := by
          cases hw : rdW c 0 none w with
          | none => rfl
          | some _ => rw [hw] at h; simp at h
        have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
            (.run (.rW 0 none) ![w, Y, [], code k ++ D, [], []]) 1 := by
          apply Runs.single
          simp [step, popS, hb', hc, hf]
          funext i; fin_cases i <;> simp
        obtain ⟨t, ht, h2⟩ := rW_none Y w 0 none (code k ++ D) hw
        have hk := k.isLt
        refine ⟨1 + t, ?_, h1.trans h2⟩
        simp [code_length] at ht ⊢; nlinarith
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_false] at h
      have h1 : Runs (spec c) (.run (.rW j found) ![b :: w, Y, [], D, [], []])
          (.run (.rW ⟨j.val + 1, by have := j.isLt; omega⟩ (if b = true then some j else found))
            ![w, Y, [], D, [], []]) 1 := by
        apply Runs.single
        simp [step, popS, hb', hc]
        funext i; fin_cases i <;> simp
      obtain ⟨t, ht, h2⟩ := rW_none Y w _ _ D h
      exact ⟨1 + t, by simp at ht ⊢; nlinarith, h1.trans h2⟩

/-! ## Phase 3: colours to `C` and `R`; pouring back -/

theorem pC_run (Y : List Bool) : ∀ (ds : List (Fin c)) (C R : List Bool),
    Runs (spec c) (.run (.pC 0) ![[], Y, C, codes ds, R, []])
      (.run (.rR 0) ![[], Y, codes ds.reverse ++ C, [], codes ds.reverse ++ R, []]) ((codes ds).length + 1)
  | [], C, R => by
    apply Runs.single; simp [step, popS, codes]; funext i; fin_cases i <;> simp [codes]
  | d :: ds, C, R => by
    rw [codes_cons]
    have h1 := cnt_pC c Y C R (false :: codes ds) d.val 0 d (by simp)
    have h2 : Runs (spec c) (.run (.pC d) ![[], Y, C, false :: codes ds, R, []])
        (.run (.pC 0) ![[], Y, code d ++ C, codes ds, code d ++ R, []]) 1 := by
      apply Runs.single
      simp [step, popS]
      funext i; fin_cases i <;> simp
    have h3 := pC_run Y ds (code d ++ C) (code d ++ R)
    have e : ∀ X : List Bool, codes (d :: ds).reverse ++ X = codes ds.reverse ++ (code d ++ X) := by
      intro X; simp [codes]
    rw [e, e]
    exact ((h1.trans h2).trans h3).cast (by simp; omega)

theorem bk_run (Y R : List Bool) : ∀ (ds : List (Fin c)) (C : List Bool),
    Runs (spec c) (.run (.bk 0) ![[], Y, C, codes ds, R, []])
      (.run (.rR 0) ![[], Y, codes ds.reverse ++ C, [], R, []]) ((codes ds).length + 1)
  | [], C => by
    apply Runs.single; simp [step, popS, codes]; funext i; fin_cases i <;> simp [codes]
  | d :: ds, C => by
    rw [codes_cons]
    have h1 := cnt_bk c Y C R (false :: codes ds) d.val 0 d (by simp)
    have h2 : Runs (spec c) (.run (.bk d) ![[], Y, C, false :: codes ds, R, []])
        (.run (.bk 0) ![[], Y, code d ++ C, codes ds, R, []]) 1 := by
      apply Runs.single
      simp [step, popS]
      funext i; fin_cases i <;> simp
    have h3 := bk_run Y R ds (code d ++ C)
    have e : codes (d :: ds).reverse ++ C = codes ds.reverse ++ (code d ++ C) := by simp [codes]
    rw [e]
    exact ((h1.trans h2).trans h3).cast (by simp; omega)

/-! ## Phase 4: the rows -/

theorem rowOK_len (ci : Fin c) : ∀ (cs : List (Fin c)) (y y' : List Bool), rowOK c ci cs y = some y' →
    y'.length ≤ y.length
  | [], y, y', h => by simp [rowOK] at h; subst h; rfl
  | _ :: _, [], _, h => by simp [rowOK] at h
  | cj :: cs, b :: y, y', h => by
    simp only [rowOK] at h
    by_cases hb : (b && decide (ci = cj)) = true
    · simp [hb] at h
    · simp only [hb, Bool.false_eq_true, ite_false] at h
      have := rowOK_len ci cs y y' h; simp; omega

theorem inner_some (ci : Fin c) (R : List Bool) : ∀ (cs2 : List (Fin c)) (y y' D : List Bool),
    rowOK c ci cs2 y = some y' →
    Runs (spec c) (.run (.rC ci 0) ![[], y, codes cs2, D, R, []])
      (.run (.bk 0) ![[], y', [], codes cs2.reverse ++ D, R, []]) ((codes cs2).length + cs2.length + 1)
  | [], y, y', D, h => by
    simp [rowOK] at h; subst h
    apply Runs.single; simp [step, popS, codes]; funext i; fin_cases i <;> simp [codes]
  | _ :: _, [], _, _, h => by simp [rowOK] at h
  | cj :: cs2, b :: y, y', D, h => by
    simp only [rowOK] at h
    by_cases hb : (b && decide (ci = cj)) = true
    · simp [hb] at h
    have hb' : ¬(b = true ∧ ci = cj) := by simpa using hb
    simp only [hb, Bool.false_eq_true, ite_false] at h
    rw [codes_cons]
    have h1 := cnt_rC c ci (b :: y) D R (false :: codes cs2) cj.val 0 cj (by simp)
    have h2 : Runs (spec c) (.run (.rC ci cj) ![[], b :: y, false :: codes cs2, D, R, []])
        (.run (.rY ci cj) ![[], b :: y, codes cs2, D, R, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have h3 : Runs (spec c) (.run (.rY ci cj) ![[], b :: y, codes cs2, D, R, []])
        (.run (.rC ci 0) ![[], y, codes cs2, code cj ++ D, R, []]) 1 := by
      apply Runs.single; simp [step, popS, hb']; funext i; fin_cases i <;> simp
    have h4 := inner_some ci R cs2 y y' (code cj ++ D) h
    have e : codes (cj :: cs2).reverse ++ D = codes cs2.reverse ++ (code cj ++ D) := by simp [codes]
    rw [e]
    exact (((h1.trans h2).trans h3).trans h4).cast (by simp; omega)

theorem inner_none (ci : Fin c) (R : List Bool) : ∀ (cs2 : List (Fin c)) (y D : List Bool),
    rowOK c ci cs2 y = none →
    ∃ t ≤ (c + 2) * cs2.length + y.length + (codes cs2).length + D.length + R.length + 7,
      Runs (spec c) (.run (.rC ci 0) ![[], y, codes cs2, D, R, []]) (out c false) t
  | [], y, D, h => by simp [rowOK] at h
  | cj :: cs2, [], D, h => by
    rw [codes_cons]
    have h1 := cnt_rC c ci [] D R (false :: codes cs2) cj.val 0 cj (by simp)
    have h2 : Runs (spec c) (.run (.rC ci cj) ![[], [], false :: codes cs2, D, R, []])
        (.run (.rY ci cj) ![[], [], codes cs2, D, R, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have h3 : Runs (spec c) (.run (.rY ci cj) ![[], [], codes cs2, D, R, []])
        (.run (.dr false 0) ![[], [], codes cs2, D, R, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have h4 := drain c false [] [] (codes cs2) D R
    have hk := cj.isLt
    refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
    simp; nlinarith
  | cj :: cs2, b :: y, D, h => by
    simp only [rowOK] at h
    rw [codes_cons]
    have h1 := cnt_rC c ci (b :: y) D R (false :: codes cs2) cj.val 0 cj (by simp)
    have h2 : Runs (spec c) (.run (.rC ci cj) ![[], b :: y, false :: codes cs2, D, R, []])
        (.run (.rY ci cj) ![[], b :: y, codes cs2, D, R, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have hk := cj.isLt
    by_cases hb : (b && decide (ci = cj)) = true
    · have hb2 : b = true ∧ ci = cj := by simpa using hb
      have h3 : Runs (spec c) (.run (.rY ci cj) ![[], b :: y, codes cs2, D, R, []])
          (.run (.dr false 0) ![[], y, codes cs2, D, R, []]) 1 := by
        apply Runs.single; simp [step, popS, hb2]; funext i; fin_cases i <;> simp
      have h4 := drain c false [] y (codes cs2) D R
      refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
      simp; nlinarith
    · have hb' : ¬(b = true ∧ ci = cj) := by simpa using hb
      simp only [hb, Bool.false_eq_true, ite_false] at h
      have h3 : Runs (spec c) (.run (.rY ci cj) ![[], b :: y, codes cs2, D, R, []])
          (.run (.rC ci 0) ![[], y, codes cs2, code cj ++ D, R, []]) 1 := by
        apply Runs.single; simp [step, popS, hb']; funext i; fin_cases i <;> simp
      obtain ⟨t, ht, h4⟩ := inner_none ci R cs2 y (code cj ++ D) h
      refine ⟨_, ?_, ((h1.trans h2).trans h3).trans h4⟩
      simp [code_length] at ht ⊢; nlinarith

theorem codes_reverse_length (l : List (Fin c)) : (codes l.reverse).length = (codes l).length := by
  simp [codes, List.length_flatMap, List.sum_reverse]

theorem rows (cs : List (Fin c)) (P : ℕ) (hP : c + 2 * (codes cs).length + cs.length + 2 ≤ P) :
    ∀ (rs : List (Fin c)) (y : List Bool),
    ∃ t ≤ rs.length * P + ((c + 2) * cs.length + y.length + 2 * (codes cs).length + (codes rs).length + 10),
      Runs (spec c) (.run (.rR 0) ![[], y, codes cs, [], codes rs, []]) (out c (allOK c cs rs y)) t
  | [], [] => by
    have h1 : Runs (spec c) (.run (.rR 0) ![[], [], codes cs, [], codes ([] : List (Fin c)), []])
        (.run .fY ![[], [], codes cs, [], [], []]) 1 := by
      apply Runs.single; simp [step, popS, codes]; funext i; fin_cases i <;> simp [codes]
    have h2 : Runs (spec c) (.run .fY ![[], [], codes cs, [], [], []])
        (.run (.dr true 0) ![[], [], codes cs, [], [], []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have h3 := drain c true [] [] (codes cs) [] []
    refine ⟨_, ?_, by simpa [allOK] using (h1.trans h2).trans h3⟩
    simp; nlinarith
  | [], b :: y => by
    have h1 : Runs (spec c) (.run (.rR 0) ![[], b :: y, codes cs, [], codes ([] : List (Fin c)), []])
        (.run .fY ![[], b :: y, codes cs, [], [], []]) 1 := by
      apply Runs.single; simp [step, popS, codes]; funext i; fin_cases i <;> simp [codes]
    have h2 : Runs (spec c) (.run .fY ![[], b :: y, codes cs, [], [], []])
        (.run (.dr false 0) ![[], y, codes cs, [], [], []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have h3 := drain c false [] y (codes cs) [] []
    refine ⟨_, ?_, by simpa [allOK] using (h1.trans h2).trans h3⟩
    simp; nlinarith
  | ci :: rs, y => by
    have hk := ci.isLt
    have h1 := cnt_rR c y (codes cs) [] (false :: codes rs) ci.val 0 ci (by simp)
    have h2 : Runs (spec c) (.run (.rR ci) ![[], y, codes cs, [], false :: codes rs, []])
        (.run (.rC ci 0) ![[], y, codes cs, [], codes rs, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext i; fin_cases i <;> simp
    have hread : Runs (spec c) (.run (.rR 0) ![[], y, codes cs, [], codes (ci :: rs), []])
        (.run (.rC ci 0) ![[], y, codes cs, [], codes rs, []]) (ci.val + 1) := by
      rw [codes_cons]; exact h1.trans h2
    have hlen : (codes (ci :: rs)).length = ci.val + 1 + (codes rs).length := by
      rw [codes_cons]; simp; omega
    have hsm : (rs.length + 1) * P = rs.length * P + P := Nat.succ_mul _ _
    cases hrow : rowOK c ci cs y with
    | none =>
      obtain ⟨t, ht, h3⟩ := inner_none c ci (codes rs) cs y [] hrow
      have hv : allOK c cs (ci :: rs) y = false := by simp [allOK, hrow]
      refine ⟨_, ?_, hv ▸ hread.trans h3⟩
      simp only [List.length_cons, List.length_nil] at ht ⊢
      rw [hlen, hsm]; nlinarith
    | some y' =>
      have h3 := inner_some c ci (codes rs) cs y y' [] hrow
      have h4 := bk_run c y' (codes rs) cs.reverse []
      simp only [List.append_nil, List.reverse_reverse] at h3 h4
      obtain ⟨t, ht, h5⟩ := rows cs P hP rs y'
      have hy := rowOK_len c ci cs y y' hrow
      have hv : allOK c cs (ci :: rs) y = allOK c cs rs y' := by simp [allOK, hrow]
      rw [hv]
      refine ⟨_, ?_, ((hread.trans h3).trans h4).trans h5⟩
      rw [codes_reverse_length] at *
      simp only [List.length_cons]
      rw [hlen, hsm]; nlinarith

/-! ## Assembly -/

theorem spY_len : ∀ (u y w : List Bool), spY u = some (y, w) → 2 * y.length + 2 + w.length = u.length
  | true :: b :: r, y, w, h => by
    simp only [spY] at h
    cases hr : spY r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨y', w'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1, ← h.2]
      have := spY_len r y' w' hr
      simp; omega
  | false :: x :: r, y, w, h => by
    simp only [spY, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]; simp; omega
  | [], _, _, h => by simp [spY] at h
  | [true], _, _, h => by simp [spY] at h
  | [false], _, _, h => by simp [spY] at h

theorem rdW_len : ∀ (w : List Bool) (j : Fin c) (found : Option (Fin c)) (cs : List (Fin c)),
    rdW c j found w = some cs → c * cs.length ≤ w.length + j.val
  | [], j, found, cs, h => by
    by_cases hj : j.val = 0
    · simp only [rdW, hj, ite_true, Option.some.injEq] at h; subst h; simp
    · simp [rdW, hj] at h
  | b :: w, j, found, cs, h => by
    simp only [rdW] at h
    by_cases hb : (b && found.isSome) = true
    · simp [hb] at h
    by_cases hc : j.val + 1 = c
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_true] at h
      generalize hf : (if b = true then some j else found) = f' at h
      cases f' with
      | none => simp at h
      | some k =>
        cases hw : rdW c 0 none w with
        | none => rw [hw] at h; simp at h
        | some cs' =>
          rw [hw] at h
          simp only [Option.map_some, Option.some.injEq] at h
          subst h
          have := rdW_len w 0 none cs' hw
          simp at this ⊢; nlinarith
    · simp only [hb, hc, Bool.false_eq_true, ite_false, dite_false] at h
      have := rdW_len w _ _ cs h
      simp at this ⊢; omega

theorem main (u : List Bool) : ∃ t ≤ (2 * c + 20) * (u.length + 1) ^ 2,
    Runs (spec c) (.run .rA ![u, [], [], [], [], []]) (out c (chk c u)) t := by
  have hc1 : 1 ≤ c := NeZero.one_le
  cases hs : spY u with
  | none =>
    obtain ⟨t, ht, h⟩ := p1_none c u [] hs
    have hv : chk c u = false := by simp [chk, hs]
    refine ⟨t, ?_, hv ▸ h⟩
    simp at ht; nlinarith
  | some p =>
    obtain ⟨y, w⟩ := p
    have hl := spY_len u y w hs
    have h1 := p1_some c u y w [] hs
    have h2 := pY_run c w (y.reverse ++ []) []
    simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h1 h2
    cases hw : rdW c 0 none w with
    | none =>
      obtain ⟨t, ht, h3⟩ := rW_none c y w 0 none [] hw
      have hv : chk c u = false := by simp [chk, hs, hw]
      refine ⟨_, ?_, hv ▸ (h1.trans h2).trans h3⟩
      simp only [List.length_nil, add_zero] at ht
      have hwn : w.length + 1 ≤ u.length + 1 := by omega
      have hm := Nat.mul_le_mul_left (c + 2) hwn
      have hsq : u.length + 1 ≤ (u.length + 1) ^ 2 := by nlinarith
      have hm2 := Nat.mul_le_mul_left (2 * c + 20) hsq
      nlinarith
    | some cs =>
      have h3 := rW_some c y w 0 none [] cs hw
      have h4 := pC_run c y cs.reverse [] []
      simp only [List.append_nil, List.reverse_reverse] at h3 h4
      have hK := codes_length_le cs
      have hcs := length_le_codes cs
      have hW := rdW_len c w 0 none cs hw
      simp only [Fin.val_zero, add_zero] at hW
      obtain ⟨t, ht, h5⟩ := rows c cs (c + 2 * (codes cs).length + cs.length + 2) le_rfl cs y
      have hv : chk c u = allOK c cs cs y := by simp [chk, hs, hw]
      rw [hv]
      refine ⟨_, ?_, (((h1.trans h2).trans h3).trans h4).trans h5⟩
      rw [codes_reverse_length] at *
      set n := u.length
      set K := (codes cs).length
      have hKn : K ≤ n := by omega
      have hcn : cs.length ≤ n := by omega
      have hyn : y.length ≤ n := by omega
      have hP : cs.length * (c + 2 * K + cs.length + 2) ≤ n * (c + 3 * n + 2) :=
        Nat.mul_le_mul hcn (by omega)
      have hc2 : (c + 2) * cs.length ≤ (c + 2) * n := Nat.mul_le_mul_left _ hcn
      nlinarith

theorem upd6 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 6) w = ![w, [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd6' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (5 : Fin 6) w = ![[], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- **The colouring checker is a polynomial-time TM2 computation** (time `(2c + 20)(|u| + 1)²`). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (fun u => [chk c u]) :=
  StackMachine.computable (spec c) .rA 0 5 (fun u => [chk c u])
    (Polynomial.C (2 * c + 20) * (Polynomial.X + 1) ^ 2) fun u => by
      obtain ⟨t, ht, h⟩ := main c u
      refine ⟨t, by simpa using ht, ?_⟩
      rw [upd6, upd6']
      exact h

theorem computable_finite : ∀ k, Finite ((computable c).tm.Γ k) := fun _ => by
  change Finite Bool; infer_instance

end ColorCheck

#print axioms ColorCheck.computable
#print axioms ColorCheck.computable_finite
