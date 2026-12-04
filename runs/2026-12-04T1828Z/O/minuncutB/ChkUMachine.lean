import Closure.MinUncutBCChkUModel
import Closure.StackMachine
import Closure.StackMachines

/-!
# The uncut checker as a polynomial-time stack machine (O155 reader B, `reading_minuncut_c_approx`)

Adapted from reader B's Max-Cut cut checker (`runs/2026-12-04T1428Z/O/maxcutB/ChkMachine.lean`).
`UncutCheck.computable a b : TM2ComputableInPolyTime id id (fun u => [UncutModel.F a b u])`.

Stacks (`Fin 7`): 0 input, 1 the signs `C` (in order), 2 the row signs still to process `R` (later the halving
buffer `U`), 3 a temporary `D`, 4 the bits of the threshold `t` (LSB on top), 5 the unary count `T`, 6 the output.
Phases follow `UncutModel.spP`, `skN`, `rowCnt`/`allCnt` (same-side pairs), `rdQ` (the threshold frame after the
table), two pops of `T` (`p0`, `p1`) and the negated `cmp`, exactly (failure cases included); every verdict goes
through a drain chain that empties stacks 0–5 before writing it. Time cubic.
-/

open StackMachine StackMachines UncutModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace UncutCheck

variable (a b : ℕ)

inductive Q (a : ℕ)
  | rA | rB | rF | mS | sk | sk2 | rq | rq2 | mQ | rR
  | rC (si : Bool) | rY (si sj : Bool) | bk | p0 | p1 | cB
  | sb (j : Fin (2 * a + 1)) | h0 | h1 | mb
  | dr (v : Bool) (i : Fin 6) | hl
  deriving DecidableEq, Fintype

abbrev E : Fin 7 → List Bool := ![[], [], [], [], [], [], []]

@[simp] def spec : Spec (Fin 7) (Q a) where
  rd q := match q with
    | .rA | .rB | .rF | .sk | .sk2 | .rq | .rq2 => some 0
    | .rY _ _ => some 0
    | .mS | .mQ | .bk => some 3
    | .rR => some 2
    | .rC _ => some 1
    | .cB => some 4
    | .sb j => if j.val = 0 then none else some 5
    | .h0 | .h1 | .p0 | .p1 => some 5
    | .mb => some 2
    | .dr _ i => some i.castSucc
    | .hl => none
  δ q o := match q, o with
    | .rA, none => some (.dr false 0, E)
    | .rA, some true => some (.rB, E)
    | .rA, some false => some (.rF, E)
    | .rB, none => some (.dr false 0, E)
    | .rB, some x => some (.rA, ![[], [], [], [x], [], [], []])
    | .rF, none => some (.dr false 0, E)
    | .rF, some _ => some (.mS, E)
    | .mS, some x => some (.mS, ![[], [x], [x], [], [], [], []])
    | .mS, none => some (.sk, E)
    | .sk, some true => some (.sk2, E)
    | .sk, some false => some (.rR, E)
    | .sk, none => some (.dr false 0, E)
    | .sk2, some _ => some (.sk, E)
    | .sk2, none => some (.dr false 0, E)
    | .rq, some true => some (.rq2, E)
    | .rq, some false => some (.mQ, E)
    | .rq, none => some (.dr false 0, E)
    | .rq2, some x => some (.rq, ![[], [], [], [x], [], [], []])
    | .rq2, none => some (.dr false 0, E)
    | .mQ, some x => some (.mQ, ![[], [], [], [], [x], [], []])
    | .mQ, none => some (.p0, E)
    | .rR, some si => some (.rC si, E)
    | .rR, none => some (.rq, E)
    | .rC si, some sj => some (.rY si sj, ![[], [], [], [sj], [], [], []])
    | .rC _, none => some (.bk, E)
    | .rY si sj, o => some (.rC si, ![[], [], [], [], [],
        if (o.getD false && (si == sj)) then List.replicate b true else [], []])
    | .bk, some x => some (.bk, ![[], [x], [], [], [], [], []])
    | .bk, none => some (.rR, E)
    | .p0, none => some (.dr true 0, E)
    | .p0, some _ => some (.p1, E)
    | .p1, none => some (.dr true 0, E)
    | .p1, some _ => some (.cB, E)
    | .cB, none => some (.dr false 0, E)
    | .cB, some d => some (.sb (if d then ⟨2 * a, by omega⟩ else ⟨0, by omega⟩), E)
    | .sb j, none => if j.val = 0 then some (.h0, E) else some (.dr true 0, E)
    | .sb j, some _ => some (.sb ⟨j.val - 1, by omega⟩, E)
    | .h0, none => some (.mb, E)
    | .h0, some _ => some (.h1, E)
    | .h1, none => some (.mb, E)
    | .h1, some _ => some (.h0, ![[], [], [true], [], [], [], []])
    | .mb, some _ => some (.mb, ![[], [], [], [], [], [true], []])
    | .mb, none => some (.cB, E)
    | .dr v i, some _ => some (.dr v i, E)
    | .dr v i, none =>
      if i.val = 5 then some (.hl, ![[], [], [], [], [], [], [v]]) else some (.dr v (i + 1), E)
    | .hl, _ => none

abbrev out (v : Bool) : Cfg (Fin 7) (Q a) := .done ![[], [], [], [], [], [], [v]]

abbrev M := spec a b

/-! ## Drain -/

theorem d0 (v : Bool) (s1 s2 s3 s4 s5 : List Bool) : ∀ s0 : List Bool,
    Runs (M a b) (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []])
      (.run (.dr v 1) ![[], s1, s2, s3, s4, s5, []]) (s0.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 0) ![x :: s, s1, s2, s3, s4, s5, []])
        (.run (.dr v 0) ![s, s1, s2, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d0 v s1 s2 s3 s4 s5 s)

theorem d1 (v : Bool) (s2 s3 s4 s5 : List Bool) : ∀ s1 : List Bool,
    Runs (M a b) (.run (.dr v 1) ![[], s1, s2, s3, s4, s5, []])
      (.run (.dr v 2) ![[], [], s2, s3, s4, s5, []]) (s1.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 1) ![[], x :: s, s2, s3, s4, s5, []])
        (.run (.dr v 1) ![[], s, s2, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d1 v s2 s3 s4 s5 s)

theorem d2 (v : Bool) (s3 s4 s5 : List Bool) : ∀ s2 : List Bool,
    Runs (M a b) (.run (.dr v 2) ![[], [], s2, s3, s4, s5, []])
      (.run (.dr v 3) ![[], [], [], s3, s4, s5, []]) (s2.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 2) ![[], [], x :: s, s3, s4, s5, []])
        (.run (.dr v 2) ![[], [], s, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d2 v s3 s4 s5 s)

theorem d3 (v : Bool) (s4 s5 : List Bool) : ∀ s3 : List Bool,
    Runs (M a b) (.run (.dr v 3) ![[], [], [], s3, s4, s5, []])
      (.run (.dr v 4) ![[], [], [], [], s4, s5, []]) (s3.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 3) ![[], [], [], x :: s, s4, s5, []])
        (.run (.dr v 3) ![[], [], [], s, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d3 v s4 s5 s)

theorem d4 (v : Bool) (s5 : List Bool) : ∀ s4 : List Bool,
    Runs (M a b) (.run (.dr v 4) ![[], [], [], [], s4, s5, []])
      (.run (.dr v 5) ![[], [], [], [], [], s5, []]) (s4.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 4) ![[], [], [], [], x :: s, s5, []])
        (.run (.dr v 4) ![[], [], [], [], s, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d4 v s5 s)

theorem d5 (v : Bool) : ∀ s5 : List Bool,
    Runs (M a b) (.run (.dr v 5) ![[], [], [], [], [], s5, []]) (out a v) (s5.length + 2)
  | [] => by
    have h1 : Runs (M a b) (.run (.dr v 5) ![[], [], [], [], [], [], []])
        (.run .hl ![[], [], [], [], [], [], [v]]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .hl ![[], [], [], [], [], [], [v]]) (out a v) 1 := by sm_step
    exact h1.trans h2
  | x :: s => by
    have h1 : Runs (M a b) (.run (.dr v 5) ![[], [], [], [], [], x :: s, []])
        (.run (.dr v 5) ![[], [], [], [], [], s, []]) 1 := by sm_step
    exact (h1.trans (d5 v s)).cast (by simp; omega)

/-- **Drain.** -/
theorem drain (v : Bool) (s0 s1 s2 s3 s4 s5 : List Bool) :
    Runs (M a b) (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []]) (out a v)
      (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + 7) := by
  have := (((((d0 a b v s1 s2 s3 s4 s5 s0).trans (d1 a b v s2 s3 s4 s5 s1)).trans
    (d2 a b v s3 s4 s5 s2)).trans (d3 a b v s4 s5 s3)).trans (d4 a b v s5 s4)).trans (d5 a b v s5)
  exact this.cast (by omega)

theorem fail_drain {c : Cfg (Fin 7) (Q a)} {t : ℕ} (s0 s1 s2 s3 s4 s5 : List Bool) (v : Bool)
    (h : Runs (M a b) c (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []]) t) :
    Runs (M a b) c (out a v)
      (t + (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + 7)) :=
  h.trans (drain a b v s0 s1 s2 s3 s4 s5)

/-! ## Parsing -/

theorem p1_some : ∀ (u y w D : List Bool), spP u = some (y, w) →
    Runs (M a b) (.run .rA ![u, [], [], D, [], [], []]) (.run .mS ![w, [], [], y.reverse ++ D, [], [], []])
      (2 * y.length + 2)
  | true :: x :: r, y, w, D, h => by
    simp only [spP] at h
    cases hr : spP r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨y', w'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : Runs (M a b) (.run .rA ![true :: x :: r, [], [], D, [], [], []])
          (.run .rB ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
      have h2 : Runs (M a b) (.run .rB ![x :: r, [], [], D, [], [], []])
          (.run .rA ![r, [], [], x :: D, [], [], []]) 1 := by sm_step
      have := (h1.trans h2).trans (p1_some r y' w' (x :: D) hr)
      have e : 1 + 1 + (2 * y'.length + 2) = 2 * (x :: y').length + 2 := by simp; omega
      simpa using this.cast e
  | false :: x :: r, y, w, D, h => by
    simp only [spP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : Runs (M a b) (.run .rA ![false :: x :: r, [], [], D, [], [], []])
        (.run .rF ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rF ![x :: r, [], [], D, [], [], []])
        (.run .mS ![r, [], [], D, [], [], []]) 1 := by sm_step
    simpa using h1.trans h2
  | [], _, _, _, h => by simp [spP] at h
  | [true], _, _, _, h => by simp [spP] at h
  | [false], _, _, _, h => by simp [spP] at h

theorem p1_none : ∀ (u D : List Bool), spP u = none →
    ∃ t ≤ 2 * u.length + D.length + 9, Runs (M a b) (.run .rA ![u, [], [], D, [], [], []]) (out a false) t
  | [], D, _ => by
    have h1 : Runs (M a b) (.run .rA ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ h1⟩
  | [true], D, _ => by
    have h1 : Runs (M a b) (.run .rA ![[true], [], [], D, [], [], []])
        (.run .rB ![[], [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rB ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩
  | [false], D, _ => by
    have h1 : Runs (M a b) (.run .rA ![[false], [], [], D, [], [], []])
        (.run .rF ![[], [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rF ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩
  | true :: x :: r, D, h => by
    have hr : spP r = none := by
      simp only [spP] at h
      cases hr : spP r with
      | none => rfl
      | some p => rw [hr] at h; simp at h
    have h1 : Runs (M a b) (.run .rA ![true :: x :: r, [], [], D, [], [], []])
        (.run .rB ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rB ![x :: r, [], [], D, [], [], []])
        (.run .rA ![r, [], [], x :: D, [], [], []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := p1_none r (x :: D) hr
    exact ⟨_, by simp at ht ⊢; omega, (h1.trans h2).trans h3⟩
  | false :: x :: r, D, h => by simp [spP] at h

theorem mS_run (w : List Bool) : ∀ (l C R : List Bool),
    Runs (M a b) (.run .mS ![w, C, R, l, [], [], []]) (.run .sk ![w, l.reverse ++ C, l.reverse ++ R, [], [], [], []])
      (l.length + 1)
  | [], C, R => by sm_step
  | x :: l, C, R => by
    have h1 : Runs (M a b) (.run .mS ![w, C, R, x :: l, [], [], []])
        (.run .mS ![w, x :: C, x :: R, l, [], [], []]) 1 := by sm_step
    have := h1.trans (mS_run w l (x :: C) (x :: R))
    simpa [Nat.add_comm] using this

theorem sk_some (C R : List Bool) : ∀ (w r : List Bool), skN w = some r →
    ∃ t ≤ w.length + 1, Runs (M a b) (.run .sk ![w, C, R, [], [], [], []]) (.run .rR ![r, C, R, [], [], [], []]) t
  | true :: x :: w, r, h => by
    simp only [skN] at h
    have h1 : Runs (M a b) (.run .sk ![true :: x :: w, C, R, [], [], [], []])
        (.run .sk2 ![x :: w, C, R, [], [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .sk2 ![x :: w, C, R, [], [], [], []])
        (.run .sk ![w, C, R, [], [], [], []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := sk_some C R w r h
    exact ⟨_, by simp; omega, (h1.trans h2).trans h3⟩
  | false :: w, r, h => by
    simp only [skN, Option.some.injEq] at h; subst h
    exact ⟨1, by simp, by sm_step⟩
  | [], r, h => by simp [skN] at h
  | [true], r, h => by simp [skN] at h

theorem skN_len : ∀ (w r : List Bool), skN w = some r → r.length ≤ w.length
  | true :: x :: w, r, h => by simp only [skN] at h; have := skN_len w r h; simp; omega
  | false :: w, r, h => by simp only [skN, Option.some.injEq] at h; subst h; simp
  | [], r, h => by simp [skN] at h
  | [true], r, h => by simp [skN] at h

theorem sk_none (C R : List Bool) : ∀ w : List Bool, skN w = none →
    ∃ t ≤ w.length + C.length + R.length + 9, Runs (M a b) (.run .sk ![w, C, R, [], [], [], []]) (out a false) t
  | true :: x :: w, h => by
    simp only [skN] at h
    have h1 : Runs (M a b) (.run .sk ![true :: x :: w, C, R, [], [], [], []])
        (.run .sk2 ![x :: w, C, R, [], [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .sk2 ![x :: w, C, R, [], [], [], []])
        (.run .sk ![w, C, R, [], [], [], []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := sk_none C R w h
    exact ⟨_, by simp; omega, (h1.trans h2).trans h3⟩
  | false :: w, h => by simp [skN] at h
  | [], _ => by
    have h1 : Runs (M a b) (.run .sk ![[], C, R, [], [], [], []])
        (.run (.dr false 0) ![[], C, R, [], [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ h1⟩
  | [true], _ => by
    have h1 : Runs (M a b) (.run .sk ![[true], C, R, [], [], [], []])
        (.run .sk2 ![[], C, R, [], [], [], []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .sk2 ![[], C, R, [], [], [], []])
        (.run (.dr false 0) ![[], C, R, [], [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩

theorem rq_some (C R Tt : List Bool) : ∀ (w q y D : List Bool), rdQ w = some (q, y) →
    Runs (M a b) (.run .rq ![w, C, R, D, [], Tt, []]) (.run .mQ ![y, C, R, q.reverse ++ D, [], Tt, []])
      (2 * q.length + 1)
  | true :: x :: r, q, y, D, h => by
    simp only [rdQ] at h
    cases hr : rdQ r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨q', y'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have h1 : Runs (M a b) (.run .rq ![true :: x :: r, C, R, D, [], Tt, []])
          (.run .rq2 ![x :: r, C, R, D, [], Tt, []]) 1 := by sm_step
      have h2 : Runs (M a b) (.run .rq2 ![x :: r, C, R, D, [], Tt, []])
          (.run .rq ![r, C, R, x :: D, [], Tt, []]) 1 := by sm_step
      have := (h1.trans h2).trans (rq_some C R Tt r q' y' (x :: D) hr)
      have e : 1 + 1 + (2 * q'.length + 1) = 2 * (x :: q').length + 1 := by simp; omega
      simpa using this.cast e
  | false :: r, q, y, D, h => by
    simp only [rdQ, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simpa using (show Runs (M a b) (.run .rq ![false :: r, C, R, D, [], Tt, []])
        (.run .mQ ![r, C, R, D, [], Tt, []]) 1 by sm_step)
  | [], _, _, _, h => by simp [rdQ] at h
  | [true], _, _, _, h => by simp [rdQ] at h

theorem rdQ_len : ∀ (w q y : List Bool), rdQ w = some (q, y) → 2 * q.length + 1 + y.length = w.length
  | true :: x :: r, q, y, h => by
    simp only [rdQ] at h
    cases hr : rdQ r with
    | none => rw [hr] at h; simp at h
    | some p =>
      rw [hr] at h
      obtain ⟨q', y'⟩ := p
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := rdQ_len r q' y' hr; simp; omega
  | false :: r, q, y, h => by
    simp only [rdQ, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; simp; omega
  | [], _, _, h => by simp [rdQ] at h
  | [true], _, _, h => by simp [rdQ] at h

theorem rq_none (C R Tt : List Bool) : ∀ (w D : List Bool), rdQ w = none →
    ∃ t ≤ 2 * w.length + C.length + R.length + D.length + Tt.length + 9,
      Runs (M a b) (.run .rq ![w, C, R, D, [], Tt, []]) (out a false) t
  | true :: x :: w, D, h => by
    have hr : rdQ w = none := by
      simp only [rdQ] at h
      cases hr : rdQ w with
      | none => rfl
      | some p => rw [hr] at h; simp at h
    have h1 : Runs (M a b) (.run .rq ![true :: x :: w, C, R, D, [], Tt, []])
        (.run .rq2 ![x :: w, C, R, D, [], Tt, []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rq2 ![x :: w, C, R, D, [], Tt, []])
        (.run .rq ![w, C, R, x :: D, [], Tt, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := rq_none C R Tt w (x :: D) hr
    exact ⟨_, by simp at ht ⊢; omega, (h1.trans h2).trans h3⟩
  | false :: w, D, h => by simp [rdQ] at h
  | [], D, _ => by
    have h1 : Runs (M a b) (.run .rq ![[], C, R, D, [], Tt, []])
        (.run (.dr false 0) ![[], C, R, D, [], Tt, []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ h1⟩
  | [true], D, _ => by
    have h1 : Runs (M a b) (.run .rq ![[true], C, R, D, [], Tt, []])
        (.run .rq2 ![[], C, R, D, [], Tt, []]) 1 := by sm_step
    have h2 : Runs (M a b) (.run .rq2 ![[], C, R, D, [], Tt, []])
        (.run (.dr false 0) ![[], C, R, D, [], Tt, []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a b _ _ _ _ _ _ _ (h1.trans h2)⟩

theorem mQ_run (y C R Tt : List Bool) : ∀ (l Qs : List Bool),
    Runs (M a b) (.run .mQ ![y, C, R, l, Qs, Tt, []]) (.run .p0 ![y, C, R, [], l.reverse ++ Qs, Tt, []])
      (l.length + 1)
  | [], Qs => by sm_step
  | x :: l, Qs => by
    have h1 : Runs (M a b) (.run .mQ ![y, C, R, x :: l, Qs, Tt, []])
        (.run .mQ ![y, C, R, l, x :: Qs, Tt, []]) 1 := by sm_step
    have := h1.trans (mQ_run y C R Tt l (x :: Qs))
    simpa [Nat.add_comm] using this

end UncutCheck
