import Closure.MinUncutB2APopModel
import Closure.StackMachine
import Closure.StackMachines

/-!
# The count checker's last stage as a polynomial-time stack machine (O155 reader B, `reading_minuncut_2cnf_approx`)

`PopCheck.spec a`, following `PopModel.F a` exactly (failure cases included). Stacks (`Fin 7`): 0 input, 1 the first
part `x` (in order), 2 the halving buffer, 3 a temporary `D`, 4 the digits `q` (LSB on top), 5 the unary count `T`,
6 the output. Phases: split the pair code (`rA`, `rB`, `rF`; `x` reversed onto `D`), move `D` onto stack 1 (`mS`),
count two units per `true` of the rest of the input (`ct`), read `x` as reader B's `encNat` (`rN`, `rN2`), move the
digits onto stack 4 (`mQ`), two pops of `T` (`p0`, `p1`), then the negated halving comparison of the uncut checker
(`runs/2026-12-04T1828Z/O/minuncutB/ChkUMachine.lean`, from which the drain, parse and comparison lemmas are copied).
Every verdict goes through a drain that empties stacks 0–5.
-/

open StackMachine StackMachines PopModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace PopCheck

variable (a : ℕ)

inductive Q (a : ℕ)
  | rA | rB | rF | mS | ct | rN | rN2 (x : Bool) | mQ | p0 | p1 | cB
  | sb (j : Fin (2 * a + 1)) | h0 | h1 | mb
  | dr (v : Bool) (i : Fin 6) | hl
  deriving DecidableEq, Fintype

abbrev E : Fin 7 → List Bool := ![[], [], [], [], [], [], []]

@[simp] def spec : Spec (Fin 7) (Q a) where
  rd q := match q with
    | .rA | .rB | .rF | .ct => some 0
    | .mS | .mQ => some 3
    | .rN | .rN2 _ => some 1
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
    | .mS, some x => some (.mS, ![[], [x], [], [], [], [], []])
    | .mS, none => some (.ct, E)
    | .ct, some true => some (.ct, ![[], [], [], [], [], [true, true], []])
    | .ct, some false => some (.ct, E)
    | .ct, none => some (.rN, E)
    | .rN, some x => some (.rN2 x, E)
    | .rN, none => some (.dr false 0, E)
    | .rN2 x, some y => if x = y then some (.rN, ![[], [], [], [x], [], [], []])
        else if x then some (.mQ, E) else some (.dr false 0, E)
    | .rN2 _, none => some (.dr false 0, E)
    | .mQ, some x => some (.mQ, ![[], [], [], [], [x], [], []])
    | .mQ, none => some (.p0, E)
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

abbrev M := spec a

/-! ## Drain -/

theorem d0 (v : Bool) (s1 s2 s3 s4 s5 : List Bool) : ∀ s0 : List Bool,
    Runs (M a) (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []])
      (.run (.dr v 1) ![[], s1, s2, s3, s4, s5, []]) (s0.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 0) ![x :: s, s1, s2, s3, s4, s5, []])
        (.run (.dr v 0) ![s, s1, s2, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d0 v s1 s2 s3 s4 s5 s)

theorem d1 (v : Bool) (s2 s3 s4 s5 : List Bool) : ∀ s1 : List Bool,
    Runs (M a) (.run (.dr v 1) ![[], s1, s2, s3, s4, s5, []])
      (.run (.dr v 2) ![[], [], s2, s3, s4, s5, []]) (s1.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 1) ![[], x :: s, s2, s3, s4, s5, []])
        (.run (.dr v 1) ![[], s, s2, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d1 v s2 s3 s4 s5 s)

theorem d2 (v : Bool) (s3 s4 s5 : List Bool) : ∀ s2 : List Bool,
    Runs (M a) (.run (.dr v 2) ![[], [], s2, s3, s4, s5, []])
      (.run (.dr v 3) ![[], [], [], s3, s4, s5, []]) (s2.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 2) ![[], [], x :: s, s3, s4, s5, []])
        (.run (.dr v 2) ![[], [], s, s3, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d2 v s3 s4 s5 s)

theorem d3 (v : Bool) (s4 s5 : List Bool) : ∀ s3 : List Bool,
    Runs (M a) (.run (.dr v 3) ![[], [], [], s3, s4, s5, []])
      (.run (.dr v 4) ![[], [], [], [], s4, s5, []]) (s3.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 3) ![[], [], [], x :: s, s4, s5, []])
        (.run (.dr v 3) ![[], [], [], s, s4, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d3 v s4 s5 s)

theorem d4 (v : Bool) (s5 : List Bool) : ∀ s4 : List Bool,
    Runs (M a) (.run (.dr v 4) ![[], [], [], [], s4, s5, []])
      (.run (.dr v 5) ![[], [], [], [], [], s5, []]) (s4.length + 1)
  | [] => by sm_step
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 4) ![[], [], [], [], x :: s, s5, []])
        (.run (.dr v 4) ![[], [], [], [], s, s5, []]) 1 := by sm_step
    simpa [Nat.add_comm] using h1.trans (d4 v s5 s)

theorem d5 (v : Bool) : ∀ s5 : List Bool,
    Runs (M a) (.run (.dr v 5) ![[], [], [], [], [], s5, []]) (out a v) (s5.length + 2)
  | [] => by
    have h1 : Runs (M a) (.run (.dr v 5) ![[], [], [], [], [], [], []])
        (.run .hl ![[], [], [], [], [], [], [v]]) 1 := by sm_step
    have h2 : Runs (M a) (.run .hl ![[], [], [], [], [], [], [v]]) (out a v) 1 := by sm_step
    exact h1.trans h2
  | x :: s => by
    have h1 : Runs (M a) (.run (.dr v 5) ![[], [], [], [], [], x :: s, []])
        (.run (.dr v 5) ![[], [], [], [], [], s, []]) 1 := by sm_step
    exact (h1.trans (d5 v s)).cast (by simp; omega)

/-- **Drain.** -/
theorem drain (v : Bool) (s0 s1 s2 s3 s4 s5 : List Bool) :
    Runs (M a) (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []]) (out a v)
      (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + 7) := by
  have := (((((d0 a v s1 s2 s3 s4 s5 s0).trans (d1 a v s2 s3 s4 s5 s1)).trans
    (d2 a v s3 s4 s5 s2)).trans (d3 a v s4 s5 s3)).trans (d4 a v s5 s4)).trans (d5 a v s5)
  exact this.cast (by omega)

theorem fail_drain {c : Cfg (Fin 7) (Q a)} {t : ℕ} (s0 s1 s2 s3 s4 s5 : List Bool) (v : Bool)
    (h : Runs (M a) c (.run (.dr v 0) ![s0, s1, s2, s3, s4, s5, []]) t) :
    Runs (M a) c (out a v)
      (t + (s0.length + s1.length + s2.length + s3.length + s4.length + s5.length + 7)) :=
  h.trans (drain a v s0 s1 s2 s3 s4 s5)

/-! ## Parsing -/

theorem p1_some : ∀ (u y w D : List Bool), spP u = some (y, w) →
    Runs (M a) (.run .rA ![u, [], [], D, [], [], []]) (.run .mS ![w, [], [], y.reverse ++ D, [], [], []])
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
      have h1 : Runs (M a) (.run .rA ![true :: x :: r, [], [], D, [], [], []])
          (.run .rB ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
      have h2 : Runs (M a) (.run .rB ![x :: r, [], [], D, [], [], []])
          (.run .rA ![r, [], [], x :: D, [], [], []]) 1 := by sm_step
      have := (h1.trans h2).trans (p1_some r y' w' (x :: D) hr)
      have e : 1 + 1 + (2 * y'.length + 2) = 2 * (x :: y').length + 2 := by simp; omega
      simpa using this.cast e
  | false :: x :: r, y, w, D, h => by
    simp only [spP, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have h1 : Runs (M a) (.run .rA ![false :: x :: r, [], [], D, [], [], []])
        (.run .rF ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .rF ![x :: r, [], [], D, [], [], []])
        (.run .mS ![r, [], [], D, [], [], []]) 1 := by sm_step
    simpa using h1.trans h2
  | [], _, _, _, h => by simp [spP] at h
  | [true], _, _, _, h => by simp [spP] at h
  | [false], _, _, _, h => by simp [spP] at h

theorem p1_none : ∀ (u D : List Bool), spP u = none →
    ∃ t ≤ 2 * u.length + D.length + 9, Runs (M a) (.run .rA ![u, [], [], D, [], [], []]) (out a false) t
  | [], D, _ => by
    have h1 : Runs (M a) (.run .rA ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a _ _ _ _ _ _ _ h1⟩
  | [true], D, _ => by
    have h1 : Runs (M a) (.run .rA ![[true], [], [], D, [], [], []])
        (.run .rB ![[], [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .rB ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩
  | [false], D, _ => by
    have h1 : Runs (M a) (.run .rA ![[false], [], [], D, [], [], []])
        (.run .rF ![[], [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .rF ![[], [], [], D, [], [], []])
        (.run (.dr false 0) ![[], [], [], D, [], [], []]) 1 := by sm_step
    exact ⟨_, by simp <;> omega, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩
  | true :: x :: r, D, h => by
    have hr : spP r = none := by
      simp only [spP] at h
      cases hr : spP r with
      | none => rfl
      | some p => rw [hr] at h; simp at h
    have h1 : Runs (M a) (.run .rA ![true :: x :: r, [], [], D, [], [], []])
        (.run .rB ![x :: r, [], [], D, [], [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .rB ![x :: r, [], [], D, [], [], []])
        (.run .rA ![r, [], [], x :: D, [], [], []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := p1_none r (x :: D) hr
    exact ⟨_, by simp at ht ⊢; omega, (h1.trans h2).trans h3⟩
  | false :: x :: r, D, h => by simp [spP] at h

theorem mS_run (w : List Bool) : ∀ (l C : List Bool),
    Runs (M a) (.run .mS ![w, C, [], l, [], [], []]) (.run .ct ![w, l.reverse ++ C, [], [], [], [], []])
      (l.length + 1)
  | [], C => by sm_step
  | x :: l, C => by
    have h1 : Runs (M a) (.run .mS ![w, C, [], x :: l, [], [], []])
        (.run .mS ![w, x :: C, [], l, [], [], []]) 1 := by sm_step
    have := h1.trans (mS_run w l (x :: C))
    simpa [Nat.add_comm] using this

theorem ct_run (C : List Bool) : ∀ (l : List Bool) (T : ℕ),
    Runs (M a) (.run .ct ![l, C, [], [], [], List.replicate T true, []])
      (.run .rN ![[], C, [], [], [], List.replicate (T + 2 * l.count true) true, []]) (l.length + 1)
  | [], T => by simpa using (show Runs (M a) (.run .ct ![[], C, [], [], [], List.replicate T true, []])
      (.run .rN ![[], C, [], [], [], List.replicate T true, []]) 1 by sm_step)
  | true :: l, T => by
    have h1 : Runs (M a) (.run .ct ![true :: l, C, [], [], [], List.replicate T true, []])
        (.run .ct ![l, C, [], [], [], List.replicate (T + 2) true, []]) 1 := by
      apply Runs.single; simp [step, popS]; funext k; fin_cases k <;> simp [List.replicate_succ]
    have := h1.trans (ct_run C l (T + 2))
    rw [show T + 2 + 2 * l.count true = T + 2 * (true :: l).count true by simp; ring] at this
    exact this.cast (by simp; omega)
  | false :: l, T => by
    have h1 : Runs (M a) (.run .ct ![false :: l, C, [], [], [], List.replicate T true, []])
        (.run .ct ![l, C, [], [], [], List.replicate T true, []]) 1 := by sm_step
    have := h1.trans (ct_run C l T)
    simpa [Nat.add_comm] using this

theorem rN_some (Tt : List Bool) : ∀ (x q D : List Bool), rdN x = some q →
    ∃ r : List Bool, r.length ≤ x.length ∧ ∃ t ≤ x.length + 1,
      Runs (M a) (.run .rN ![[], x, [], D, [], Tt, []]) (.run .mQ ![[], r, [], q.reverse ++ D, [], Tt, []]) t
  | u :: v :: r, q, D, h => by
    by_cases huv : u = v
    · subst huv
      simp only [rdN, if_true] at h
      cases hr : rdN r with
      | none => rw [hr] at h; simp at h
      | some q' =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have h1 : Runs (M a) (.run .rN ![[], u :: u :: r, [], D, [], Tt, []])
            (.run (.rN2 u) ![[], u :: r, [], D, [], Tt, []]) 1 := by sm_step
        have h2 : Runs (M a) (.run (.rN2 u) ![[], u :: r, [], D, [], Tt, []])
            (.run .rN ![[], r, [], u :: D, [], Tt, []]) 1 := by sm_step
        obtain ⟨r', hr', t, ht, h3⟩ := rN_some Tt r q' (u :: D) hr
        have hR : Runs (M a) (.run .rN ![[], u :: u :: r, [], D, [], Tt, []])
            (.run .mQ ![[], r', [], (u :: q').reverse ++ D, [], Tt, []]) (1 + 1 + t) := by
          rw [List.reverse_cons, List.append_assoc]; exact (h1.trans h2).trans h3
        exact ⟨r', by simp; omega, _, by simp; omega, hR⟩
    · cases u
      · simp [rdN, huv] at h
      · simp only [rdN, huv, if_false, if_true, Option.some.injEq] at h; subst h
        have hv : v = false := by cases v <;> simp_all
        subst hv
        have h1 : Runs (M a) (.run .rN ![[], true :: false :: r, [], D, [], Tt, []])
            (.run (.rN2 true) ![[], false :: r, [], D, [], Tt, []]) 1 := by sm_step
        have h2 : Runs (M a) (.run (.rN2 true) ![[], false :: r, [], D, [], Tt, []])
            (.run .mQ ![[], r, [], D, [], Tt, []]) 1 := by sm_step
        have hR : Runs (M a) (.run .rN ![[], true :: false :: r, [], D, [], Tt, []])
            (.run .mQ ![[], r, [], [].reverse ++ D, [], Tt, []]) (1 + 1) := by simpa using h1.trans h2
        exact ⟨r, by simp; omega, _, by simp, hR⟩
  | [], q, D, h => by simp [rdN] at h
  | [_], q, D, h => by simp [rdN] at h

theorem rN_none (Tt : List Bool) : ∀ (x D : List Bool), rdN x = none →
    ∃ t ≤ 2 * x.length + D.length + Tt.length + 9,
      Runs (M a) (.run .rN ![[], x, [], D, [], Tt, []]) (out a false) t
  | u :: v :: r, D, h => by
    by_cases huv : u = v
    · subst huv
      simp only [rdN, if_true] at h
      have hr : rdN r = none := by
        cases hr : rdN r with
        | none => rfl
        | some p => rw [hr] at h; simp at h
      have h1 : Runs (M a) (.run .rN ![[], u :: u :: r, [], D, [], Tt, []])
          (.run (.rN2 u) ![[], u :: r, [], D, [], Tt, []]) 1 := by sm_step
      have h2 : Runs (M a) (.run (.rN2 u) ![[], u :: r, [], D, [], Tt, []])
          (.run .rN ![[], r, [], u :: D, [], Tt, []]) 1 := by sm_step
      obtain ⟨t, ht, h3⟩ := rN_none Tt r (u :: D) hr
      exact ⟨_, by simp at ht ⊢; omega, (h1.trans h2).trans h3⟩
    · cases u
      · have hv : v = true := by cases v <;> simp_all
        subst hv
        have h1 : Runs (M a) (.run .rN ![[], false :: true :: r, [], D, [], Tt, []])
            (.run (.rN2 false) ![[], true :: r, [], D, [], Tt, []]) 1 := by sm_step
        have h2 : Runs (M a) (.run (.rN2 false) ![[], true :: r, [], D, [], Tt, []])
            (.run (.dr false 0) ![[], r, [], D, [], Tt, []]) 1 := by sm_step
        exact ⟨_, by simp; omega, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩
      · simp [rdN, huv] at h
  | [], D, _ => by
    have h1 : Runs (M a) (.run .rN ![[], [], [], D, [], Tt, []])
        (.run (.dr false 0) ![[], [], [], D, [], Tt, []]) 1 := by sm_step
    exact ⟨_, by simp; omega, fail_drain a _ _ _ _ _ _ _ h1⟩
  | [u], D, _ => by
    have h1 : Runs (M a) (.run .rN ![[], [u], [], D, [], Tt, []])
        (.run (.rN2 u) ![[], [], [], D, [], Tt, []]) 1 := by sm_step
    have h2 : Runs (M a) (.run (.rN2 u) ![[], [], [], D, [], Tt, []])
        (.run (.dr false 0) ![[], [], [], D, [], Tt, []]) 1 := by sm_step
    exact ⟨_, by simp; omega, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩

theorem rdN_len : ∀ (x q : List Bool), rdN x = some q → q.length ≤ x.length
  | u :: v :: r, q, h => by
    by_cases huv : u = v
    · subst huv
      simp only [rdN, if_true] at h
      cases hr : rdN r with
      | none => rw [hr] at h; simp at h
      | some q' =>
        rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        have := rdN_len r q' hr; simp; omega
    · cases u
      · simp [rdN, huv] at h
      · simp only [rdN, huv, if_false, if_true, Option.some.injEq] at h; subst h; simp
  | [], q, h => by simp [rdN] at h
  | [_], q, h => by simp [rdN] at h

theorem mQ_run (y C R Tt : List Bool) : ∀ (l Qs : List Bool),
    Runs (M a) (.run .mQ ![y, C, R, l, Qs, Tt, []]) (.run .p0 ![y, C, R, [], l.reverse ++ Qs, Tt, []])
      (l.length + 1)
  | [], Qs => by sm_step
  | x :: l, Qs => by
    have h1 : Runs (M a) (.run .mQ ![y, C, R, x :: l, Qs, Tt, []])
        (.run .mQ ![y, C, R, l, x :: Qs, Tt, []]) 1 := by sm_step
    have := h1.trans (mQ_run y C R Tt l (x :: Qs))
    simpa [Nat.add_comm] using this

/-! ## Comparison -/

theorem halve (Y C L : List Bool) : ∀ (T U : ℕ),
    Runs (M a) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate T true, []])
      (.run .mb ![Y, C, List.replicate (U + T / 2) true, [], L, [], []]) (T + 1)
  | 0, U => by sm_step
  | 1, U => by
    have h1 : Runs (M a) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate 1 true, []])
        (.run .h1 ![Y, C, List.replicate U true, [], L, [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .h1 ![Y, C, List.replicate U true, [], L, [], []])
        (.run .mb ![Y, C, List.replicate U true, [], L, [], []]) 1 := by sm_step
    simpa using h1.trans h2
  | T + 2, U => by
    have h1 : Runs (M a) (.run .h0 ![Y, C, List.replicate U true, [], L, List.replicate (T + 2) true, []])
        (.run .h1 ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .h1 ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []])
        (.run .h0 ![Y, C, List.replicate (U + 1) true, [], L, List.replicate T true, []]) 1 := by sm_step
    have := (h1.trans h2).trans (halve Y C L T (U + 1))
    have e1 : U + 1 + T / 2 = U + (T + 2) / 2 := by omega
    rw [e1] at this
    exact this.cast (by omega)

theorem mb_run (Y C L : List Bool) : ∀ (U T : ℕ),
    Runs (M a) (.run .mb ![Y, C, List.replicate U true, [], L, List.replicate T true, []])
      (.run .cB ![Y, C, [], [], L, List.replicate (T + U) true, []]) (U + 1)
  | 0, T => by sm_step
  | U + 1, T => by
    have h1 : Runs (M a) (.run .mb ![Y, C, List.replicate (U + 1) true, [], L, List.replicate T true, []])
        (.run .mb ![Y, C, List.replicate U true, [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have := h1.trans (mb_run Y C L U (T + 1))
    rw [show T + 1 + U = T + (U + 1) by omega] at this
    exact this.cast (by omega)

theorem sb_ok (Y C L : List Bool) : ∀ (j : ℕ) (h : j < 2 * a + 1) (T : ℕ), j ≤ T →
    Runs (M a) (.run (.sb ⟨j, h⟩) ![Y, C, [], [], L, List.replicate T true, []])
      (.run .h0 ![Y, C, [], [], L, List.replicate (T - j) true, []]) (j + 1)
  | 0, h, T, _ => by sm_step
  | j + 1, h, T + 1, hj => by
    have h1 : Runs (M a) (.run (.sb ⟨j + 1, h⟩) ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run (.sb ⟨j, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    have := h1.trans (sb_ok Y C L j (by omega) T (by omega))
    rw [show T + 1 - (j + 1) = T - j by omega]
    exact this.cast (by omega)
  | j + 1, h, 0, hj => by omega

theorem sb_fail (Y C L : List Bool) : ∀ (j : ℕ) (h : j < 2 * a + 1) (T : ℕ), T < j →
    Runs (M a) (.run (.sb ⟨j, h⟩) ![Y, C, [], [], L, List.replicate T true, []])
      (.run (.dr true 0) ![Y, C, [], [], L, [], []]) (T + 1)
  | 0, h, T, hj => by omega
  | j + 1, h, 0, hj => by sm_step
  | j + 1, h, T + 1, hj => by
    have h1 : Runs (M a) (.run (.sb ⟨j + 1, h⟩) ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run (.sb ⟨j, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    exact (h1.trans (sb_fail Y C L j (by omega) T (by omega))).cast (by omega)

theorem cmp_run (Y C : List Bool) (T0 : ℕ) : ∀ (L : List Bool) (T : ℕ), T ≤ T0 →
    ∃ t ≤ (L.length + 1) * (2 * a + 2 * T0 + Y.length + C.length + 10),
      Runs (M a) (.run .cB ![Y, C, [], [], L, List.replicate T true, []]) (out a (!PopModel.cmp a L T)) t
  | [], T, hT => by
    have h1 : Runs (M a) (.run .cB ![Y, C, [], [], [], List.replicate T true, []])
        (.run (.dr false 0) ![Y, C, [], [], [], List.replicate T true, []]) 1 := by sm_step
    refine ⟨_, ?_, by simpa [PopModel.cmp] using fail_drain a _ _ _ _ _ _ _ h1⟩
    simp; omega
  | false :: L, T, hT => by
    have h1 : Runs (M a) (.run .cB ![Y, C, [], [], false :: L, List.replicate T true, []])
        (.run (.sb ⟨0, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    have h2 := sb_ok a Y C L 0 (by omega) T (Nat.zero_le _)
    have h3 := halve a Y C L T 0
    have h4 := mb_run a Y C L (0 + T / 2) 0
    simp only [Nat.sub_zero, List.replicate_zero] at h2 h3 h4
    obtain ⟨t, ht, h5⟩ := cmp_run Y C T0 L (T / 2) (le_trans (Nat.div_le_self _ _) hT)
    simp only [Nat.zero_add] at h3 h4
    refine ⟨_, ?_, (((h1.trans h2).trans h3).trans h4).trans (by simpa [PopModel.cmp] using h5)⟩
    have : T / 2 ≤ T := Nat.div_le_self _ _
    simp only [List.length_cons]; nlinarith
  | true :: L, T, hT => by
    have h1 : Runs (M a) (.run .cB ![Y, C, [], [], true :: L, List.replicate T true, []])
        (.run (.sb ⟨2 * a, by omega⟩) ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    by_cases hc : T < 2 * a
    · have h2 := sb_fail a Y C L (2 * a) (by omega) T hc
      have hv : (!PopModel.cmp a (true :: L) T) = true := by simp [PopModel.cmp, hc]
      rw [hv]
      refine ⟨_, ?_, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩
      simp only [List.length_cons, List.length_nil]; nlinarith
    · have h2 := sb_ok a Y C L (2 * a) (by omega) T (by omega)
      have h3 := halve a Y C L (T - 2 * a) 0
      have h4 := mb_run a Y C L (0 + (T - 2 * a) / 2) 0
      simp only [List.replicate_zero, Nat.zero_add] at h3 h4
      obtain ⟨t, ht, h5⟩ := cmp_run Y C T0 L ((T - 2 * a) / 2) (le_trans (Nat.div_le_self _ _) (by omega))
      have hv : PopModel.cmp a (true :: L) T = PopModel.cmp a L ((T - 2 * a) / 2) := by
        simp [PopModel.cmp, hc]
      refine ⟨_, ?_, hv ▸ (((h1.trans h2).trans h3).trans h4).trans h5⟩
      have e1 : T - 2 * a ≤ T0 := by omega
      have e2 : (T - 2 * a) / 2 ≤ T0 := by omega
      simp only [List.length_cons]
      generalize hK : 2 * a + 2 * T0 + Y.length + C.length + 10 = K at ht ⊢
      have : (L.length + 1 + 1) * K = (L.length + 1) * K + K := by ring
      omega

/-! ## The two pops and the verdict -/

theorem pops (Y C L : List Bool) (T : ℕ) :
    ∃ t ≤ (L.length + 1) * (2 * a + 2 * T + Y.length + C.length + 10) + T + Y.length + C.length +
        L.length + 12,
      Runs (M a) (.run .p0 ![Y, C, [], [], L, List.replicate T true, []]) (out a (verd a L T)) t := by
  match T with
  | 0 =>
    have h1 : Runs (M a) (.run .p0 ![Y, C, [], [], L, List.replicate 0 true, []])
        (.run (.dr true 0) ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have hv : verd a L 0 = true := by simp [verd]
    rw [hv]
    refine ⟨_, ?_, fail_drain a _ _ _ _ _ _ _ h1⟩
    simp; nlinarith
  | 1 =>
    have h1 : Runs (M a) (.run .p0 ![Y, C, [], [], L, List.replicate 1 true, []])
        (.run .p1 ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .p1 ![Y, C, [], [], L, [], []])
        (.run (.dr true 0) ![Y, C, [], [], L, [], []]) 1 := by sm_step
    have hv : verd a L 1 = true := by simp [verd]
    rw [hv]
    refine ⟨_, ?_, fail_drain a _ _ _ _ _ _ _ (h1.trans h2)⟩
    simp; nlinarith
  | T + 2 =>
    have h1 : Runs (M a) (.run .p0 ![Y, C, [], [], L, List.replicate (T + 2) true, []])
        (.run .p1 ![Y, C, [], [], L, List.replicate (T + 1) true, []]) 1 := by sm_step
    have h2 : Runs (M a) (.run .p1 ![Y, C, [], [], L, List.replicate (T + 1) true, []])
        (.run .cB ![Y, C, [], [], L, List.replicate T true, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := cmp_run a Y C T L T le_rfl
    have hv : verd a L (T + 2) = !PopModel.cmp a L T := by simp [verd]
    refine ⟨_, ?_, hv ▸ (h1.trans h2).trans h3⟩
    have : (L.length + 1) * (2 * a + 2 * T + Y.length + C.length + 10) ≤
        (L.length + 1) * (2 * a + 2 * (T + 2) + Y.length + C.length + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    omega

end PopCheck
