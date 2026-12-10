import Closure.StackMachines

/-!
# The translator machine for reader C's ETH closure (run 2026-12-10T1628Z, project eth)

A `StackMachine.Spec` over 5 Bool stacks (0 input, 1 reversed output, 2 template/counter,
3 scratch, 4 output). It reads reader C's header `1ⁿ0` while building `Nat.bits n` on stack 2 (a
binary counter; its length `Nat.size n` is the literal index width), then translates each clause:
a literal `1, p, bits(i)` becomes `!p, bits(i + p)` (an increment with carry, LSB first, counted
against the template), the clause end `0` becomes `3 − L` empty positions of `size n + 1` zeros.
At the end it clears the template and reverses stack 1 onto stack 4.

This file proves the run lemmas block by block on bit lists; `Closure.ETHCTrans` connects them with
the two encodings.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHCMachine

inductive Ret | hdr | lit (c : Fin 4) | pad (c : Fin 4)
  deriving DecidableEq, Fintype

inductive TQ
  | H | Inc | Rs (r : Ret) | Cl (c : Fin 4) | Sg (c : Fin 4) | CT (c : Fin 4) (cy : Bool)
  | CB (c : Fin 4) (cy : Bool) | Pad (c : Fin 4) | Em (c : Fin 4) | Clr | Fl
  deriving DecidableEq, Fintype

@[simp] def Ret.tgt : Ret → TQ
  | .hdr => .H
  | .lit c => .Cl (c + 1)
  | .pad c => .Pad (c + 1)

@[simp] def spec : Spec (Fin 5) TQ where
  rd q := match q with
    | .H => some 0
    | .Inc => some 2
    | .Rs _ => some 3
    | .Cl _ => some 0
    | .Sg _ => some 0
    | .CT _ _ => some 2
    | .CB _ _ => some 0
    | .Pad _ => none
    | .Em _ => some 2
    | .Clr => some 2
    | .Fl => some 1
  δ q o := match q, o with
    | .H, some true => some (.Inc, ![[], [true], [], [], []])
    | .H, _ => some (.Cl 0, ![[], [false], [], [], []])
    | .Inc, some true => some (.Inc, ![[], [], [], [false], []])
    | .Inc, _ => some (.Rs .hdr, ![[], [], [true], [], []])
    | .Rs r, some b => some (.Rs r, ![[], [], [b], [], []])
    | .Rs r, none => some (r.tgt, nil5)
    | .Cl c, some true => some (.Sg c, nil5)
    | .Cl c, some false => some (.Pad c, nil5)
    | .Cl _, none => some (.Clr, nil5)
    | .Sg c, some b => some (.CT c b, ![[], [!b], [], [], []])
    | .Sg _, none => some (.Clr, nil5)
    | .CT c cy, some x => some (.CB c cy, ![[], [], [], [x], []])
    | .CT c _, none => some (.Rs (.lit c), nil5)
    | .CB c cy, some b => some (.CT c (cy && b), ![[], [xor cy b], [], [], []])
    | .CB _ _, none => some (.Clr, nil5)
    | .Pad c, _ => if c = 3 then some (.Cl 0, nil5) else some (.Em c, ![[], [false], [], [], []])
    | .Em c, some x => some (.Em c, ![[], [false], [], [x], []])
    | .Em c, none => some (.Rs (.pad c), nil5)
    | .Clr, some _ => some (.Clr, nil5)
    | .Clr, none => some (.Fl, nil5)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [b]])
    | .Fl, none => none

/-- Streaming increment by `cy` (LSB first, fixed width, carry out dropped). -/
def incStream : Bool → List Bool → List Bool
  | _, [] => []
  | cy, b :: bs => xor cy b :: incStream (cy && b) bs

/-! ## Restore: scratch stack back onto the template -/

theorem rs_loop : ∀ (U : List Bool) (r : Ret) (a b C e : List Bool),
    Runs spec (.run (.Rs r) ![a, b, C, U, e]) (.run r.tgt ![a, b, U.reverse ++ C, [], e])
      (U.length + 1)
  | [], r, a, b, C, e => by
    apply Runs.single
    simp [step, popS]
    funext k; fin_cases k <;> simp
  | x :: U, r, a, b, C, e => by
    have h1 : Runs spec (.run (.Rs r) ![a, b, C, x :: U, e]) (.run (.Rs r) ![a, b, x :: C, U, e]) 1 := by
      sm_step
    have h := h1.trans (rs_loop U r a b (x :: C) e)
    have e1 : (x :: U).reverse ++ C = U.reverse ++ x :: C := by simp
    rw [e1]
    exact h.cast (by simp only [List.length_cons]; omega)

/-! ## Header: binary counter -/

theorem inc_pop : ∀ (j : ℕ) (a b r t e : List Bool),
    Runs spec (.run .Inc ![a, b, List.replicate j true ++ r, t, e])
      (.run .Inc ![a, b, r, List.replicate j false ++ t, e]) j
  | 0, a, b, r, t, e => by simpa using Runs.refl spec _
  | j + 1, a, b, r, t, e => by
    have h1 : Runs spec (.run .Inc ![a, b, List.replicate (j + 1) true ++ r, t, e])
        (.run .Inc ![a, b, List.replicate j true ++ r, false :: t, e]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a b r (false :: t) e)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a b e : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs spec (.run .Inc ![a, b, Nat.bits m, [], e])
      (.run .H ![a, b, Nat.bits (m + 1), [], e]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop j a b r [] e
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs spec (.run .Inc ![a, b, [], List.replicate j false, e])
        (.run (.Rs .hdr) ![a, b, [true], List.replicate j false, e]) 1 := by
      sm_step
    have h3 := rs_loop (List.replicate j false) .hdr a b [true] e
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩
  · have h2 : Runs spec (.run .Inc ![a, b, false :: r', List.replicate j false, e])
        (.run (.Rs .hdr) ![a, b, true :: r', List.replicate j false, e]) 1 := by
      sm_step
    have h3 := rs_loop (List.replicate j false) .hdr a b (true :: r') e
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc : List Bool), ∃ t ≤ j * (2 * (m + j) + 3) + 1,
    Runs spec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, [], []])
      (.run (.Cl 0) ![rest, false :: (List.replicate j true ++ acc), Nat.bits (m + j), [], []]) t
  | 0, m, rest, acc => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc => by
    have h1 : Runs spec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m, [], []])
        (.run .Inc ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m, [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_runs (List.replicate j true ++ false :: rest) (true :: acc) [] m
    obtain ⟨t₃, ht₃, h3⟩ := hdr_loop j (m + 1) rest (true :: acc)
    have e1 : List.replicate j true ++ true :: acc = List.replicate (j + 1) true ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : m + 1 + j = m + (j + 1) := by omega
    rw [e1, e2] at h3
    refine ⟨1 + t₂ + t₃, ?_, (h1.trans h2).trans h3⟩
    have : t₃ ≤ j * (2 * (m + (j + 1)) + 3) + 1 := by rw [← e2]; exact ht₃
    nlinarith

/-! ## Literal: copy the index with an increment, counted against the template -/

theorem ct_loop : ∀ (T B : List Bool), B.length = T.length → ∀ (c : Fin 4) (cy : Bool)
    (rest acc U : List Bool),
    Runs spec (.run (.CT c cy) ![B ++ rest, acc, T, U, []])
      (.run (.Rs (.lit c)) ![rest, (incStream cy B).reverse ++ acc, [], T.reverse ++ U, []])
      (2 * T.length + 1)
  | [], B, hB, c, cy, rest, acc, U => by
    have : B = [] := List.eq_nil_of_length_eq_zero (by simpa using hB)
    subst this
    apply Runs.single
    simp [step, popS, incStream]
    funext k; fin_cases k <;> simp
  | x :: T, B, hB, c, cy, rest, acc, U => by
    obtain ⟨b, B', rfl⟩ : ∃ b B', B = b :: B' := by
      cases B with
      | nil => simp at hB
      | cons b B' => exact ⟨b, B', rfl⟩
    have hB' : B'.length = T.length := by simpa using hB
    have h1 : Runs spec (.run (.CT c cy) ![(b :: B') ++ rest, acc, x :: T, U, []])
        (.run (.CB c cy) ![b :: (B' ++ rest), acc, T, x :: U, []]) 1 := by
      sm_step
    have h2 : Runs spec (.run (.CB c cy) ![b :: (B' ++ rest), acc, T, x :: U, []])
        (.run (.CT c (cy && b)) ![B' ++ rest, xor cy b :: acc, T, x :: U, []]) 1 := by
      sm_step
    have h3 := ct_loop T B' hB' c (cy && b) rest (xor cy b :: acc) (x :: U)
    have e1 : (incStream (cy && b) B').reverse ++ xor cy b :: acc =
        (incStream cy (b :: B')).reverse ++ acc := by simp [incStream]
    have e2 : T.reverse ++ x :: U = (x :: T).reverse ++ U := by simp
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem lit_run (c : Fin 4) (p : Bool) (B T rest acc : List Bool) (h : B.length = T.length) :
    Runs spec (.run (.Cl c) ![true :: p :: (B ++ rest), acc, T, [], []])
      (.run (.Cl (c + 1)) ![rest, ((!p) :: incStream p B).reverse ++ acc, T, [], []])
      (3 * T.length + 4) := by
  have h1 : Runs spec (.run (.Cl c) ![true :: p :: (B ++ rest), acc, T, [], []])
      (.run (.Sg c) ![p :: (B ++ rest), acc, T, [], []]) 1 := by
    sm_step
  have h2 : Runs spec (.run (.Sg c) ![p :: (B ++ rest), acc, T, [], []])
      (.run (.CT c p) ![B ++ rest, (!p) :: acc, T, [], []]) 1 := by
    sm_step
  have h3 := ct_loop T B h c p rest ((!p) :: acc) []
  have h4 := rs_loop (T.reverse ++ []) (.lit c) rest ((incStream p B).reverse ++ (!p) :: acc) [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, Ret.tgt] at h3 h4
  have e1 : (incStream p B).reverse ++ (!p) :: acc = ((!p) :: incStream p B).reverse ++ acc := by
    simp
  rw [e1] at h3 h4
  exact (((h1.trans h2).trans h3).trans h4).cast (by omega)

/-! ## Padding: an empty position is `|T| + 1` zeros -/

theorem em_loop : ∀ (T : List Bool) (c : Fin 4) (In acc U : List Bool),
    Runs spec (.run (.Em c) ![In, acc, T, U, []])
      (.run (.Rs (.pad c)) ![In, List.replicate T.length false ++ acc, [], T.reverse ++ U, []])
      (T.length + 1)
  | [], c, In, acc, U => by
    apply Runs.single
    simp [step, popS]
    funext k; fin_cases k <;> simp
  | x :: T, c, In, acc, U => by
    have h1 : Runs spec (.run (.Em c) ![In, acc, x :: T, U, []])
        (.run (.Em c) ![In, false :: acc, T, x :: U, []]) 1 := by
      sm_step
    have h3 := em_loop T c In (false :: acc) (x :: U)
    have e1 : List.replicate T.length false ++ false :: acc =
        List.replicate (x :: T).length false ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : T.reverse ++ x :: U = (x :: T).reverse ++ U := by simp
    rw [e1, e2] at h3
    exact (h1.trans h3).cast (by simp only [List.length_cons]; omega)

theorem pad_run (c : Fin 4) (hc : c ≠ 3) (T In acc : List Bool) :
    Runs spec (.run (.Pad c) ![In, acc, T, [], []])
      (.run (.Pad (c + 1)) ![In, List.replicate (T.length + 1) false ++ acc, T, [], []])
      (2 * T.length + 3) := by
  have h1 : Runs spec (.run (.Pad c) ![In, acc, T, [], []])
      (.run (.Em c) ![In, false :: acc, T, [], []]) 1 := by
    apply Runs.single
    simp [step, popS, hc]
    funext k; fin_cases k <;> simp
  have h2 := em_loop T c In (false :: acc) []
  have h3 := rs_loop (T.reverse ++ []) (.pad c) In (List.replicate T.length false ++ false :: acc) [] []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, Ret.tgt] at h2 h3
  have e1 : List.replicate T.length false ++ false :: acc =
      List.replicate (T.length + 1) false ++ acc := by
    simp [List.replicate_succ', List.append_assoc]
  rw [e1] at h2 h3
  exact ((h1.trans h2).trans h3).cast (by omega)

theorem pad3_run (T In acc : List Bool) :
    Runs spec (.run (.Pad 3) ![In, acc, T, [], []]) (.run (.Cl 0) ![In, acc, T, [], []]) 1 := by
  apply Runs.single
  simp [step, popS]
  try (funext k; fin_cases k <;> simp)

theorem end_run (c : Fin 4) (T R : List Bool) :
    Runs spec (.run (.Cl c) ![[], R, T, [], []]) (.done ![[], [], [], [], R.reverse])
      (T.length + R.length + 3) := by
  have h1 : Runs spec (.run (.Cl c) ![[], R, T, [], []]) (.run .Clr ![[], R, T, [], []]) 1 := by
    sm_step
  have clr : ∀ T : List Bool, Runs spec (.run .Clr ![[], R, T, [], []]) (.run .Fl ![[], R, [], [], []])
      (T.length + 1) := by
    intro T
    induction T with
    | nil => sm_step
    | cons x T ih =>
      have h : Runs spec (.run .Clr ![[], R, x :: T, [], []]) (.run .Clr ![[], R, T, [], []]) 1 := by
        sm_step
      exact (h.trans ih).cast (by simp only [List.length_cons]; omega)
  have fl : ∀ (R O : List Bool), Runs spec (.run .Fl ![[], R, [], [], O])
      (.done ![[], [], [], [], R.reverse ++ O]) (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro O
      apply Runs.single
      simp [step, popS]
      try (funext k; fin_cases k <;> simp)
    | cons x R ih =>
      intro O
      have h : Runs spec (.run .Fl ![[], x :: R, [], [], O]) (.run .Fl ![[], R, [], [], x :: O]) 1 := by
        sm_step
      have h' := ih (x :: O)
      have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
      rw [e] at h'
      exact (h.trans h').cast (by simp only [List.length_cons]; omega)
  have h3 := fl R []
  rw [List.append_nil] at h3
  exact ((h1.trans (clr T)).trans h3).cast (by omega)

end ETHCMachine
