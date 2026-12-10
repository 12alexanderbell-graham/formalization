import Closure.StackMachines

/-!
# Widening machine for reader C's Theorem 2 closure (run 2026-12-10T1828Z)

`widenTM` reads `1ⁿ0` followed by blocks of width `size n + 1` and writes `1³0 1ⁿ⁺⁴0` followed by
every block padded with `size (n+4) − size n` zeros. Seven Bool stacks: 0 In, 1 R (output, reversed),
2 A (template `Nat.bits n`), 3 B (template `Nat.bits (n+4)`), 4 TA, 5 TB (scratch), 6 Out.

* Header: B starts as `bits 4`; each `1` of the header increments A and B (binary counters).
* Body: per block, one bit is copied, then `size n` bits are copied counted against A while B is
  walked, then a zero is written for every remaining bit of B; both templates are restored.
* End: A and B are cleared, R is reversed onto Out.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC2Widen

inductive WQ
  | St | H | IA | IB | RA (r : Bool) | RB (r : Bool) | Bk | LB | LA | LI | CA | CB | Fl
  deriving DecidableEq, Fintype

/-- Where restoring A goes: header (`false`) to the B increment, body (`true`) to the next block. -/
@[simp] def raT : Bool → WQ
  | false => .IB
  | true => .Bk

/-- Where restoring B goes: header (`false`) back to reading, body (`true`) to restoring A. -/
@[simp] def rbT : Bool → WQ
  | false => .H
  | true => .RA true

@[simp] def nil7 : Fin 7 → List Bool := ![[], [], [], [], [], [], []]

@[simp] def wspec : Spec (Fin 7) WQ where
  rd q := match q with
    | .St => none
    | .H => some 0
    | .IA => some 2
    | .IB => some 3
    | .RA _ => some 4
    | .RB _ => some 5
    | .Bk => some 0
    | .LB => some 3
    | .LA => some 2
    | .LI => some 0
    | .CA => some 2
    | .CB => some 3
    | .Fl => some 1
  δ q o := match q, o with
    | .St, _ => some (.H, ![[], [false, true, true, true], [], [false, false, true], [], [], []])
    | .H, some true => some (.IA, ![[], [true], [], [], [], [], []])
    | .H, some false => some (.Bk, ![[], [false, true, true, true, true], [], [], [], [], []])
    | .H, none => none
    | .IA, some true => some (.IA, ![[], [], [], [], [false], [], []])
    | .IA, _ => some (.RA false, ![[], [], [true], [], [], [], []])
    | .IB, some true => some (.IB, ![[], [], [], [], [], [false], []])
    | .IB, _ => some (.RB false, ![[], [], [], [true], [], [], []])
    | .RA r, some x => some (.RA r, ![[], [], [x], [], [], [], []])
    | .RA r, none => some (raT r, nil7)
    | .RB r, some x => some (.RB r, ![[], [], [], [x], [], [], []])
    | .RB r, none => some (rbT r, nil7)
    | .Bk, some b => some (.LB, ![[], [b], [], [], [], [], []])
    | .Bk, none => some (.CA, nil7)
    | .LB, some x => some (.LA, ![[], [], [], [], [], [x], []])
    | .LB, none => some (.RB true, nil7)
    | .LA, some x => some (.LI, ![[], [], [], [], [x], [], []])
    | .LA, none => some (.LB, ![[], [false], [], [], [], [], []])
    | .LI, some b => some (.LB, ![[], [b], [], [], [], [], []])
    | .LI, none => none
    | .CA, some _ => some (.CA, nil7)
    | .CA, none => some (.CB, nil7)
    | .CB, some _ => some (.CB, nil7)
    | .CB, none => some (.Fl, nil7)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [], [], [b]])
    | .Fl, none => none

theorem upd7 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd7' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-! ## Restoring the templates -/

theorem ra_loop (r : Bool) (a b B TB e : List Bool) : ∀ (X A : List Bool),
    Runs wspec (.run (.RA r) ![a, b, A, B, X, TB, e])
      (.run (.RA r) ![a, b, X.reverse ++ A, B, [], TB, e]) X.length
  | [], A => by simpa using Runs.refl wspec (.run (.RA r) ![a, b, A, B, [], TB, e])
  | x :: X, A => by
    have h1 : Runs wspec (.run (.RA r) ![a, b, A, B, x :: X, TB, e])
        (.run (.RA r) ![a, b, x :: A, B, X, TB, e]) 1 := by sm_step
    have h2 := ra_loop r a b B TB e X (x :: A)
    have e1 : X.reverse ++ x :: A = (x :: X).reverse ++ A := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem rb_loop (r : Bool) (a b A TA e : List Bool) : ∀ (X B : List Bool),
    Runs wspec (.run (.RB r) ![a, b, A, B, TA, X, e])
      (.run (.RB r) ![a, b, A, X.reverse ++ B, TA, [], e]) X.length
  | [], B => by simpa using Runs.refl wspec (.run (.RB r) ![a, b, A, B, TA, [], e])
  | x :: X, B => by
    have h1 : Runs wspec (.run (.RB r) ![a, b, A, B, TA, x :: X, e])
        (.run (.RB r) ![a, b, A, x :: B, TA, X, e]) 1 := by sm_step
    have h2 := rb_loop r a b A TA e X (x :: B)
    have e1 : X.reverse ++ x :: B = (x :: X).reverse ++ B := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-! ## Header: two binary counters -/

theorem ia_pop : ∀ (j : ℕ) (a b r B t : List Bool),
    Runs wspec (.run .IA ![a, b, List.replicate j true ++ r, B, t, [], []])
      (.run .IA ![a, b, r, B, List.replicate j false ++ t, [], []]) j
  | 0, a, b, r, B, t => by simpa using Runs.refl wspec _
  | j + 1, a, b, r, B, t => by
    have h1 : Runs wspec (.run .IA ![a, b, List.replicate (j + 1) true ++ r, B, t, [], []])
        (.run .IA ![a, b, List.replicate j true ++ r, B, false :: t, [], []]) 1 := by
      sm_step
    have := h1.trans (ia_pop j a b r B (false :: t))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem ib_pop : ∀ (j : ℕ) (a b A r t : List Bool),
    Runs wspec (.run .IB ![a, b, A, List.replicate j true ++ r, [], t, []])
      (.run .IB ![a, b, A, r, [], List.replicate j false ++ t, []]) j
  | 0, a, b, A, r, t => by simpa using Runs.refl wspec _
  | j + 1, a, b, A, r, t => by
    have h1 : Runs wspec (.run .IB ![a, b, A, List.replicate (j + 1) true ++ r, [], t, []])
        (.run .IB ![a, b, A, List.replicate j true ++ r, [], false :: t, []]) 1 := by
      sm_step
    have := h1.trans (ib_pop j a b A r (false :: t))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_A (a b B : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs wspec (.run .IA ![a, b, Nat.bits m, B, [], [], []])
      (.run .IB ![a, b, Nat.bits (m + 1), B, [], [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := ia_pop j a b r B []
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · simp only [incL]
    have h2 : Runs wspec (.run .IA ![a, b, [], B, List.replicate j false, [], []])
        (.run (.RA false) ![a, b, [true], B, List.replicate j false, [], []]) 1 := by
      sm_step
    have h3 := ra_loop false a b B [] [] (List.replicate j false) [true]
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs wspec (.run (.RA false) ![a, b, List.replicate j false ++ [true], B, [], [], []])
        (.run .IB ![a, b, List.replicate j false ++ [true], B, [], [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩
  · simp only [incL]
    have h2 : Runs wspec (.run .IA ![a, b, false :: r', B, List.replicate j false, [], []])
        (.run (.RA false) ![a, b, true :: r', B, List.replicate j false, [], []]) 1 := by
      sm_step
    have h3 := ra_loop false a b B [] [] (List.replicate j false) (true :: r')
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs wspec (.run (.RA false) ![a, b, List.replicate j false ++ true :: r', B, [], [], []])
        (.run .IB ![a, b, List.replicate j false ++ true :: r', B, [], [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩

theorem inc_B (a b A : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs wspec (.run .IB ![a, b, A, Nat.bits m, [], [], []])
      (.run .H ![a, b, A, Nat.bits (m + 1), [], [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := ib_pop j a b A r []
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · simp only [incL]
    have h2 : Runs wspec (.run .IB ![a, b, A, [], [], List.replicate j false, []])
        (.run (.RB false) ![a, b, A, [true], [], List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rb_loop false a b A [] [] (List.replicate j false) [true]
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs wspec (.run (.RB false) ![a, b, A, List.replicate j false ++ [true], [], [], []])
        (.run .H ![a, b, A, List.replicate j false ++ [true], [], [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩
  · simp only [incL]
    have h2 : Runs wspec (.run .IB ![a, b, A, false :: r', [], List.replicate j false, []])
        (.run (.RB false) ![a, b, A, true :: r', [], List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rb_loop false a b A [] [] (List.replicate j false) (true :: r')
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs wspec (.run (.RB false) ![a, b, A, List.replicate j false ++ true :: r', [], [], []])
        (.run .H ![a, b, A, List.replicate j false ++ true :: r', [], [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc : List Bool), ∃ t ≤ j * (4 * (m + j) + 24) + 1,
    Runs wspec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, Nat.bits (m + 4),
        [], [], []])
      (.run .Bk ![rest, false :: true :: true :: true :: true :: (List.replicate j true ++ acc),
        Nat.bits (m + j), Nat.bits (m + 4 + j), [], [], []]) t
  | 0, m, rest, acc => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc => by
    have h1 : Runs wspec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m,
          Nat.bits (m + 4), [], [], []])
        (.run .IA ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m,
          Nat.bits (m + 4), [], [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_A (List.replicate j true ++ false :: rest) (true :: acc)
      (Nat.bits (m + 4)) m
    obtain ⟨t₃, ht₃, h3⟩ := inc_B (List.replicate j true ++ false :: rest) (true :: acc)
      (Nat.bits (m + 1)) (m + 4)
    obtain ⟨t₄, ht₄, h4⟩ := hdr_loop j (m + 1) rest (true :: acc)
    have e1 : List.replicate j true ++ true :: acc = List.replicate (j + 1) true ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    rw [show m + 1 + 4 = m + 4 + 1 by omega] at h4
    rw [show m + 4 + 1 + j = m + 4 + (j + 1) by omega, show m + 1 + j = m + (j + 1) by omega,
      e1] at h4
    refine ⟨1 + t₂ + t₃ + t₄, ?_, ((h1.trans h2).trans h3).trans h4⟩
    nlinarith

/-! ## Body: one block -/

theorem lb_loop2 (rest : List Bool) : ∀ (B acc TA TB : List Bool),
    Runs wspec (.run .LB ![rest, acc, [], B, TA, TB, []])
      (.run (.RB true) ![rest, List.replicate B.length false ++ acc, [], [], TA, B.reverse ++ TB, []])
      (2 * B.length + 1)
  | [], acc, TA, TB => by sm_step
  | x :: B, acc, TA, TB => by
    have h1 : Runs wspec (.run .LB ![rest, acc, [], x :: B, TA, TB, []])
        (.run .LA ![rest, acc, [], B, TA, x :: TB, []]) 1 := by sm_step
    have h2 : Runs wspec (.run .LA ![rest, acc, [], B, TA, x :: TB, []])
        (.run .LB ![rest, false :: acc, [], B, TA, x :: TB, []]) 1 := by sm_step
    have h3 := lb_loop2 rest B (false :: acc) TA (x :: TB)
    have e1 : List.replicate B.length false ++ false :: acc =
        List.replicate (x :: B).length false ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : B.reverse ++ x :: TB = (x :: B).reverse ++ TB := by simp
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem lb_loop1 : ∀ (A Bits B rest acc TA TB : List Bool), Bits.length = A.length →
    A.length ≤ B.length →
    Runs wspec (.run .LB ![Bits ++ rest, acc, A, B, TA, TB, []])
      (.run .LB ![rest, Bits.reverse ++ acc, [], B.drop A.length, A.reverse ++ TA,
        (B.take A.length).reverse ++ TB, []]) (3 * A.length)
  | [], Bits, B, rest, acc, TA, TB, hb, _ => by
    have : Bits = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    subst this
    simpa using Runs.refl wspec (.run .LB ![rest, acc, [], B, TA, TB, []])
  | a :: A, Bits, B, rest, acc, TA, TB, hb, hAB => by
    obtain ⟨b, Bits', rfl⟩ : ∃ b Bits', Bits = b :: Bits' := by
      cases Bits with
      | nil => simp at hb
      | cons b Bits' => exact ⟨b, Bits', rfl⟩
    obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
      cases B with
      | nil => simp at hAB
      | cons x B' => exact ⟨x, B', rfl⟩
    have h1 : Runs wspec (.run .LB ![(b :: Bits') ++ rest, acc, a :: A, x :: B', TA, TB, []])
        (.run .LA ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, []]) 1 := by sm_step
    have h2 : Runs wspec (.run .LA ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, []])
        (.run .LI ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, []]) 1 := by sm_step
    have h3 : Runs wspec (.run .LI ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, []])
        (.run .LB ![Bits' ++ rest, b :: acc, A, B', a :: TA, x :: TB, []]) 1 := by sm_step
    have h4 := lb_loop1 A Bits' B' rest (b :: acc) (a :: TA) (x :: TB)
      (by simpa using hb) (by simpa using hAB)
    have e1 : Bits'.reverse ++ b :: acc = (b :: Bits').reverse ++ acc := by simp
    have e2 : A.reverse ++ a :: TA = (a :: A).reverse ++ TA := by simp
    have e3 : B'.drop A.length = (x :: B').drop (a :: A).length := by simp
    have e4 : (B'.take A.length).reverse ++ x :: TB =
        ((x :: B').take (a :: A).length).reverse ++ TB := by simp
    rw [e1, e2, e3, e4] at h4
    exact (((h1.trans h2).trans h3).trans h4).cast (by simp only [List.length_cons]; omega)

theorem block_run (A B : List Bool) (hAB : A.length ≤ B.length) (b0 : Bool)
    (Bits rest acc : List Bool) (hB : Bits.length = A.length) :
    Runs wspec (.run .Bk ![(b0 :: Bits) ++ rest, acc, A, B, [], [], []])
      (.run .Bk ![rest, ((b0 :: Bits) ++ List.replicate (B.length - A.length) false).reverse ++ acc,
        A, B, [], [], []]) (2 * A.length + 3 * B.length + 4) := by
  have h1 : Runs wspec (.run .Bk ![(b0 :: Bits) ++ rest, acc, A, B, [], [], []])
      (.run .LB ![Bits ++ rest, b0 :: acc, A, B, [], [], []]) 1 := by sm_step
  have h2 := lb_loop1 A Bits B rest (b0 :: acc) [] [] hB hAB
  simp only [List.append_nil] at h2
  have h12 := h1.trans h2
  have h3 := lb_loop2 rest (B.drop A.length) (Bits.reverse ++ b0 :: acc) A.reverse
    (B.take A.length).reverse
  have eR : List.replicate (B.drop A.length).length false ++ (Bits.reverse ++ b0 :: acc) =
      ((b0 :: Bits) ++ List.replicate (B.length - A.length) false).reverse ++ acc := by
    simp [List.reverse_replicate]
  have eB : (B.drop A.length).reverse ++ (B.take A.length).reverse = B.reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [eR, eB] at h3
  generalize ((b0 :: Bits) ++ List.replicate (B.length - A.length) false).reverse ++ acc = R' at h3 ⊢
  have h4 := rb_loop true rest R' [] A.reverse [] B.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h4
  have h5 : Runs wspec (.run (.RB true) ![rest, R', [], B, A.reverse, [], []])
      (.run (.RA true) ![rest, R', [], B, A.reverse, [], []]) 1 := by sm_step
  have h6 := ra_loop true rest R' B [] [] A.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h6
  have h7 : Runs wspec (.run (.RA true) ![rest, R', A, B, [], [], []])
      (.run .Bk ![rest, R', A, B, [], [], []]) 1 := by sm_step
  exact (((((h12.trans h3).trans h4).trans h5).trans h6).trans h7).cast
    (by simp only [List.length_drop]; omega)

theorem blocks_run (A B : List Bool) (hAB : A.length ≤ B.length) :
    ∀ (blocks : List (List Bool)) (acc : List Bool), (∀ b ∈ blocks, b.length = A.length + 1) →
    Runs wspec (.run .Bk ![blocks.flatten, acc, A, B, [], [], []])
      (.run .Bk ![[], (blocks.flatMap (fun b => b ++ List.replicate (B.length - A.length) false)).reverse
        ++ acc, A, B, [], [], []]) (blocks.length * (2 * A.length + 3 * B.length + 4))
  | [], acc, _ => by simpa using Runs.refl wspec (.run .Bk ![[], acc, A, B, [], [], []])
  | blk :: bs, acc, hb => by
    obtain ⟨b0, Bits, rfl⟩ : ∃ b0 Bits, blk = b0 :: Bits := by
      cases blk with
      | nil => have := hb [] (by simp); simp at this
      | cons b0 Bits => exact ⟨b0, Bits, rfl⟩
    have hBits : Bits.length = A.length := by
      have := hb (b0 :: Bits) (by simp); simpa using this
    have h1 := block_run A B hAB b0 Bits bs.flatten acc hBits
    have h2 := blocks_run A B hAB bs (((b0 :: Bits) ++ List.replicate (B.length - A.length) false).reverse ++ acc)
      (fun b hb' => hb b (List.mem_cons_of_mem _ hb'))
    have e1 : ((b0 :: Bits) :: bs).flatten = (b0 :: Bits) ++ bs.flatten := rfl
    have e2 : (bs.flatMap (fun b => b ++ List.replicate (B.length - A.length) false)).reverse ++
        (((b0 :: Bits) ++ List.replicate (B.length - A.length) false).reverse ++ acc) =
        (((b0 :: Bits) :: bs).flatMap
          (fun b => b ++ List.replicate (B.length - A.length) false)).reverse ++ acc := by
      simp
    rw [e1, ← e2]
    exact (h1.trans h2).cast (by simp only [List.length_cons]; ring)

theorem fm_len (k d : ℕ) : ∀ blocks : List (List Bool), (∀ b ∈ blocks, b.length = k) →
    (blocks.flatMap (fun b => b ++ List.replicate d false)).length = blocks.length * (k + d)
  | [], _ => by simp
  | b :: bs, h => by
    have e1 := fm_len k d bs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have e2 := h b (by simp)
    simp only [List.flatMap_cons, List.length_append, List.length_replicate, List.length_cons, e1, e2]
    ring

/-! ## End: clear the templates, reverse the output -/

theorem ca_loop (R B : List Bool) : ∀ A : List Bool,
    Runs wspec (.run .CA ![[], R, A, B, [], [], []]) (.run .CB ![[], R, [], B, [], [], []]) (A.length + 1)
  | [] => by sm_step
  | x :: A => by
    have h : Runs wspec (.run .CA ![[], R, x :: A, B, [], [], []])
        (.run .CA ![[], R, A, B, [], [], []]) 1 := by sm_step
    exact (h.trans (ca_loop R B A)).cast (by simp only [List.length_cons]; omega)

theorem cb_loop (R : List Bool) : ∀ B : List Bool,
    Runs wspec (.run .CB ![[], R, [], B, [], [], []]) (.run .Fl ![[], R, [], [], [], [], []]) (B.length + 1)
  | [] => by sm_step
  | x :: B => by
    have h : Runs wspec (.run .CB ![[], R, [], x :: B, [], [], []])
        (.run .CB ![[], R, [], B, [], [], []]) 1 := by sm_step
    exact (h.trans (cb_loop R B)).cast (by simp only [List.length_cons]; omega)

theorem fl_loop : ∀ (R O : List Bool),
    Runs wspec (.run .Fl ![[], R, [], [], [], [], O]) (.done ![[], [], [], [], [], [], R.reverse ++ O])
      (R.length + 1)
  | [], O => by
    apply Runs.single
    simp [step, popS]
  | x :: R, O => by
    have h : Runs wspec (.run .Fl ![[], x :: R, [], [], [], [], O])
        (.run .Fl ![[], R, [], [], [], [], x :: O]) 1 := by sm_step
    have h' := fl_loop R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

theorem final_run (A B R : List Bool) :
    Runs wspec (.run .Bk ![[], R, A, B, [], [], []]) (.done ![[], [], [], [], [], [], R.reverse])
      (A.length + B.length + R.length + 4) := by
  have h1 : Runs wspec (.run .Bk ![[], R, A, B, [], [], []]) (.run .CA ![[], R, A, B, [], [], []]) 1 := by
    sm_step
  have h4 := fl_loop R []
  rw [List.append_nil] at h4
  exact (((h1.trans (ca_loop R B A)).trans (cb_loop R B)).trans h4).cast (by omega)

/-! ## The whole run -/

theorem bits4 : Nat.bits (0 + 4) = [false, false, true] := by
  rw [show (0 : ℕ) + 4 = 0 + 1 + 1 + 1 + 1 from rfl, bits_succ, bits_succ, bits_succ, bits_succ,
    Nat.zero_bits]
  rfl

theorem widen_run (n : ℕ) (blocks : List (List Bool))
    (hb : ∀ b ∈ blocks, b.length = Nat.size n + 1) :
    ∃ t ≤ 100 * (n + 1) ^ 2 * (blocks.length + 1),
      Runs wspec (.run .St ![List.replicate n true ++ false :: blocks.flatten, [], [], [], [], [], []])
        (.done ![[], [], [], [], [], [], List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++
          false :: blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false))])
        t := by
  have hA : (Nat.bits n).length = Nat.size n := Nat.size_eq_bits_len n
  have hB : (Nat.bits (n + 4)).length = Nat.size (n + 4) := Nat.size_eq_bits_len (n + 4)
  have hab : Nat.size n ≤ Nat.size (n + 4) := Nat.size_le_size (by omega)
  have hbn : Nat.size (n + 4) ≤ n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
  have h0 : Runs wspec (.run .St ![List.replicate n true ++ false :: blocks.flatten, [], [], [], [], [], []])
      (.run .H ![List.replicate n true ++ false :: blocks.flatten, [false, true, true, true], Nat.bits 0,
        Nat.bits (0 + 4), [], [], []]) 1 := by
    rw [bits4, Nat.zero_bits]
    sm_step
  obtain ⟨t₁, ht₁, h1⟩ := hdr_loop n 0 blocks.flatten [false, true, true, true]
  rw [show 0 + 4 + n = n + 4 by omega, show 0 + n = n by omega] at h1
  have h2 := blocks_run (Nat.bits n) (Nat.bits (n + 4)) (by rw [hA, hB]; exact hab) blocks
    (false :: true :: true :: true :: true :: (List.replicate n true ++ [false, true, true, true]))
    (by rw [hA]; exact hb)
  rw [hA, hB] at h2
  have h3 := final_run (Nat.bits n) (Nat.bits (n + 4))
    ((blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false)).reverse ++
      false :: true :: true :: true :: true :: (List.replicate n true ++ [false, true, true, true]))
  rw [hA, hB] at h3
  have hR := fm_len (Nat.size n + 1) (Nat.size (n + 4) - Nat.size n) blocks hb
  rw [show Nat.size n + 1 + (Nat.size (n + 4) - Nat.size n) = Nat.size (n + 4) + 1 by omega] at hR
  have eR : ((blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false)).reverse ++
      false :: true :: true :: true :: true :: (List.replicate n true ++ [false, true, true, true])).reverse =
      List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++
        false :: blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false)) := by
    rw [List.replicate_add, show List.replicate 3 true = [true, true, true] from rfl,
      show List.replicate 4 true = [true, true, true, true] from rfl]
    simp [List.reverse_replicate]
  rw [eR] at h3
  refine ⟨_, ?_, ((h0.trans h1).trans h2).trans h3⟩
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_replicate,
    List.length_nil, hR]
  have k1 : blocks.length * (2 * Nat.size n + 3 * Nat.size (n + 4) + 4) ≤ blocks.length * (5 * n + 24) :=
    Nat.mul_le_mul_left _ (by omega)
  have k2 : blocks.length * (Nat.size (n + 4) + 1) ≤ blocks.length * (n + 5) :=
    Nat.mul_le_mul_left _ (by omega)
  have k3 : blocks.length * (6 * n + 29) ≤ blocks.length * (100 * (n + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (by nlinarith)
  nlinarith

/-- The widening machine. -/
noncomputable abbrev widenTM : Turing.FinTM2 := StackMachine.tm wspec .St 0 6

/-- **Widen every block.** Input: `n` ones, a zero, then blocks of width `Nat.size n + 1` (not parsed).
Output: three ones, a zero, `n + 4` ones, a zero, then each block followed by `Nat.size (n + 4) - Nat.size n` zeros. -/
theorem widen_outputs (n : ℕ) (blocks : List (List Bool))
    (hb : ∀ b ∈ blocks, b.length = Nat.size n + 1) :
    ∃ t ≤ 100 * (n + 1) ^ 2 * (blocks.length + 1),
      Nonempty (Turing.TM2OutputsInTime widenTM
        (List.replicate n true ++ false :: blocks.flatten)
        (some (List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false ::
          blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false)))) t) := by
  obtain ⟨t, ht, h⟩ := widen_run n blocks hb
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList widenTM (List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++
    false :: blocks.flatMap (fun b => b ++ List.replicate (Nat.size (n + 4) - Nat.size n) false))))
  rw [init_eq, halt_eq, upd7, upd7']
  exact (tm2_iter wspec _ _).trans (congrArg (Option.map emb) h)

end ETHC2Widen

#print axioms ETHC2Widen.widen_outputs
