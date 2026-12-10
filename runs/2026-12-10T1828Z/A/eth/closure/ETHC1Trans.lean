import Closure.ETHCTrans
import Closure.ETHC2Widen
import Closure.ETHC2Assemble

/-!
# Reader C's word, prefixed by `1ᵏ0`, to the frozen word of the lifted formula (run 2026-12-10T1828Z)

`trans1TM` reads `1ᵏ 0`, then reader C's word `1ⁿ 0 clauses` (`ReaderETHC.encInst`), and writes
`MainResults.encInput k` of the formula with every literal lifted to `n + 4` variables
(`ClosureETH.liftLit`), with `k` positions per clause. It generalises `ETHCMachine` (k = 3, no
widening) and `ETHC2Widen` (widening). Nine Bool stacks:
0 In, 1 R (output, reversed), 2 A (template `Nat.bits n`), 3 B (template `Nat.bits (n+4)`),
4 TA, 5 TB (scratch for A, B), 6 K (unary template `1ᵏ`), 7 KS (scratch for K), 8 Out.

* `1ᵏ0`: each `1` goes to R and to K; the `0` goes to R and `bits 4` is put on B.
* `1ⁿ0`: each `1` goes to R and increments A and B (binary counters); the `0` writes `11110` (reversed).
* A literal `1, p, bits_{size n}(i)` pops one position of K onto KS and writes `!p` then
  `incStream p (bits i)` (counted against A, B walked alongside) then a zero per remaining bit of B;
  A and B are restored. The clause end `0` writes, for every remaining position of K (moved to KS),
  `|B| + 1` zeros, then moves KS back onto K.
* At the end of the input A, B, K are cleared and R is reversed onto Out.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ETHC1Trans

inductive Q
  | K0 | H | IA | IB | RA (r : Bool) | RB (r : Bool) | Cl | Pk | Sg | LB (cy : Bool) | LA (cy : Bool)
  | LI (cy : Bool) | Pd | Z | RZ | RK | CA | CB | CK | Fl
  deriving DecidableEq, Fintype

/-- Where restoring A goes: header (`false`) to the B increment, literal (`true`) to the next clause item. -/
@[simp] def raT : Bool → Q
  | false => .IB
  | true => .Cl

/-- Where restoring B goes: header (`false`) back to reading, literal (`true`) to restoring A. -/
@[simp] def rbT : Bool → Q
  | false => .H
  | true => .RA true

@[simp] def nil9 : Fin 9 → List Bool := ![[], [], [], [], [], [], [], [], []]

@[simp] def tspec : Spec (Fin 9) Q where
  rd q := match q with
    | .K0 => some 0
    | .H => some 0
    | .IA => some 2
    | .IB => some 3
    | .RA _ => some 4
    | .RB _ => some 5
    | .Cl => some 0
    | .Pk => some 6
    | .Sg => some 0
    | .LB _ => some 3
    | .LA _ => some 2
    | .LI _ => some 0
    | .Pd => some 6
    | .Z => some 3
    | .RZ => some 5
    | .RK => some 7
    | .CA => some 2
    | .CB => some 3
    | .CK => some 6
    | .Fl => some 1
  δ q o := match q, o with
    | .K0, some true => some (.K0, ![[], [true], [], [], [], [], [true], [], []])
    | .K0, some false => some (.H, ![[], [false], [], [false, false, true], [], [], [], [], []])
    | .K0, none => none
    | .H, some true => some (.IA, ![[], [true], [], [], [], [], [], [], []])
    | .H, some false => some (.Cl, ![[], [false, true, true, true, true], [], [], [], [], [], [], []])
    | .H, none => none
    | .IA, some true => some (.IA, ![[], [], [], [], [false], [], [], [], []])
    | .IA, _ => some (.RA false, ![[], [], [true], [], [], [], [], [], []])
    | .IB, some true => some (.IB, ![[], [], [], [], [], [false], [], [], []])
    | .IB, _ => some (.RB false, ![[], [], [], [true], [], [], [], [], []])
    | .RA r, some x => some (.RA r, ![[], [], [x], [], [], [], [], [], []])
    | .RA r, none => some (raT r, nil9)
    | .RB r, some x => some (.RB r, ![[], [], [], [x], [], [], [], [], []])
    | .RB r, none => some (rbT r, nil9)
    | .Cl, some true => some (.Pk, nil9)
    | .Cl, some false => some (.Pd, nil9)
    | .Cl, none => some (.CA, nil9)
    | .Pk, some x => some (.Sg, ![[], [], [], [], [], [], [], [x], []])
    | .Pk, none => none
    | .Sg, some p => some (.LB p, ![[], [!p], [], [], [], [], [], [], []])
    | .Sg, none => none
    | .LB cy, some x => some (.LA cy, ![[], [], [], [], [], [x], [], [], []])
    | .LB _, none => some (.RB true, nil9)
    | .LA cy, some x => some (.LI cy, ![[], [], [], [], [x], [], [], [], []])
    | .LA cy, none => some (.LB cy, ![[], [false], [], [], [], [], [], [], []])
    | .LI cy, some b => some (.LB (cy && b), ![[], [xor cy b], [], [], [], [], [], [], []])
    | .LI _, none => none
    | .Pd, some x => some (.Z, ![[], [false], [], [], [], [], [], [x], []])
    | .Pd, none => some (.RK, nil9)
    | .Z, some x => some (.Z, ![[], [false], [], [], [], [x], [], [], []])
    | .Z, none => some (.RZ, nil9)
    | .RZ, some x => some (.RZ, ![[], [], [], [x], [], [], [], [], []])
    | .RZ, none => some (.Pd, nil9)
    | .RK, some x => some (.RK, ![[], [], [], [], [], [], [x], [], []])
    | .RK, none => some (.Cl, nil9)
    | .CA, some _ => some (.CA, nil9)
    | .CA, none => some (.CB, nil9)
    | .CB, some _ => some (.CB, nil9)
    | .CB, none => some (.CK, nil9)
    | .CK, some _ => some (.CK, nil9)
    | .CK, none => some (.Fl, nil9)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [], [], [], [], [b]])
    | .Fl, none => none

theorem upd9 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 9) w = ![w, [], [], [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl
theorem upd9' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (8 : Fin 9) w = ![[], [], [], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-! ## Moving a scratch stack back onto its template -/

theorem ra_loop (r : Bool) (a b B TB K KS e : List Bool) : ∀ (X A : List Bool),
    Runs tspec (.run (.RA r) ![a, b, A, B, X, TB, K, KS, e])
      (.run (.RA r) ![a, b, X.reverse ++ A, B, [], TB, K, KS, e]) X.length
  | [], A => by simpa using Runs.refl tspec (.run (.RA r) ![a, b, A, B, [], TB, K, KS, e])
  | x :: X, A => by
    have h1 : Runs tspec (.run (.RA r) ![a, b, A, B, x :: X, TB, K, KS, e])
        (.run (.RA r) ![a, b, x :: A, B, X, TB, K, KS, e]) 1 := by sm_step
    have h2 := ra_loop r a b B TB K KS e X (x :: A)
    have e1 : X.reverse ++ x :: A = (x :: X).reverse ++ A := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem rb_loop (r : Bool) (a b A TA K KS e : List Bool) : ∀ (X B : List Bool),
    Runs tspec (.run (.RB r) ![a, b, A, B, TA, X, K, KS, e])
      (.run (.RB r) ![a, b, A, X.reverse ++ B, TA, [], K, KS, e]) X.length
  | [], B => by simpa using Runs.refl tspec (.run (.RB r) ![a, b, A, B, TA, [], K, KS, e])
  | x :: X, B => by
    have h1 : Runs tspec (.run (.RB r) ![a, b, A, B, TA, x :: X, K, KS, e])
        (.run (.RB r) ![a, b, A, x :: B, TA, X, K, KS, e]) 1 := by sm_step
    have h2 := rb_loop r a b A TA K KS e X (x :: B)
    have e1 : X.reverse ++ x :: B = (x :: X).reverse ++ B := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem rz_loop (a b A TA K KS e : List Bool) : ∀ (X B : List Bool),
    Runs tspec (.run .RZ ![a, b, A, B, TA, X, K, KS, e])
      (.run .RZ ![a, b, A, X.reverse ++ B, TA, [], K, KS, e]) X.length
  | [], B => by simpa using Runs.refl tspec (.run .RZ ![a, b, A, B, TA, [], K, KS, e])
  | x :: X, B => by
    have h1 : Runs tspec (.run .RZ ![a, b, A, B, TA, x :: X, K, KS, e])
        (.run .RZ ![a, b, A, x :: B, TA, X, K, KS, e]) 1 := by sm_step
    have h2 := rz_loop a b A TA K KS e X (x :: B)
    have e1 : X.reverse ++ x :: B = (x :: X).reverse ++ B := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem rk_loop (a b A B TA TB e : List Bool) : ∀ (X K : List Bool),
    Runs tspec (.run .RK ![a, b, A, B, TA, TB, K, X, e])
      (.run .RK ![a, b, A, B, TA, TB, X.reverse ++ K, [], e]) X.length
  | [], K => by simpa using Runs.refl tspec (.run .RK ![a, b, A, B, TA, TB, K, [], e])
  | x :: X, K => by
    have h1 : Runs tspec (.run .RK ![a, b, A, B, TA, TB, K, x :: X, e])
        (.run .RK ![a, b, A, B, TA, TB, x :: K, X, e]) 1 := by sm_step
    have h2 := rk_loop a b A B TA TB e X (x :: K)
    have e1 : X.reverse ++ x :: K = (x :: X).reverse ++ K := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-! ## Header: `1ᵏ0` into K, then two binary counters -/

theorem k0_loop : ∀ (j : ℕ) (rest R K : List Bool),
    Runs tspec (.run .K0 ![List.replicate j true ++ false :: rest, R, [], [], [], [], K, [], []])
      (.run .H ![rest, false :: (List.replicate j true ++ R), [], [false, false, true], [], [],
        List.replicate j true ++ K, [], []]) (j + 1)
  | 0, rest, R, K => by sm_step
  | j + 1, rest, R, K => by
    have h1 : Runs tspec (.run .K0 ![List.replicate (j + 1) true ++ false :: rest, R, [], [], [], [], K, [], []])
        (.run .K0 ![List.replicate j true ++ false :: rest, true :: R, [], [], [], [], true :: K, [], []]) 1 := by
      sm_step
    have h2 := k0_loop j rest (true :: R) (true :: K)
    have e1 : ∀ X : List Bool, List.replicate j true ++ true :: X = List.replicate (j + 1) true ++ X := by
      intro X; simp [List.replicate_succ', List.append_assoc]
    rw [e1, e1] at h2
    exact (h1.trans h2).cast (by omega)

theorem ia_pop : ∀ (j : ℕ) (a b r B t K : List Bool),
    Runs tspec (.run .IA ![a, b, List.replicate j true ++ r, B, t, [], K, [], []])
      (.run .IA ![a, b, r, B, List.replicate j false ++ t, [], K, [], []]) j
  | 0, a, b, r, B, t, K => by simpa using Runs.refl tspec _
  | j + 1, a, b, r, B, t, K => by
    have h1 : Runs tspec (.run .IA ![a, b, List.replicate (j + 1) true ++ r, B, t, [], K, [], []])
        (.run .IA ![a, b, List.replicate j true ++ r, B, false :: t, [], K, [], []]) 1 := by
      sm_step
    have := h1.trans (ia_pop j a b r B (false :: t) K)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem ib_pop : ∀ (j : ℕ) (a b A r t K : List Bool),
    Runs tspec (.run .IB ![a, b, A, List.replicate j true ++ r, [], t, K, [], []])
      (.run .IB ![a, b, A, r, [], List.replicate j false ++ t, K, [], []]) j
  | 0, a, b, A, r, t, K => by simpa using Runs.refl tspec _
  | j + 1, a, b, A, r, t, K => by
    have h1 : Runs tspec (.run .IB ![a, b, A, List.replicate (j + 1) true ++ r, [], t, K, [], []])
        (.run .IB ![a, b, A, List.replicate j true ++ r, [], false :: t, K, [], []]) 1 := by
      sm_step
    have := h1.trans (ib_pop j a b A r (false :: t) K)
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_A (a b B K : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs tspec (.run .IA ![a, b, Nat.bits m, B, [], [], K, [], []])
      (.run .IB ![a, b, Nat.bits (m + 1), B, [], [], K, [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := ia_pop j a b r B [] K
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · simp only [incL]
    have h2 : Runs tspec (.run .IA ![a, b, [], B, List.replicate j false, [], K, [], []])
        (.run (.RA false) ![a, b, [true], B, List.replicate j false, [], K, [], []]) 1 := by
      sm_step
    have h3 := ra_loop false a b B [] K [] [] (List.replicate j false) [true]
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs tspec (.run (.RA false) ![a, b, List.replicate j false ++ [true], B, [], [], K, [], []])
        (.run .IB ![a, b, List.replicate j false ++ [true], B, [], [], K, [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩
  · simp only [incL]
    have h2 : Runs tspec (.run .IA ![a, b, false :: r', B, List.replicate j false, [], K, [], []])
        (.run (.RA false) ![a, b, true :: r', B, List.replicate j false, [], K, [], []]) 1 := by
      sm_step
    have h3 := ra_loop false a b B [] K [] [] (List.replicate j false) (true :: r')
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs tspec (.run (.RA false) ![a, b, List.replicate j false ++ true :: r', B, [], [], K, [], []])
        (.run .IB ![a, b, List.replicate j false ++ true :: r', B, [], [], K, [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩

theorem inc_B (a b A K : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs tspec (.run .IB ![a, b, A, Nat.bits m, [], [], K, [], []])
      (.run .H ![a, b, A, Nat.bits (m + 1), [], [], K, [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := ib_pop j a b A r [] K
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · simp only [incL]
    have h2 : Runs tspec (.run .IB ![a, b, A, [], [], List.replicate j false, K, [], []])
        (.run (.RB false) ![a, b, A, [true], [], List.replicate j false, K, [], []]) 1 := by
      sm_step
    have h3 := rb_loop false a b A [] K [] [] (List.replicate j false) [true]
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs tspec (.run (.RB false) ![a, b, A, List.replicate j false ++ [true], [], [], K, [], []])
        (.run .H ![a, b, A, List.replicate j false ++ [true], [], [], K, [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩
  · simp only [incL]
    have h2 : Runs tspec (.run .IB ![a, b, A, false :: r', [], List.replicate j false, K, [], []])
        (.run (.RB false) ![a, b, A, true :: r', [], List.replicate j false, K, [], []]) 1 := by
      sm_step
    have h3 := rb_loop false a b A [] K [] [] (List.replicate j false) (true :: r')
    simp only [List.reverse_replicate, List.length_replicate] at h3
    have h4 : Runs tspec (.run (.RB false) ![a, b, A, List.replicate j false ++ true :: r', [], [], K, [], []])
        (.run .H ![a, b, A, List.replicate j false ++ true :: r', [], [], K, [], []]) 1 := by
      sm_step
    exact ⟨j + 1 + j + 1, by omega, ((h1.trans h2).trans h3).trans h4⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc K : List Bool), ∃ t ≤ j * (4 * (m + j) + 24) + 1,
    Runs tspec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, Nat.bits (m + 4),
        [], [], K, [], []])
      (.run .Cl ![rest, false :: true :: true :: true :: true :: (List.replicate j true ++ acc),
        Nat.bits (m + j), Nat.bits (m + 4 + j), [], [], K, [], []]) t
  | 0, m, rest, acc, K => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc, K => by
    have h1 : Runs tspec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m,
          Nat.bits (m + 4), [], [], K, [], []])
        (.run .IA ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m,
          Nat.bits (m + 4), [], [], K, [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_A (List.replicate j true ++ false :: rest) (true :: acc)
      (Nat.bits (m + 4)) K m
    obtain ⟨t₃, ht₃, h3⟩ := inc_B (List.replicate j true ++ false :: rest) (true :: acc)
      (Nat.bits (m + 1)) K (m + 4)
    obtain ⟨t₄, ht₄, h4⟩ := hdr_loop j (m + 1) rest (true :: acc) K
    have e1 : List.replicate j true ++ true :: acc = List.replicate (j + 1) true ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    rw [show m + 1 + 4 = m + 4 + 1 by omega] at h4
    rw [show m + 4 + 1 + j = m + 4 + (j + 1) by omega, show m + 1 + j = m + (j + 1) by omega,
      e1] at h4
    refine ⟨1 + t₂ + t₃ + t₄, ?_, ((h1.trans h2).trans h3).trans h4⟩
    nlinarith

/-! ## A literal: one position of K, the slot at the width of B -/

theorem lb_loop1 (K KS : List Bool) : ∀ (A Bits B : List Bool) (cy : Bool)
    (rest acc TA TB : List Bool), Bits.length = A.length → A.length ≤ B.length →
    ∃ cy', Runs tspec (.run (.LB cy) ![Bits ++ rest, acc, A, B, TA, TB, K, KS, []])
      (.run (.LB cy') ![rest, (ETHCMachine.incStream cy Bits).reverse ++ acc, [], B.drop A.length,
        A.reverse ++ TA, (B.take A.length).reverse ++ TB, K, KS, []]) (3 * A.length)
  | [], Bits, B, cy, rest, acc, TA, TB, hb, _ => by
    have : Bits = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    subst this
    exact ⟨cy, by simpa [ETHCMachine.incStream] using Runs.refl tspec _⟩
  | a :: A, Bits, B, cy, rest, acc, TA, TB, hb, hAB => by
    obtain ⟨b, Bits', rfl⟩ : ∃ b Bits', Bits = b :: Bits' := by
      cases Bits with
      | nil => simp at hb
      | cons b Bits' => exact ⟨b, Bits', rfl⟩
    obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
      cases B with
      | nil => simp at hAB
      | cons x B' => exact ⟨x, B', rfl⟩
    have h1 : Runs tspec (.run (.LB cy) ![(b :: Bits') ++ rest, acc, a :: A, x :: B', TA, TB, K, KS, []])
        (.run (.LA cy) ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, K, KS, []]) 1 := by sm_step
    have h2 : Runs tspec (.run (.LA cy) ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, K, KS, []])
        (.run (.LI cy) ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, K, KS, []]) 1 := by sm_step
    have h3 : Runs tspec (.run (.LI cy) ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, K, KS, []])
        (.run (.LB (cy && b)) ![Bits' ++ rest, xor cy b :: acc, A, B', a :: TA, x :: TB, K, KS, []]) 1 := by
      sm_step
    obtain ⟨cy', h4⟩ := lb_loop1 K KS A Bits' B' (cy && b) rest (xor cy b :: acc) (a :: TA) (x :: TB)
      (by simpa using hb) (by simpa using hAB)
    have e1 : (ETHCMachine.incStream (cy && b) Bits').reverse ++ xor cy b :: acc =
        (ETHCMachine.incStream cy (b :: Bits')).reverse ++ acc := by simp [ETHCMachine.incStream]
    have e2 : A.reverse ++ a :: TA = (a :: A).reverse ++ TA := by simp
    have e3 : B'.drop A.length = (x :: B').drop (a :: A).length := by simp
    have e4 : (B'.take A.length).reverse ++ x :: TB = ((x :: B').take (a :: A).length).reverse ++ TB := by
      simp
    rw [e1, e2, e3, e4] at h4
    exact ⟨cy', (((h1.trans h2).trans h3).trans h4).cast (by simp only [List.length_cons]; omega)⟩

theorem lb_loop2 (rest K KS : List Bool) : ∀ (B : List Bool) (cy : Bool) (acc TA TB : List Bool),
    Runs tspec (.run (.LB cy) ![rest, acc, [], B, TA, TB, K, KS, []])
      (.run (.RB true) ![rest, List.replicate B.length false ++ acc, [], [], TA, B.reverse ++ TB, K, KS, []])
      (2 * B.length + 1)
  | [], cy, acc, TA, TB => by sm_step
  | x :: B, cy, acc, TA, TB => by
    have h1 : Runs tspec (.run (.LB cy) ![rest, acc, [], x :: B, TA, TB, K, KS, []])
        (.run (.LA cy) ![rest, acc, [], B, TA, x :: TB, K, KS, []]) 1 := by sm_step
    have h2 : Runs tspec (.run (.LA cy) ![rest, acc, [], B, TA, x :: TB, K, KS, []])
        (.run (.LB cy) ![rest, false :: acc, [], B, TA, x :: TB, K, KS, []]) 1 := by sm_step
    have h3 := lb_loop2 rest K KS B cy (false :: acc) TA (x :: TB)
    have e1 : List.replicate B.length false ++ false :: acc =
        List.replicate (x :: B).length false ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : B.reverse ++ x :: TB = (x :: B).reverse ++ TB := by simp
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem lit_run (p : Bool) (Bits A B rest acc K KS : List Bool) (x : Bool)
    (hA : Bits.length = A.length) (hAB : A.length ≤ B.length) : ∃ t ≤ 2 * A.length + 3 * B.length + 6,
    Runs tspec (.run .Cl ![true :: p :: (Bits ++ rest), acc, A, B, [], [], x :: K, KS, []])
      (.run .Cl ![rest,
        ((!p) :: (ETHCMachine.incStream p Bits ++ List.replicate (B.length - A.length) false)).reverse ++ acc,
        A, B, [], [], K, x :: KS, []]) t := by
  have h1 : Runs tspec (.run .Cl ![true :: p :: (Bits ++ rest), acc, A, B, [], [], x :: K, KS, []])
      (.run .Pk ![p :: (Bits ++ rest), acc, A, B, [], [], x :: K, KS, []]) 1 := by sm_step
  have h1b : Runs tspec (.run .Pk ![p :: (Bits ++ rest), acc, A, B, [], [], x :: K, KS, []])
      (.run .Sg ![p :: (Bits ++ rest), acc, A, B, [], [], K, x :: KS, []]) 1 := by sm_step
  have h2 : Runs tspec (.run .Sg ![p :: (Bits ++ rest), acc, A, B, [], [], K, x :: KS, []])
      (.run (.LB p) ![Bits ++ rest, (!p) :: acc, A, B, [], [], K, x :: KS, []]) 1 := by sm_step
  obtain ⟨cy', h3⟩ := lb_loop1 K (x :: KS) A Bits B p rest ((!p) :: acc) [] [] hA hAB
  simp only [List.append_nil] at h3
  have h4 := lb_loop2 rest K (x :: KS) (B.drop A.length) cy'
    ((ETHCMachine.incStream p Bits).reverse ++ (!p) :: acc) A.reverse (B.take A.length).reverse
  have eR : List.replicate (B.drop A.length).length false ++
      ((ETHCMachine.incStream p Bits).reverse ++ (!p) :: acc) =
      ((!p) :: (ETHCMachine.incStream p Bits ++ List.replicate (B.length - A.length) false)).reverse ++ acc := by
    simp [List.reverse_replicate]
  have eB : (B.drop A.length).reverse ++ (B.take A.length).reverse = B.reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  rw [eR, eB] at h4
  have hd : (B.drop A.length).length = B.length - A.length := List.length_drop
  rw [hd] at h4
  generalize ((!p) :: (ETHCMachine.incStream p Bits ++
    List.replicate (B.length - A.length) false)).reverse ++ acc = R' at h4 ⊢
  have h5 := rb_loop true rest R' [] A.reverse K (x :: KS) [] B.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h5
  have h6 : Runs tspec (.run (.RB true) ![rest, R', [], B, A.reverse, [], K, x :: KS, []])
      (.run (.RA true) ![rest, R', [], B, A.reverse, [], K, x :: KS, []]) 1 := by sm_step
  have h7 := ra_loop true rest R' B [] K (x :: KS) [] A.reverse []
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at h7
  have h8 : Runs tspec (.run (.RA true) ![rest, R', A, B, [], [], K, x :: KS, []])
      (.run .Cl ![rest, R', A, B, [], [], K, x :: KS, []]) 1 := by sm_step
  refine ⟨_, ?_, (((((((h1.trans h1b).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8⟩
  omega

/-! ## Padding: every remaining position of K is `|B| + 1` zeros -/

theorem z_loop (In A K KS : List Bool) : ∀ (B R TB : List Bool),
    Runs tspec (.run .Z ![In, R, A, B, [], TB, K, KS, []])
      (.run .RZ ![In, List.replicate B.length false ++ R, A, [], [], B.reverse ++ TB, K, KS, []])
      (B.length + 1)
  | [], R, TB => by sm_step
  | x :: B, R, TB => by
    have h1 : Runs tspec (.run .Z ![In, R, A, x :: B, [], TB, K, KS, []])
        (.run .Z ![In, false :: R, A, B, [], x :: TB, K, KS, []]) 1 := by sm_step
    have h2 := z_loop In A K KS B (false :: R) (x :: TB)
    have e1 : List.replicate B.length false ++ false :: R =
        List.replicate (x :: B).length false ++ R := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : B.reverse ++ x :: TB = (x :: B).reverse ++ TB := by simp
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem pad1 (In R A B K KS : List Bool) (x : Bool) :
    Runs tspec (.run .Pd ![In, R, A, B, [], [], x :: K, KS, []])
      (.run .Pd ![In, List.replicate (B.length + 1) false ++ R, A, B, [], [], K, x :: KS, []])
      (2 * B.length + 3) := by
  have h1 : Runs tspec (.run .Pd ![In, R, A, B, [], [], x :: K, KS, []])
      (.run .Z ![In, false :: R, A, B, [], [], K, x :: KS, []]) 1 := by sm_step
  have h2 := z_loop In A K (x :: KS) B (false :: R) []
  have h3 := rz_loop In (List.replicate B.length false ++ false :: R) A [] K (x :: KS) [] (B.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h2 h3
  have h4 : Runs tspec (.run .RZ ![In, List.replicate B.length false ++ false :: R, A, B, [], [], K, x :: KS, []])
      (.run .Pd ![In, List.replicate B.length false ++ false :: R, A, B, [], [], K, x :: KS, []]) 1 := by
    sm_step
  have e1 : List.replicate B.length false ++ false :: R = List.replicate (B.length + 1) false ++ R := by
    simp [List.replicate_succ', List.append_assoc]
  rw [e1] at h2 h3 h4
  exact (((h1.trans h2).trans h3).trans h4).cast (by omega)

theorem pads_run (In A B : List Bool) : ∀ (a b : ℕ) (R : List Bool),
    Runs tspec (.run .Pd ![In, R, A, B, [], [], List.replicate a true, List.replicate b true, []])
      (.run .Cl ![In, List.replicate (a * (B.length + 1)) false ++ R, A, B, [], [],
        List.replicate (a + b) true, [], []]) (a * (2 * B.length + 4) + b + 2)
  | 0, b, R => by
    have h1 : Runs tspec (.run .Pd ![In, R, A, B, [], [], [], List.replicate b true, []])
        (.run .RK ![In, R, A, B, [], [], [], List.replicate b true, []]) 1 := by sm_step
    have h2 := rk_loop In R A B [] [] [] (List.replicate b true) []
    simp only [List.reverse_replicate, List.append_nil, List.length_replicate] at h2
    have h3 : Runs tspec (.run .RK ![In, R, A, B, [], [], List.replicate b true, [], []])
        (.run .Cl ![In, R, A, B, [], [], List.replicate b true, [], []]) 1 := by sm_step
    simp only [Nat.zero_mul, List.replicate_zero, List.nil_append, Nat.zero_add]
    exact ((h1.trans h2).trans h3).cast (by omega)
  | a + 1, b, R => by
    have h1 := pad1 In R A B (List.replicate a true) (List.replicate b true) true
    rw [← List.replicate_succ] at h1
    have h2 := pads_run In A B a (b + 1) (List.replicate (B.length + 1) false ++ R)
    rw [← List.append_assoc, ← List.replicate_add, show a * (B.length + 1) + (B.length + 1) =
      (a + 1) * (B.length + 1) by ring, show a + (b + 1) = a + 1 + b by omega] at h2
    rw [List.replicate_succ]
    exact (h1.trans h2).cast (by ring)

theorem cl_false (In R A B K KS : List Bool) :
    Runs tspec (.run .Cl ![false :: In, R, A, B, [], [], K, KS, []])
      (.run .Pd ![In, R, A, B, [], [], K, KS, []]) 1 := by sm_step

/-! ## End: clear the templates, reverse the output -/

theorem end_run (R A B K : List Bool) :
    Runs tspec (.run .Cl ![[], R, A, B, [], [], K, [], []])
      (.done ![[], [], [], [], [], [], [], [], R.reverse]) (A.length + B.length + K.length + R.length + 5) := by
  have h1 : Runs tspec (.run .Cl ![[], R, A, B, [], [], K, [], []])
      (.run .CA ![[], R, A, B, [], [], K, [], []]) 1 := by sm_step
  have ca : ∀ A : List Bool, Runs tspec (.run .CA ![[], R, A, B, [], [], K, [], []])
      (.run .CB ![[], R, [], B, [], [], K, [], []]) (A.length + 1) := by
    intro A
    induction A with
    | nil => sm_step
    | cons x A ih =>
      have h : Runs tspec (.run .CA ![[], R, x :: A, B, [], [], K, [], []])
          (.run .CA ![[], R, A, B, [], [], K, [], []]) 1 := by sm_step
      exact (h.trans ih).cast (by simp only [List.length_cons]; omega)
  have cb : ∀ B : List Bool, Runs tspec (.run .CB ![[], R, [], B, [], [], K, [], []])
      (.run .CK ![[], R, [], [], [], [], K, [], []]) (B.length + 1) := by
    intro B
    induction B with
    | nil => sm_step
    | cons x B ih =>
      have h : Runs tspec (.run .CB ![[], R, [], x :: B, [], [], K, [], []])
          (.run .CB ![[], R, [], B, [], [], K, [], []]) 1 := by sm_step
      exact (h.trans ih).cast (by simp only [List.length_cons]; omega)
  have ck : ∀ K : List Bool, Runs tspec (.run .CK ![[], R, [], [], [], [], K, [], []])
      (.run .Fl ![[], R, [], [], [], [], [], [], []]) (K.length + 1) := by
    intro K
    induction K with
    | nil => sm_step
    | cons x K ih =>
      have h : Runs tspec (.run .CK ![[], R, [], [], [], [], x :: K, [], []])
          (.run .CK ![[], R, [], [], [], [], K, [], []]) 1 := by sm_step
      exact (h.trans ih).cast (by simp only [List.length_cons]; omega)
  have fl : ∀ (R O : List Bool), Runs tspec (.run .Fl ![[], R, [], [], [], [], [], [], O])
      (.done ![[], [], [], [], [], [], [], [], R.reverse ++ O]) (R.length + 1) := by
    intro R
    induction R with
    | nil =>
      intro O
      apply Runs.single
      simp [step, popS]
      try (funext k; fin_cases k <;> simp)
    | cons x R ih =>
      intro O
      have h : Runs tspec (.run .Fl ![[], x :: R, [], [], [], [], [], [], O])
          (.run .Fl ![[], R, [], [], [], [], [], [], x :: O]) 1 := by sm_step
      have h' := ih (x :: O)
      have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
      rw [e] at h'
      exact (h.trans h').cast (by simp only [List.length_cons]; omega)
  have h5 := fl R []
  rw [List.append_nil] at h5
  exact ((((h1.trans (ca A)).trans (cb B)).trans (ck K)).trans h5).cast (by omega)

/-! ## The encodings -/

section Enc

variable {n : ℕ}

/-- One frozen clause with `k` positions (the body of `encClauses k`). -/
def fzk (k n : ℕ) (C : List (MainResults.Lit n)) : List Bool :=
  (List.range k).flatMap fun j => ETHCTrans.posBits n C[j]?

theorem encInput_eq (k : ℕ) {n : ℕ} (φ : MainResults.CNF n) :
    MainResults.encInput k φ =
      List.replicate k true ++ false :: (List.replicate n true ++ false :: φ.flatMap (fzk k n)) := rfl

theorem range_flatMap_zeros (w : ℕ) : ∀ k : ℕ,
    (List.range k).flatMap (fun _ => List.replicate w false) = List.replicate (k * w) false
  | 0 => by simp
  | k + 1 => by
    rw [List.range_succ, List.flatMap_append, range_flatMap_zeros w k, Nat.succ_mul, List.replicate_add]
    simp

theorem fzk_eq : ∀ (D : List (MainResults.Lit n)) (k : ℕ), D.length ≤ k →
    fzk k n D = D.flatMap (fun l => ETHCTrans.posBits n (some l)) ++
      List.replicate ((k - D.length) * (Nat.size n + 1)) false
  | [], k, _ => by
    simp only [fzk, List.getElem?_nil, ETHCTrans.posBits_none, List.flatMap_nil, List.length_nil,
      Nat.sub_zero, List.nil_append]
    exact range_flatMap_zeros _ k
  | d :: D, 0, h => by simp at h
  | d :: D, k + 1, h => by
    have e : fzk (k + 1) n (d :: D) = ETHCTrans.posBits n (some d) ++ fzk k n D := by
      simp [fzk, List.range_succ_eq_map, List.flatMap_map]
    rw [e, fzk_eq D k (by simp at h; omega)]
    simp [List.flatMap_cons, List.append_assoc]

theorem fzk_length (k : ℕ) (D : List (MainResults.Lit n)) : (fzk k n D).length = k * (Nat.size n + 1) := by
  rw [fzk, ETHC2Assemble.flatMap_len _ _ (Nat.size n + 1) (fun j _ => ETHCTrans.posBits_length _),
    List.length_range]

/-- The frozen slot of a lifted reader literal. -/
def lb (n : ℕ) (l : ReaderETHC.Lit n) : List Bool :=
  ETHCTrans.posBits (n + 4) (some (ClosureETH.liftLit (ETHCTrans.pr l)))

theorem lb_eq (l : ReaderETHC.Lit n) :
    (!l.pos) :: (ETHCMachine.incStream l.pos (ReaderETHC.bitsFixed (Nat.size n) l.var.val) ++
      List.replicate (Nat.size (n + 4) - Nat.size n) false) = lb n l := by
  have h := ETHC2Assemble.posBits_lift (some (ETHCTrans.pr l))
  simp only [Option.map_some] at h
  rw [lb, h, ETHCTrans.pr, ETHCTrans.posBits_some, ETHCTrans.incStream_bits]
  rfl

theorem flatMap_lb (C : List (ReaderETHC.Lit n)) :
    ((C.map ETHCTrans.pr).map ClosureETH.liftLit).flatMap (fun l => ETHCTrans.posBits (n + 4) (some l)) =
      C.flatMap (lb n) := by
  induction C with
  | nil => simp
  | cons l C ih => simp only [List.map_cons, List.flatMap_cons, ih]; rfl

end Enc

/-! ## Clauses -/

section Runs

variable {n : ℕ} (A B : List Bool) (hA : A.length = Nat.size n) (hB : B.length = Nat.size (n + 4))
include hA hB

theorem lits_run : ∀ (C : List (ReaderETHC.Lit n)) (a b : ℕ) (R rest : List Bool), C.length ≤ a →
    ∃ t ≤ C.length * (5 * B.length + 6),
    Runs tspec (.run .Cl ![C.flatMap ReaderETHC.encLit ++ rest, R, A, B, [], [], List.replicate a true,
        List.replicate b true, []])
      (.run .Cl ![rest, (C.flatMap (lb n)).reverse ++ R, A, B, [], [], List.replicate (a - C.length) true,
        List.replicate (b + C.length) true, []]) t
  | [], a, b, R, rest, _ => ⟨0, by simp, by simpa using Runs.refl tspec _⟩
  | l :: C, a, b, R, rest, h => by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by simp at h; omega⟩
    have hAB : A.length ≤ B.length := by rw [hA, hB]; exact ETHC2Assemble.size_mono n
    obtain ⟨t₁, ht₁, h1⟩ := lit_run l.pos (ReaderETHC.bitsFixed (Nat.size n) l.var.val) A B
      (C.flatMap ReaderETHC.encLit ++ rest) R (List.replicate a' true) (List.replicate b true) true
      (by simp [ReaderETHC.bitsFixed, hA]) hAB
    rw [hA, hB, lb_eq] at h1
    simp only [← List.replicate_succ] at h1
    obtain ⟨t₂, ht₂, h2⟩ := lits_run C a' (b + 1) ((lb n l).reverse ++ R) rest (by simp at h; omega)
    have e1 : (l :: C).flatMap ReaderETHC.encLit ++ rest = true :: l.pos ::
        (ReaderETHC.bitsFixed (Nat.size n) l.var.val ++ (C.flatMap ReaderETHC.encLit ++ rest)) := by
      simp [ReaderETHC.encLit]
    have e2 : (C.flatMap (lb n)).reverse ++ ((lb n l).reverse ++ R) = ((l :: C).flatMap (lb n)).reverse ++ R := by
      simp
    rw [e2, show a' - C.length = a' + 1 - (l :: C).length by simp,
      show b + 1 + C.length = b + (l :: C).length by simp; omega] at h2
    rw [e1]
    refine ⟨t₁ + t₂, ?_, h1.trans h2⟩
    simp only [List.length_cons]
    nlinarith

theorem clause_run (k : ℕ) (C : List (ReaderETHC.Lit n)) (hC : C.length ≤ k) (rest R : List Bool) :
    ∃ t ≤ k * (5 * B.length + 7) + 3,
    Runs tspec (.run .Cl ![ReaderETHC.encClause C ++ rest, R, A, B, [], [], List.replicate k true, [], []])
      (.run .Cl ![rest, (fzk k (n + 4) ((C.map ETHCTrans.pr).map ClosureETH.liftLit)).reverse ++ R, A, B,
        [], [], List.replicate k true, [], []]) t := by
  obtain ⟨t₁, ht₁, h1⟩ := lits_run A B hA hB C k 0 R (false :: rest) hC
  simp only [List.replicate_zero, Nat.zero_add] at h1
  have h2 := cl_false rest ((C.flatMap (lb n)).reverse ++ R) A B (List.replicate (k - C.length) true)
    (List.replicate C.length true)
  have h3 := pads_run rest A B (k - C.length) C.length ((C.flatMap (lb n)).reverse ++ R)
  rw [show k - C.length + C.length = k by omega] at h3
  have e1 : ReaderETHC.encClause C ++ rest = C.flatMap ReaderETHC.encLit ++ false :: rest := by
    simp [ReaderETHC.encClause]
  have e2 : List.replicate ((k - C.length) * (B.length + 1)) false ++ ((C.flatMap (lb n)).reverse ++ R) =
      (fzk k (n + 4) ((C.map ETHCTrans.pr).map ClosureETH.liftLit)).reverse ++ R := by
    rw [fzk_eq _ k (by simpa using hC), flatMap_lb, hB]
    simp [List.reverse_replicate]
  rw [e2] at h3
  rw [e1]
  refine ⟨_, ?_, (h1.trans h2).trans h3⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = C.length + d := ⟨k - C.length, by omega⟩
  rw [Nat.add_sub_cancel_left]
  nlinarith

theorem clauses_run (k : ℕ) : ∀ (cls : List (List (ReaderETHC.Lit n))), (∀ C ∈ cls, C.length ≤ k) →
    ∀ (rest R : List Bool), ∃ t ≤ cls.length * (k * (5 * B.length + 7) + 3),
    Runs tspec (.run .Cl ![cls.flatMap ReaderETHC.encClause ++ rest, R, A, B, [], [], List.replicate k true,
        [], []])
      (.run .Cl ![rest, (((cls.map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
        (fzk k (n + 4))).reverse ++ R, A, B, [], [], List.replicate k true, [], []]) t
  | [], _, rest, R => ⟨0, by simp, by simpa using Runs.refl tspec _⟩
  | C :: cls, h, rest, R => by
    obtain ⟨t₁, ht₁, h1⟩ := clause_run A B hA hB k C (h C (by simp))
      (cls.flatMap ReaderETHC.encClause ++ rest) R
    obtain ⟨t₂, ht₂, h2⟩ := clauses_run k cls (fun C hC => h C (by simp [hC])) rest
      ((fzk k (n + 4) ((C.map ETHCTrans.pr).map ClosureETH.liftLit)).reverse ++ R)
    have e1 : (C :: cls).flatMap ReaderETHC.encClause ++ rest =
        ReaderETHC.encClause C ++ (cls.flatMap ReaderETHC.encClause ++ rest) := by simp
    have e2 : ((((C :: cls).map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
        (fzk k (n + 4))).reverse ++ R =
        (((cls.map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
          (fzk k (n + 4))).reverse ++
        ((fzk k (n + 4) ((C.map ETHCTrans.pr).map ClosureETH.liftLit)).reverse ++ R) := by
      simp
    rw [e1, e2]
    refine ⟨t₁ + t₂, ?_, h1.trans h2⟩
    simp only [List.length_cons]
    nlinarith

end Runs

theorem clauses_le_enc {n : ℕ} : ∀ cls : List (List (ReaderETHC.Lit n)),
    cls.length ≤ (cls.flatMap ReaderETHC.encClause).length
  | [] => by simp
  | C :: cls => by
    have := clauses_le_enc cls
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ReaderETHC.encClause,
      List.length_singleton] at this ⊢
    omega

theorem time_le (k n E m s s' t₁ t₂ : ℕ) (hmE : m ≤ E) (hs : s ≤ n) (hs' : s' ≤ n + 4)
    (ht₁ : t₁ ≤ n * (4 * (0 + n) + 24) + 1) (ht₂ : t₂ ≤ m * (k * (5 * s' + 7) + 3)) :
    k + 1 + t₁ + t₂ + (s + s' + k + (m * (k * (s' + 1)) + n + k + 6) + 5) ≤
      1000 * (k + n + E + 2 + 1) ^ 3 := by
  have hk : k ≤ k + n + E + 2 := by omega
  have hn : n ≤ k + n + E + 2 := by omega
  have hm : m ≤ k + n + E + 2 := by omega
  have hs'' : s' ≤ k + n + E + 2 + 2 := by omega
  have hs3 : s ≤ k + n + E + 2 := by omega
  generalize k + n + E + 2 = L at *
  have p1 : m * k ≤ L * L := Nat.mul_le_mul hm hk
  have p2 : m * k * s' ≤ L * L * (L + 2) := Nat.mul_le_mul p1 hs''
  have p3 : n * n ≤ L * L := Nat.mul_le_mul hn hn
  have q1 : m * (k * (5 * s' + 7) + 3) = 5 * (m * k * s') + 7 * (m * k) + 3 * m := by ring
  have q2 : m * (k * (s' + 1)) = m * k * s' + m * k := by ring
  have q3 : n * (4 * (0 + n) + 24) + 1 = 4 * (n * n) + 24 * n + 1 := by ring
  have q4 : L * L * (L + 2) = L * L * L + 2 * (L * L) := by ring
  have q5 : 1000 * (L + 1) ^ 3 = 1000 * (L * L * L) + 3000 * (L * L) + 3000 * L + 1000 := by ring
  rw [q1] at ht₂
  rw [q3] at ht₁
  rw [q2, q5]
  rw [q4] at p2
  generalize m * k * s' = P at *
  generalize m * k = P' at *
  generalize n * n = N at *
  generalize L * L * L = L3 at *
  generalize L * L = L2 at *
  omega

/-! ## The whole run -/

theorem trans1_run (I : ReaderETHC.Inst) (k : ℕ) (hI : ∀ C ∈ I.clauses, C.length ≤ k) :
    ∃ t ≤ 1000 * ((List.replicate k true ++ false :: ReaderETHC.encInst I).length + 1) ^ 3,
    Runs tspec (.run .K0 ![List.replicate k true ++ false :: ReaderETHC.encInst I, [], [], [], [], [], [], [],
        []])
      (.done ![[], [], [], [], [], [], [], [],
        MainResults.encInput k ((ETHCTrans.toFrozen I).map (List.map ClosureETH.liftLit))]) t := by
  have e : ReaderETHC.encInst I =
      List.replicate I.n true ++ false :: I.clauses.flatMap ReaderETHC.encClause := by
    simp [ReaderETHC.encInst, ReaderETHC.unary]
  rw [e]
  have h0 := k0_loop k (List.replicate I.n true ++ false :: I.clauses.flatMap ReaderETHC.encClause) [] []
  simp only [List.append_nil] at h0
  obtain ⟨t₁, ht₁, h1⟩ := hdr_loop I.n 0 (I.clauses.flatMap ReaderETHC.encClause)
    (false :: List.replicate k true) (List.replicate k true)
  rw [ETHC2Widen.bits4, Nat.zero_bits, show 0 + 4 + I.n = I.n + 4 by omega,
    show 0 + I.n = I.n by omega] at h1
  have hA : (Nat.bits I.n).length = Nat.size I.n := Nat.size_eq_bits_len I.n
  have hB : (Nat.bits (I.n + 4)).length = Nat.size (I.n + 4) := Nat.size_eq_bits_len _
  obtain ⟨t₂, ht₂, h2⟩ := clauses_run (Nat.bits I.n) (Nat.bits (I.n + 4)) hA hB k I.clauses hI []
    (false :: true :: true :: true :: true :: (List.replicate I.n true ++ false :: List.replicate k true))
  rw [List.append_nil] at h2
  have h3 := end_run ((((I.clauses.map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
      (fzk k (I.n + 4))).reverse ++
      false :: true :: true :: true :: true :: (List.replicate I.n true ++ false :: List.replicate k true))
    (Nat.bits I.n) (Nat.bits (I.n + 4)) (List.replicate k true)
  have ef : ((((I.clauses.map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
      (fzk k (I.n + 4))).reverse ++
      false :: true :: true :: true :: true :: (List.replicate I.n true ++ false :: List.replicate k true)).reverse =
      MainResults.encInput k ((ETHCTrans.toFrozen I).map (List.map ClosureETH.liftLit)) := by
    rw [encInput_eq, ETHCTrans.toFrozen, List.replicate_add,
      show List.replicate 4 true = [true, true, true, true] from rfl]
    simp [List.reverse_replicate]
  have hR : ((((I.clauses.map (List.map ETHCTrans.pr)).map (List.map ClosureETH.liftLit)).flatMap
      (fzk k (I.n + 4))).reverse ++
      false :: true :: true :: true :: true :: (List.replicate I.n true ++ false :: List.replicate k true)).length =
      I.clauses.length * (k * (Nat.size (I.n + 4) + 1)) + I.n + k + 6 := by
    rw [List.length_append, List.length_reverse,
      ETHC2Assemble.flatMap_len _ _ _ (fun b _ => fzk_length k b)]
    simp only [List.length_map, List.length_cons, List.length_append, List.length_replicate]
    omega
  rw [ef, hR, hA, hB, List.length_replicate] at h3
  refine ⟨_, ?_, ((h0.trans h1).trans h2).trans h3⟩
  rw [hB] at ht₂
  have hL : (List.replicate k true ++ false :: (List.replicate I.n true ++ false ::
      I.clauses.flatMap ReaderETHC.encClause)).length =
      k + I.n + (I.clauses.flatMap ReaderETHC.encClause).length + 2 := by
    simp only [List.length_append, List.length_cons, List.length_replicate]
    omega
  rw [hL]
  have hmE := clauses_le_enc I.clauses
  have hs : Nat.size I.n ≤ I.n := Nat.size_le.2 Nat.lt_two_pow_self
  have hs' : Nat.size (I.n + 4) ≤ I.n + 4 := Nat.size_le.2 Nat.lt_two_pow_self
  have key := time_le k I.n _ _ _ _ t₁ t₂ hmE hs hs' ht₁ ht₂
  omega

/-! ## The machine -/

noncomputable abbrev trans1TM : Turing.FinTM2 := StackMachine.tm tspec .K0 0 8

/-- **Reader C's word, prefixed by `1ᵏ0`, to the frozen word of the lifted formula with `k` positions per clause.** -/
theorem trans1_outputs (I : ReaderETHC.Inst) (k : ℕ) (hk : 1 ≤ k) (hI : ∀ C ∈ I.clauses, C.length ≤ k) :
    ∃ t ≤ 1000 * ((List.replicate k true ++ false :: ReaderETHC.encInst I).length + 1) ^ 3,
      Nonempty (Turing.TM2OutputsInTime trans1TM (List.replicate k true ++ false :: ReaderETHC.encInst I)
        (some (MainResults.encInput k ((ETHCTrans.toFrozen I).map (List.map ClosureETH.liftLit)))) t) := by
  obtain ⟨t, ht, h⟩ := trans1_run I k hI
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList trans1TM
    (MainResults.encInput k ((ETHCTrans.toFrozen I).map (List.map ClosureETH.liftLit))))
  rw [init_eq, halt_eq, upd9, upd9']
  exact (tm2_iter tspec _ _).trans (congrArg (Option.map emb) h)

end ETHC1Trans

#print axioms ETHC1Trans.trans1_outputs
