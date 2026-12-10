import Closure.ETHCTrans

/-!
# OPEN (partial): translator for reader C's Theorem 2 — literal block at the wider width

Partial work, not a reported module. Only the literal phase of the Theorem 2 translator:
stacks 0 In, 1 R (reversed output), 2 A (template `bits n`, width `size n`), 3 B (template
`bits (n+4)`, width `size (n+4)`), 4 TA, 5 TB (scratch), 6 Out, 7 U (unary n, unused here).
A literal `1, p, bits_S(i)` is written as `!p, incStream p (bits_S i) ++ zeros (S' − S)`.
Missing: header (two counters + unary copy), padding, clause end, generated unit/taut
clauses, final reversal, encoding-level correctness, the `Translator` instance.
-/

open StackMachine StackMachines ETHCMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC2Machine

inductive Q2
  | Cl (c : Fin 4) | Sg (c : Fin 4) | LB (c : Fin 4) (cy : Bool) | LA (c : Fin 4) (cy : Bool)
  | LI (c : Fin 4) (cy : Bool) | RsB (c : Fin 4) | RsA (c : Fin 4)
  deriving DecidableEq, Fintype

@[simp] def nil8 : Fin 8 → List Bool := ![[], [], [], [], [], [], [], []]

@[simp] def spec2 : Spec (Fin 8) Q2 where
  rd q := match q with
    | .Cl _ => some 0
    | .Sg _ => some 0
    | .LB _ _ => some 3
    | .LA _ _ => some 2
    | .LI _ _ => some 0
    | .RsB _ => some 5
    | .RsA _ => some 4
  δ q o := match q, o with
    | .Cl c, some true => some (.Sg c, nil8)
    | .Cl c, _ => some (.Cl c, nil8)
    | .Sg c, some p => some (.LB c p, ![[], [!p], [], [], [], [], [], []])
    | .Sg c, none => some (.Sg c, nil8)
    | .LB c cy, some x => some (.LA c cy, ![[], [], [], [], [], [x], [], []])
    | .LB c _, none => some (.RsB c, nil8)
    | .LA c cy, some x => some (.LI c cy, ![[], [], [], [], [x], [], [], []])
    | .LA c cy, none => some (.LB c cy, ![[], [false], [], [], [], [], [], []])
    | .LI c cy, some b => some (.LB c (cy && b), ![[], [xor cy b], [], [], [], [], [], []])
    | .LI c cy, none => some (.LB c cy, nil8)
    | .RsB c, some x => some (.RsB c, ![[], [], [], [x], [], [], [], []])
    | .RsB c, none => some (.RsA c, nil8)
    | .RsA c, some x => some (.RsA c, ![[], [], [x], [], [], [], [], []])
    | .RsA c, none => some (.Cl (c + 1), nil8)

macro "sm8" : tactic => `(tactic| (
  apply Runs.single
  simp [step, popS]
  try (funext k; fin_cases k <;> simp)))

theorem lb_loop2 (c : Fin 4) (rest U : List Bool) : ∀ (B : List Bool) (cy : Bool) (acc TA TB : List Bool),
    Runs spec2 (.run (.LB c cy) ![rest, acc, [], B, TA, TB, [], U])
      (.run (.RsB c) ![rest, List.replicate B.length false ++ acc, [], [], TA, B.reverse ++ TB, [], U])
      (2 * B.length + 1)
  | [], cy, acc, TA, TB => by sm8
  | x :: B, cy, acc, TA, TB => by
    have h1 : Runs spec2 (.run (.LB c cy) ![rest, acc, [], x :: B, TA, TB, [], U])
        (.run (.LA c cy) ![rest, acc, [], B, TA, x :: TB, [], U]) 1 := by sm8
    have h2 : Runs spec2 (.run (.LA c cy) ![rest, acc, [], B, TA, x :: TB, [], U])
        (.run (.LB c cy) ![rest, false :: acc, [], B, TA, x :: TB, [], U]) 1 := by sm8
    have h3 := lb_loop2 c rest U B cy (false :: acc) TA (x :: TB)
    have e1 : List.replicate B.length false ++ false :: acc =
        List.replicate (x :: B).length false ++ acc := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : B.reverse ++ x :: TB = (x :: B).reverse ++ TB := by simp
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem lb_loop1 (c : Fin 4) (U : List Bool) : ∀ (A Bits B : List Bool) (cy : Bool)
    (rest acc TA TB : List Bool), Bits.length = A.length → A.length ≤ B.length →
    ∃ cy', Runs spec2 (.run (.LB c cy) ![Bits ++ rest, acc, A, B, TA, TB, [], U])
      (.run (.LB c cy') ![rest, (incStream cy Bits).reverse ++ acc, [], B.drop A.length,
        A.reverse ++ TA, (B.take A.length).reverse ++ TB, [], U]) (3 * A.length)
  | [], Bits, B, cy, rest, acc, TA, TB, hb, _ => by
    have : Bits = [] := List.eq_nil_of_length_eq_zero (by simpa using hb)
    subst this
    exact ⟨cy, by simpa [incStream] using Runs.refl spec2 _⟩
  | a :: A, Bits, B, cy, rest, acc, TA, TB, hb, hAB => by
    obtain ⟨b, Bits', rfl⟩ : ∃ b Bits', Bits = b :: Bits' := by
      cases Bits with
      | nil => simp at hb
      | cons b Bits' => exact ⟨b, Bits', rfl⟩
    obtain ⟨x, B', rfl⟩ : ∃ x B', B = x :: B' := by
      cases B with
      | nil => simp at hAB
      | cons x B' => exact ⟨x, B', rfl⟩
    have h1 : Runs spec2 (.run (.LB c cy) ![(b :: Bits') ++ rest, acc, a :: A, x :: B', TA, TB, [], U])
        (.run (.LA c cy) ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, [], U]) 1 := by sm8
    have h2 : Runs spec2 (.run (.LA c cy) ![b :: (Bits' ++ rest), acc, a :: A, B', TA, x :: TB, [], U])
        (.run (.LI c cy) ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, [], U]) 1 := by sm8
    have h3 : Runs spec2 (.run (.LI c cy) ![b :: (Bits' ++ rest), acc, A, B', a :: TA, x :: TB, [], U])
        (.run (.LB c (cy && b)) ![Bits' ++ rest, xor cy b :: acc, A, B', a :: TA, x :: TB, [], U]) 1 := by
      sm8
    obtain ⟨cy', h4⟩ := lb_loop1 c U A Bits' B' (cy && b) rest (xor cy b :: acc) (a :: TA) (x :: TB)
      (by simpa using hb) (by simpa using hAB)
    have e1 : (incStream (cy && b) Bits').reverse ++ xor cy b :: acc =
        (incStream cy (b :: Bits')).reverse ++ acc := by simp [incStream]
    have e2 : A.reverse ++ a :: TA = (a :: A).reverse ++ TA := by simp
    have e3 : B'.drop A.length = (x :: B').drop (a :: A).length := by simp
    have e4 : (B'.take A.length).reverse ++ x :: TB = ((x :: B').take (a :: A).length).reverse ++ TB := by
      simp
    rw [e1, e2, e3, e4] at h4
    exact ⟨cy', (((h1.trans h2).trans h3).trans h4).cast (by simp only [List.length_cons]; omega)⟩

theorem rsB_loop (c : Fin 4) (a b A TA e U : List Bool) : ∀ (X B : List Bool),
    Runs spec2 (.run (.RsB c) ![a, b, A, B, TA, X, e, U])
      (.run (.RsA c) ![a, b, A, X.reverse ++ B, TA, [], e, U]) (X.length + 1)
  | [], B => by sm8
  | x :: X, B => by
    have h1 : Runs spec2 (.run (.RsB c) ![a, b, A, B, TA, x :: X, e, U])
        (.run (.RsB c) ![a, b, A, x :: B, TA, X, e, U]) 1 := by sm8
    have h2 := rsB_loop c a b A TA e U X (x :: B)
    have e1 : X.reverse ++ x :: B = (x :: X).reverse ++ B := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem rsA_loop (c : Fin 4) (a b B e U : List Bool) : ∀ (X A : List Bool),
    Runs spec2 (.run (.RsA c) ![a, b, A, B, X, [], e, U])
      (.run (.Cl (c + 1)) ![a, b, X.reverse ++ A, B, [], [], e, U]) (X.length + 1)
  | [], A => by sm8
  | x :: X, A => by
    have h1 : Runs spec2 (.run (.RsA c) ![a, b, A, B, x :: X, [], e, U])
        (.run (.RsA c) ![a, b, x :: A, B, X, [], e, U]) 1 := by sm8
    have h2 := rsA_loop c a b B e U X (x :: A)
    have e1 : X.reverse ++ x :: A = (x :: X).reverse ++ A := by simp
    rw [e1] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-- **One literal at the wider width.** -/
theorem lit2_run (c : Fin 4) (p : Bool) (Bits A B rest acc U : List Bool)
    (hA : Bits.length = A.length) (hAB : A.length ≤ B.length) : ∃ t,
    Runs spec2 (.run (.Cl c) ![true :: p :: (Bits ++ rest), acc, A, B, [], [], [], U])
      (.run (.Cl (c + 1)) ![rest,
        ((!p) :: (incStream p Bits ++ List.replicate (B.length - A.length) false)).reverse ++ acc,
        A, B, [], [], [], U]) t := by
  have h1 : Runs spec2 (.run (.Cl c) ![true :: p :: (Bits ++ rest), acc, A, B, [], [], [], U])
      (.run (.Sg c) ![p :: (Bits ++ rest), acc, A, B, [], [], [], U]) 1 := by sm8
  have h2 : Runs spec2 (.run (.Sg c) ![p :: (Bits ++ rest), acc, A, B, [], [], [], U])
      (.run (.LB c p) ![Bits ++ rest, (!p) :: acc, A, B, [], [], [], U]) 1 := by sm8
  obtain ⟨cy', h3⟩ := lb_loop1 c U A Bits B p rest ((!p) :: acc) [] [] hA hAB
  have h4 := lb_loop2 c rest U (B.drop A.length) cy' ((incStream p Bits).reverse ++ (!p) :: acc)
    (A.reverse ++ []) ((B.take A.length).reverse ++ [])
  have h5 := rsB_loop c rest
    (List.replicate (B.drop A.length).length false ++ ((incStream p Bits).reverse ++ (!p) :: acc))
    [] (A.reverse ++ []) [] U ((B.drop A.length).reverse ++ ((B.take A.length).reverse ++ [])) []
  have h6 := rsA_loop c rest
    (List.replicate (B.drop A.length).length false ++ ((incStream p Bits).reverse ++ (!p) :: acc))
    (((B.drop A.length).reverse ++ ((B.take A.length).reverse ++ [])).reverse ++ []) [] U
    (A.reverse ++ []) []
  have eB : ((B.drop A.length).reverse ++ ((B.take A.length).reverse ++ [])).reverse ++ [] = B := by
    simp
  have eA : (A.reverse ++ []).reverse ++ [] = A := by simp
  have eR : List.replicate (B.drop A.length).length false ++ ((incStream p Bits).reverse ++ (!p) :: acc) =
      ((!p) :: (incStream p Bits ++ List.replicate (B.length - A.length) false)).reverse ++ acc := by
    simp [List.reverse_replicate]
  rw [eB] at h6
  rw [eA, eR] at h6
  rw [eR, eB] at h5
  rw [eR] at h4
  exact ⟨_, ((((h1.trans h2).trans h3).trans h4).trans h5).trans h6⟩

/-! ## The wide literal is the frozen slot at width `size (n+4)` -/

theorem bitsFixed_wide (S k v : ℕ) (hv : v < 2 ^ S) :
    ReaderETHC.bitsFixed (S + k) v = ReaderETHC.bitsFixed S v ++ List.replicate k false := by
  simp only [ReaderETHC.bitsFixed, List.range_add, List.map_append, List.map_map]
  congr 1
  rw [show List.replicate k false = (List.range k).map (fun _ => false) by simp]
  apply List.map_congr_left
  intro j _
  exact Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by norm_num) (by simp only [Function.comp]; omega)))

theorem wide_lit (S S' i : ℕ) (p : Bool) (hS : S ≤ S') (hi : i + p.toNat < 2 ^ S) :
    incStream p (ReaderETHC.bitsFixed S i) ++ List.replicate (S' - S) false =
      ReaderETHC.bitsFixed S' (i + p.toNat) := by
  rw [ETHCTrans.incStream_bits, show S' = S + (S' - S) by omega, bitsFixed_wide _ _ _ hi]
  congr 2
  omega

end ETHC2Machine
