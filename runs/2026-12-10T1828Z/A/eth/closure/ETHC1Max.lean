import Closure.StackMachines
import Readings.ETHC

/-!
# Prefix reader C's word with the longest clause length (run 2026-12-10T1828Z)

`maxTM` maps `encInst I` to `1^(kmax I) 0 encInst I` within `1000 (|encInst I| + 1)²` steps, where
`kmax I = max 1 (longest clause length)`.

Stacks (`Fin 7`): 0 In, 1 R (the input read so far, reversed), 2 B (binary counter `Nat.bits n`, built
while reading the header; then the template of `Nat.size n` index bits), 3 Cur (unary length of the
current clause), 4 Mx (unary maximum so far, starts at 1), 5 W (scratch), 6 Out.

At a clause end Cur and Mx are popped in lockstep onto W; whichever is longer, the remaining part is
also moved to W (Cur) or left on Mx, and W is pushed back onto Mx: Mx becomes `max`. The cost is linear
in the clause length only.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC1Max

open ReaderETHC

/-- The longest clause, at least 1. -/
def kmax (I : ReaderETHC.Inst) : ℕ := max 1 ((I.clauses.map List.length).foldr max 0)

/-! ## The machine -/

inductive MQ
  | St | H | Inc | RsH | L | Sg | Ix | Ix2 | RsL | Cmp | Cmp2 | Mv | Bk | ClB | Fl | Pm
  deriving DecidableEq

instance : Fintype MQ :=
  ⟨{.St, .H, .Inc, .RsH, .L, .Sg, .Ix, .Ix2, .RsL, .Cmp, .Cmp2, .Mv, .Bk, .ClB, .Fl, .Pm},
    fun x => by cases x <;> simp⟩

@[simp] def z7 : Fin 7 → List Bool := ![[], [], [], [], [], [], []]

@[simp] def mspec : Spec (Fin 7) MQ where
  rd q := match q with
    | .St => none
    | .H => some 0
    | .Inc => some 2
    | .RsH => some 5
    | .L => some 0
    | .Sg => some 0
    | .Ix => some 2
    | .Ix2 => some 0
    | .RsL => some 5
    | .Cmp => some 3
    | .Cmp2 => some 4
    | .Mv => some 3
    | .Bk => some 5
    | .ClB => some 2
    | .Fl => some 1
    | .Pm => some 4
  δ q o := match q, o with
    | .St, _ => some (.H, ![[], [], [], [], [true], [], []])
    | .H, some true => some (.Inc, ![[], [true], [], [], [], [], []])
    | .H, _ => some (.L, ![[], [false], [], [], [], [], []])
    | .Inc, some true => some (.Inc, ![[], [], [], [], [], [false], []])
    | .Inc, _ => some (.RsH, ![[], [], [true], [], [], [], []])
    | .RsH, some b => some (.RsH, ![[], [], [b], [], [], [], []])
    | .RsH, none => some (.H, z7)
    | .L, some true => some (.Sg, ![[], [true], [], [true], [], [], []])
    | .L, some false => some (.Cmp, ![[], [false], [], [], [], [], []])
    | .L, none => some (.ClB, z7)
    | .Sg, some b => some (.Ix, ![[], [b], [], [], [], [], []])
    | .Sg, none => none
    | .Ix, some t => some (.Ix2, ![[], [], [], [], [], [t], []])
    | .Ix, none => some (.RsL, z7)
    | .Ix2, some b => some (.Ix, ![[], [b], [], [], [], [], []])
    | .Ix2, none => none
    | .RsL, some b => some (.RsL, ![[], [], [b], [], [], [], []])
    | .RsL, none => some (.L, z7)
    | .Cmp, some _ => some (.Cmp2, z7)
    | .Cmp, none => some (.Bk, z7)
    | .Cmp2, some _ => some (.Cmp, ![[], [], [], [], [], [true], []])
    | .Cmp2, none => some (.Mv, ![[], [], [], [], [], [true], []])
    | .Mv, some _ => some (.Mv, ![[], [], [], [], [], [true], []])
    | .Mv, none => some (.Bk, z7)
    | .Bk, some _ => some (.Bk, ![[], [], [], [], [true], [], []])
    | .Bk, none => some (.L, z7)
    | .ClB, some _ => some (.ClB, z7)
    | .ClB, none => some (.Fl, z7)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [], [], [b]])
    | .Fl, none => some (.Pm, ![[], [], [], [], [], [], [false]])
    | .Pm, some _ => some (.Pm, ![[], [], [], [], [], [], [true]])
    | .Pm, none => none

/-! ## Header: copy `1^n 0` and build `Nat.bits n` on B -/

theorem inc_pop : ∀ (j : ℕ) (a R r Mx t : List Bool),
    Runs mspec (.run .Inc ![a, R, List.replicate j true ++ r, [], Mx, t, []])
      (.run .Inc ![a, R, r, [], Mx, List.replicate j false ++ t, []]) j
  | 0, a, R, r, Mx, t => by simpa using Runs.refl mspec _
  | j + 1, a, R, r, Mx, t => by
    have h1 : Runs mspec (.run .Inc ![a, R, List.replicate (j + 1) true ++ r, [], Mx, t, []])
        (.run .Inc ![a, R, List.replicate j true ++ r, [], Mx, false :: t, []]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a R r Mx (false :: t))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem rsH : ∀ (W a R X Mx : List Bool),
    Runs mspec (.run .RsH ![a, R, X, [], Mx, W, []])
      (.run .H ![a, R, W.reverse ++ X, [], Mx, [], []]) (W.length + 1)
  | [], a, R, X, Mx => by sm_step
  | x :: W, a, R, X, Mx => by
    have h1 : Runs mspec (.run .RsH ![a, R, X, [], Mx, x :: W, []])
        (.run .RsH ![a, R, x :: X, [], Mx, W, []]) 1 := by sm_step
    have h := rsH W a R (x :: X) Mx
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem inc_runs (a R Mx : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs mspec (.run .Inc ![a, R, Nat.bits m, [], Mx, [], []])
      (.run .H ![a, R, Nat.bits (m + 1), [], Mx, [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop j a R r Mx []
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs mspec (.run .Inc ![a, R, [], [], Mx, List.replicate j false, []])
        (.run .RsH ![a, R, [true], [], Mx, List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsH (List.replicate j false) a R [true] Mx
    simp only [List.reverse_replicate, List.length_replicate] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩
  · have h2 : Runs mspec (.run .Inc ![a, R, false :: r', [], Mx, List.replicate j false, []])
        (.run .RsH ![a, R, true :: r', [], Mx, List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsH (List.replicate j false) a R (true :: r') Mx
    simp only [List.reverse_replicate, List.length_replicate] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc Mx : List Bool), ∃ t ≤ j * (2 * (m + j) + 3) + 1,
    Runs mspec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, [], Mx, [], []])
      (.run .L ![rest, false :: (List.replicate j true ++ acc), Nat.bits (m + j), [], Mx, [], []]) t
  | 0, m, rest, acc, Mx => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc, Mx => by
    have h1 : Runs mspec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m, [],
          Mx, [], []])
        (.run .Inc ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m, [], Mx, [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_runs (List.replicate j true ++ false :: rest) (true :: acc) Mx m
    obtain ⟨t₃, ht₃, h3⟩ := hdr_loop j (m + 1) rest (true :: acc) Mx
    have e1 : ∀ l : List Bool, List.replicate j true ++ true :: l = List.replicate (j + 1) true ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    have e2 : m + 1 + j = m + (j + 1) := by omega
    rw [e1, e2] at h3
    refine ⟨1 + t₂ + t₃, ?_, (h1.trans h2).trans h3⟩
    have : t₃ ≤ j * (2 * (m + (j + 1)) + 3) + 1 := by rw [← e2]; exact ht₃
    nlinarith

/-! ## Literals: copy, count, skip the index with the template B -/

theorem rsL : ∀ (W a R X c M : List Bool),
    Runs mspec (.run .RsL ![a, R, X, c, M, W, []])
      (.run .L ![a, R, W.reverse ++ X, c, M, [], []]) (W.length + 1)
  | [], a, R, X, c, M => by sm_step
  | x :: W, a, R, X, c, M => by
    have h1 : Runs mspec (.run .RsL ![a, R, X, c, M, x :: W, []])
        (.run .RsL ![a, R, x :: X, c, M, W, []]) 1 := by sm_step
    have h := rsL W a R (x :: X) c M
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem ix_loop : ∀ (T x : List Bool), x.length = T.length → ∀ (w R c M Wst : List Bool),
    Runs mspec (.run .Ix ![x ++ w, R, T, c, M, Wst, []])
      (.run .RsL ![w, x.reverse ++ R, [], c, M, T.reverse ++ Wst, []]) (2 * T.length + 1)
  | [], [], _, w, R, c, M, Wst => by
    refine (Runs.single ?_).cast (by simp)
    simp [step, popS]
    try (funext k; fin_cases k <;> simp)
  | [], _ :: _, h, _, _, _, _, _ => by simp at h
  | _ :: _, [], h, _, _, _, _, _ => by simp at h
  | t :: T, y :: x, h, w, R, c, M, Wst => by
    have hl : x.length = T.length := by simpa using h
    have h1 : Runs mspec (.run .Ix ![(y :: x) ++ w, R, t :: T, c, M, Wst, []])
        (.run .Ix2 ![y :: (x ++ w), R, T, c, M, t :: Wst, []]) 1 := by sm_step
    have h2 : Runs mspec (.run .Ix2 ![y :: (x ++ w), R, T, c, M, t :: Wst, []])
        (.run .Ix ![x ++ w, y :: R, T, c, M, t :: Wst, []]) 1 := by sm_step
    have h3 := ix_loop T x hl w (y :: R) c M (t :: Wst)
    have e1 : x.reverse ++ y :: R = (y :: x).reverse ++ R := by simp
    have e2 : T.reverse ++ t :: Wst = (t :: T).reverse ++ Wst := by simp
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by simp only [List.length_cons]; omega)

theorem lit_run {n : ℕ} (l : Lit n) (T : List Bool) (hT : T.length = Nat.size n)
    (w R : List Bool) (c : ℕ) (M : List Bool) :
    Runs mspec (.run .L ![encLit l ++ w, R, T, List.replicate c true, M, [], []])
      (.run .L ![w, (encLit l).reverse ++ R, T, List.replicate (c + 1) true, M, [], []])
      (3 * T.length + 4) := by
  have e0 : encLit l ++ w = true :: l.pos :: (bitsFixed (Nat.size n) l.var.val ++ w) := by
    simp [encLit]
  rw [e0]
  have h1 : Runs mspec (.run .L ![true :: l.pos :: (bitsFixed (Nat.size n) l.var.val ++ w), R, T,
        List.replicate c true, M, [], []])
      (.run .Sg ![l.pos :: (bitsFixed (Nat.size n) l.var.val ++ w), true :: R, T,
        true :: List.replicate c true, M, [], []]) 1 := by sm_step
  have h2 : Runs mspec (.run .Sg ![l.pos :: (bitsFixed (Nat.size n) l.var.val ++ w), true :: R, T,
        true :: List.replicate c true, M, [], []])
      (.run .Ix ![bitsFixed (Nat.size n) l.var.val ++ w, l.pos :: true :: R, T,
        true :: List.replicate c true, M, [], []]) 1 := by sm_step
  have hl : (bitsFixed (Nat.size n) l.var.val).length = T.length := by
    rw [hT]; simp [bitsFixed]
  have h3 := ix_loop T (bitsFixed (Nat.size n) l.var.val) hl w (l.pos :: true :: R)
    (true :: List.replicate c true) M []
  have h4 := rsL (T.reverse ++ []) w ((bitsFixed (Nat.size n) l.var.val).reverse ++ l.pos :: true :: R) []
    (true :: List.replicate c true) M
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse] at h3 h4
  have e1 : (bitsFixed (Nat.size n) l.var.val).reverse ++ l.pos :: true :: R = (encLit l).reverse ++ R := by
    simp [encLit]
  have e2 : true :: List.replicate c true = List.replicate (c + 1) true := rfl
  rw [e1] at h3 h4
  rw [← e2]
  exact (((h1.trans h2).trans h3).trans h4).cast (by omega)

theorem lits_run {n : ℕ} (T : List Bool) (hT : T.length = Nat.size n) (M : List Bool) :
    ∀ (C : List (Lit n)) (w R : List Bool) (c : ℕ),
    Runs mspec (.run .L ![C.flatMap encLit ++ w, R, T, List.replicate c true, M, [], []])
      (.run .L ![w, (C.flatMap encLit).reverse ++ R, T, List.replicate (c + C.length) true, M, [], []])
      (C.length * (3 * T.length + 4))
  | [], w, R, c => by simpa using Runs.refl mspec _
  | l :: C, w, R, c => by
    have h1 := lit_run l T hT (C.flatMap encLit ++ w) R c M
    have h2 := lits_run T hT M C w ((encLit l).reverse ++ R) (c + 1)
    have e0 : (l :: C).flatMap encLit ++ w = encLit l ++ (C.flatMap encLit ++ w) := by simp
    have e1 : (C.flatMap encLit).reverse ++ ((encLit l).reverse ++ R) =
        ((l :: C).flatMap encLit).reverse ++ R := by simp
    have e2 : c + 1 + C.length = c + (l :: C).length := by simp only [List.length_cons]; omega
    rw [e1, e2] at h2
    rw [e0]
    exact (h1.trans h2).cast (by simp only [List.length_cons]; ring)

/-! ## Clause end: `Mx := max Cur Mx` -/

theorem bk_loop (a R B : List Bool) : ∀ (j : ℕ) (Mx : List Bool),
    Runs mspec (.run .Bk ![a, R, B, [], Mx, List.replicate j true, []])
      (.run .L ![a, R, B, [], List.replicate j true ++ Mx, [], []]) (j + 1)
  | 0, Mx => by sm_step
  | j + 1, Mx => by
    have h1 : Runs mspec (.run .Bk ![a, R, B, [], Mx, List.replicate (j + 1) true, []])
        (.run .Bk ![a, R, B, [], true :: Mx, List.replicate j true, []]) 1 := by sm_step
    have h := bk_loop a R B j (true :: Mx)
    have e1 : List.replicate j true ++ true :: Mx = List.replicate (j + 1) true ++ Mx := by
      simp [List.replicate_succ', List.append_assoc]
    rw [e1] at h
    exact (h1.trans h).cast (by omega)

theorem mv_loop (a R B : List Bool) : ∀ (c j : ℕ),
    Runs mspec (.run .Mv ![a, R, B, List.replicate c true, [], List.replicate j true, []])
      (.run .Bk ![a, R, B, [], [], List.replicate (c + j) true, []]) (c + 1)
  | 0, j => by
    have h : Runs mspec (.run .Mv ![a, R, B, List.replicate 0 true, [], List.replicate j true, []])
        (.run .Bk ![a, R, B, [], [], List.replicate j true, []]) 1 := by sm_step
    simpa using h
  | c + 1, j => by
    have h1 : Runs mspec (.run .Mv ![a, R, B, List.replicate (c + 1) true, [], List.replicate j true, []])
        (.run .Mv ![a, R, B, List.replicate c true, [], List.replicate (j + 1) true, []]) 1 := by sm_step
    have h := mv_loop a R B c (j + 1)
    rw [show c + (j + 1) = c + 1 + j by omega] at h
    exact (h1.trans h).cast (by omega)

theorem cmp_loop (a R B : List Bool) : ∀ (c M j : ℕ), ∃ t ≤ 3 * c + j + 3,
    Runs mspec (.run .Cmp ![a, R, B, List.replicate c true, List.replicate M true, List.replicate j true, []])
      (.run .L ![a, R, B, [], List.replicate (max c M + j) true, [], []]) t
  | 0, M, j => by
    have h1 : Runs mspec (.run .Cmp ![a, R, B, List.replicate 0 true, List.replicate M true,
          List.replicate j true, []])
        (.run .Bk ![a, R, B, [], List.replicate M true, List.replicate j true, []]) 1 := by sm_step
    have h2 := bk_loop a R B j (List.replicate M true)
    have hall := h1.trans h2
    rw [List.replicate_append_replicate, show j + M = max 0 M + j by omega] at hall
    exact ⟨_, by omega, hall⟩
  | c + 1, 0, j => by
    have h1 : Runs mspec (.run .Cmp ![a, R, B, List.replicate (c + 1) true, List.replicate 0 true,
          List.replicate j true, []])
        (.run .Cmp2 ![a, R, B, List.replicate c true, [], List.replicate j true, []]) 1 := by sm_step
    have h2 : Runs mspec (.run .Cmp2 ![a, R, B, List.replicate c true, [], List.replicate j true, []])
        (.run .Mv ![a, R, B, List.replicate c true, [], List.replicate (j + 1) true, []]) 1 := by sm_step
    have h3 := mv_loop a R B c (j + 1)
    have h4 := bk_loop a R B (c + (j + 1)) []
    have hall := ((h1.trans h2).trans h3).trans h4
    rw [List.append_nil, show c + (j + 1) = max (c + 1) 0 + j by omega] at hall
    exact ⟨_, by omega, hall⟩
  | c + 1, M + 1, j => by
    have h1 : Runs mspec (.run .Cmp ![a, R, B, List.replicate (c + 1) true, List.replicate (M + 1) true,
          List.replicate j true, []])
        (.run .Cmp2 ![a, R, B, List.replicate c true, List.replicate (M + 1) true,
          List.replicate j true, []]) 1 := by sm_step
    have h2 : Runs mspec (.run .Cmp2 ![a, R, B, List.replicate c true, List.replicate (M + 1) true,
          List.replicate j true, []])
        (.run .Cmp ![a, R, B, List.replicate c true, List.replicate M true,
          List.replicate (j + 1) true, []]) 1 := by sm_step
    obtain ⟨t, ht, h3⟩ := cmp_loop a R B c M (j + 1)
    rw [show max c M + (j + 1) = max (c + 1) (M + 1) + j by omega] at h3
    exact ⟨1 + 1 + t, by omega, (h1.trans h2).trans h3⟩

/-! ## Clauses -/

theorem litsLen {n : ℕ} : ∀ C : List (Lit n), (C.flatMap encLit).length = C.length * (Nat.size n + 2)
  | [] => by simp
  | l :: C => by
    rw [List.flatMap_cons, List.length_append, litsLen C]
    simp only [encLit, bitsFixed, List.length_cons, List.length_map, List.length_range]
    ring

theorem clauseLen {n : ℕ} (C : List (Lit n)) : (encClause C).length = C.length * (Nat.size n + 2) + 1 := by
  rw [encClause, List.length_append, litsLen]
  simp

theorem clause_run {n : ℕ} (T : List Bool) (hT : T.length = Nat.size n) (C : List (Lit n))
    (M : ℕ) (w R : List Bool) : ∃ t ≤ 4 * (encClause C).length,
    Runs mspec (.run .L ![encClause C ++ w, R, T, [], List.replicate M true, [], []])
      (.run .L ![w, (encClause C).reverse ++ R, T, [], List.replicate (max C.length M) true, [], []]) t := by
  have e0 : encClause C ++ w = C.flatMap encLit ++ false :: w := by simp [encClause]
  rw [e0]
  have h1 := lits_run T hT (List.replicate M true) C (false :: w) R 0
  rw [Nat.zero_add, List.replicate_zero] at h1
  have h2 : Runs mspec (.run .L ![false :: w, (C.flatMap encLit).reverse ++ R, T, List.replicate C.length true,
        List.replicate M true, [], []])
      (.run .Cmp ![w, false :: ((C.flatMap encLit).reverse ++ R), T, List.replicate C.length true,
        List.replicate M true, List.replicate 0 true, []]) 1 := by sm_step
  obtain ⟨t3, ht3, h3⟩ := cmp_loop w (false :: ((C.flatMap encLit).reverse ++ R)) T C.length M 0
  have e1 : false :: ((C.flatMap encLit).reverse ++ R) = (encClause C).reverse ++ R := by
    simp [encClause]
  rw [e1, Nat.add_zero] at h3
  rw [e1] at h2
  refine ⟨_, ?_, (h1.trans h2).trans h3⟩
  rw [clauseLen, hT]
  nlinarith [Nat.zero_le (C.length * Nat.size n)]

theorem clauses_run {n : ℕ} (T : List Bool) (hT : T.length = Nat.size n) :
    ∀ (Cs : List (List (Lit n))) (M : ℕ) (w R : List Bool), ∃ t ≤ 4 * (Cs.flatMap encClause).length,
    Runs mspec (.run .L ![Cs.flatMap encClause ++ w, R, T, [], List.replicate M true, [], []])
      (.run .L ![w, (Cs.flatMap encClause).reverse ++ R, T, [],
        List.replicate (max M ((Cs.map List.length).foldr max 0)) true, [], []]) t
  | [], M, w, R => ⟨0, by simp, by simpa [max_eq_left (Nat.zero_le M)] using Runs.refl mspec _⟩
  | C :: Cs, M, w, R => by
    obtain ⟨t1, ht1, h1⟩ := clause_run T hT C M (Cs.flatMap encClause ++ w) R
    obtain ⟨t2, ht2, h2⟩ := clauses_run T hT Cs (max C.length M) w ((encClause C).reverse ++ R)
    have e0 : (C :: Cs).flatMap encClause ++ w = encClause C ++ (Cs.flatMap encClause ++ w) := by simp
    have e1 : (Cs.flatMap encClause).reverse ++ ((encClause C).reverse ++ R) =
        ((C :: Cs).flatMap encClause).reverse ++ R := by simp
    have e2 : max (max C.length M) ((Cs.map List.length).foldr max 0) =
        max M (((C :: Cs).map List.length).foldr max 0) := by
      simp only [List.map_cons, List.foldr_cons]; omega
    rw [e1, e2] at h2
    rw [e0]
    refine ⟨t1 + t2, ?_, h1.trans h2⟩
    simp only [List.flatMap_cons, List.length_append]
    omega

theorem foldr_le {n : ℕ} : ∀ Cs : List (List (Lit n)),
    (Cs.map List.length).foldr max 0 ≤ (Cs.flatMap encClause).length
  | [] => by simp
  | C :: Cs => by
    have ih := foldr_le Cs
    have hc := clauseLen C
    have : C.length ≤ C.length * (Nat.size n + 2) := by nlinarith
    simp only [List.map_cons, List.foldr_cons, List.flatMap_cons, List.length_append]
    generalize C.length * (Nat.size n + 2) = P at hc this
    omega

/-! ## End: flush, then push `0` and `1^kmax` on top of the output -/

theorem clb_loop (R M : List Bool) : ∀ x : List Bool,
    Runs mspec (.run .ClB ![[], R, x, [], M, [], []]) (.run .Fl ![[], R, [], [], M, [], []]) (x.length + 1)
  | [] => by sm_step
  | b :: x => by
    have h1 : Runs mspec (.run .ClB ![[], R, b :: x, [], M, [], []])
        (.run .ClB ![[], R, x, [], M, [], []]) 1 := by sm_step
    exact (h1.trans (clb_loop R M x)).cast (by simp only [List.length_cons]; omega)

theorem fl_loop (M : List Bool) : ∀ (R O : List Bool),
    Runs mspec (.run .Fl ![[], R, [], [], M, [], O])
      (.run .Pm ![[], [], [], [], M, [], false :: (R.reverse ++ O)]) (R.length + 1)
  | [], O => by sm_step
  | x :: R, O => by
    have h : Runs mspec (.run .Fl ![[], x :: R, [], [], M, [], O])
        (.run .Fl ![[], R, [], [], M, [], x :: O]) 1 := by sm_step
    have h' := fl_loop M R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

theorem pm_loop : ∀ (j : ℕ) (O : List Bool),
    Runs mspec (.run .Pm ![[], [], [], [], List.replicate j true, [], O])
      (.done ![[], [], [], [], [], [], List.replicate j true ++ O]) (j + 1)
  | 0, O => by sm_step
  | j + 1, O => by
    have h : Runs mspec (.run .Pm ![[], [], [], [], List.replicate (j + 1) true, [], O])
        (.run .Pm ![[], [], [], [], List.replicate j true, [], true :: O]) 1 := by sm_step
    have h' := pm_loop j (true :: O)
    have e : List.replicate j true ++ true :: O = List.replicate (j + 1) true ++ O := by
      simp [List.replicate_succ', List.append_assoc]
    rw [e] at h'
    exact (h.trans h').cast (by omega)

/-! ## The whole run -/

theorem upd7 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl

theorem upd7' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem max_runs (I : ReaderETHC.Inst) :
    ∃ t ≤ 1000 * ((ReaderETHC.encInst I).length + 1) ^ 2,
    Runs mspec (.run .St ![ReaderETHC.encInst I, [], [], [], [], [], []])
      (.done ![[], [], [], [], [], [], List.replicate (kmax I) true ++ false :: ReaderETHC.encInst I]) t := by
  obtain ⟨n, Cs⟩ := I
  have hE : ReaderETHC.encInst ⟨n, Cs⟩ = List.replicate n true ++ false :: Cs.flatMap encClause := by
    simp [encInst, unary]
  have hK : kmax ⟨n, Cs⟩ = max 1 ((Cs.map List.length).foldr max 0) := rfl
  rw [hE, hK]
  have hT : (Nat.bits n).length = Nat.size n := Nat.size_eq_bits_len n
  have hSle : (Nat.bits n).length ≤ n := bits_length_le n
  have hfl := foldr_le Cs
  have h1 : Runs mspec (.run .St ![List.replicate n true ++ false :: Cs.flatMap encClause, [], [], [], [],
        [], []])
      (.run .H ![List.replicate n true ++ false :: Cs.flatMap encClause, [], [], [], List.replicate 1 true,
        [], []]) 1 := by sm_step
  obtain ⟨t2, ht2, h2⟩ := hdr_loop n 0 (Cs.flatMap encClause) [] (List.replicate 1 true)
  rw [Nat.zero_bits, Nat.zero_add, List.append_nil] at h2
  obtain ⟨t3, ht3, h3⟩ := clauses_run (Nat.bits n) hT Cs 1 []
    (false :: List.replicate n true)
  rw [List.append_nil] at h3
  obtain ⟨R7, hR7⟩ : ∃ R7, R7 = (Cs.flatMap encClause).reverse ++ false :: List.replicate n true :=
    ⟨_, rfl⟩
  rw [← hR7] at h3
  have h4 : Runs mspec (.run .L ![[], R7, Nat.bits n, [],
        List.replicate (max 1 ((Cs.map List.length).foldr max 0)) true, [], []])
      (.run .ClB ![[], R7, Nat.bits n, [],
        List.replicate (max 1 ((Cs.map List.length).foldr max 0)) true, [], []]) 1 := by sm_step
  have h5 := clb_loop R7 (List.replicate (max 1 ((Cs.map List.length).foldr max 0)) true) (Nat.bits n)
  have h6 := fl_loop (List.replicate (max 1 ((Cs.map List.length).foldr max 0)) true) R7 []
  have h7 := pm_loop (max 1 ((Cs.map List.length).foldr max 0)) (false :: (R7.reverse ++ []))
  have hall := (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7
  have eOut : R7.reverse ++ [] = List.replicate n true ++ false :: Cs.flatMap encClause := by
    rw [hR7]; simp
  rw [eOut] at hall
  refine ⟨_, ?_, hall⟩
  have hR7l : R7.length = (Cs.flatMap encClause).length + 1 + n := by
    rw [hR7]
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_replicate]
    omega
  simp only [List.length_append, List.length_cons, List.length_replicate, hR7l]
  have hmx : max 1 ((Cs.map List.length).foldr max 0) ≤ (Cs.flatMap encClause).length + 1 := by omega
  nlinarith [Nat.zero_le (n * (Cs.flatMap encClause).length),
    Nat.zero_le ((Cs.flatMap encClause).length * (Cs.flatMap encClause).length), Nat.zero_le (n * n)]

/-- The machine. -/
noncomputable abbrev maxTM : Turing.FinTM2 := StackMachine.tm mspec .St 0 6

/-- **Prefix reader C's word with the longest clause length in unary.** -/
theorem max_outputs (I : ReaderETHC.Inst) :
    ∃ t ≤ 1000 * ((ReaderETHC.encInst I).length + 1) ^ 2,
      Nonempty (Turing.TM2OutputsInTime maxTM (ReaderETHC.encInst I)
        (some (List.replicate (kmax I) true ++ false :: ReaderETHC.encInst I)) t) := by
  obtain ⟨t, ht, h⟩ := max_runs I
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList maxTM _)
  rw [init_eq, halt_eq, upd7, upd7']
  exact (tm2_iter mspec _ _).trans (congrArg (Option.map StackMachine.emb) h)

end ETHC1Max

#print axioms ETHC1Max.max_outputs
