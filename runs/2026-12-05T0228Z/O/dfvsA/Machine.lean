import Closure.UGAIn
import Closure.UGAConvMachine
import ComparatorChallenges.DirectedFeedback

/-!
# O155 reader A, DFVS: the frozen gap instance to a pair stream, as a stack machine (run 2026-12-05T0228Z)

OpenAI's `GapInstance.bits` is all unary (`natBits x = 1^x 0`): `k`, then `n`, the names `0 … n-1`, the arc count
`m`, the endpoints of every arc. Reader A's `encDigraphK (G, k)` is `encNat n`, the flagged arc list
(`true :: encNat u ++ encNat v` per arc, then `false`), then `encNat k`. The machine writes the pair stream
`tk n ++ arcs (lits [true] ++ tk u ++ tk v) ++ lits [false] ++ tk k`; reader A's counting machine `UGA.ubAComp`
turns it into reader A's code. A unary word `1^x 0` becomes `tk x` bit by bit; `k` is kept on a stack (it comes
first in the input, last in the output); `n` is kept on a stack to skip exactly `n` names.

Stacks (`Fin 5`): 0 input, 1 `K`, 2 `N`, 3 `O` (output, reversed), 4 output. Typed: correct on frozen words only.
-/

open StackMachine OAI OAI.DirectedFeedback UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace DFVSA

inductive DQ | k0 | n0 | s0 | s1 | m0 | a0 | au | av | e0 | k1 | fl
  deriving DecidableEq

instance : Fintype DQ := ⟨{.k0, .n0, .s0, .s1, .m0, .a0, .au, .av, .e0, .k1, .fl}, by intro x; cases x <;> simp⟩

def P (k : Fin 5) (l : List Bool) : Fin 5 → List Bool := fun j => if j = k then l else []
def P2 (k : Fin 5) (l : List Bool) (k' : Fin 5) (m : List Bool) : Fin 5 → List Bool :=
  fun j => if j = k then l else if j = k' then m else []
def P0 : Fin 5 → List Bool := fun _ => []

/-- `[true, true]` reversed, `[true, false]` reversed. -/
def TT : List Bool := [true, true]
def TF : List Bool := [false, true]

def spec : Spec (Fin 5) DQ where
  rd q := match q with
    | .k0 | .n0 | .s1 | .m0 | .a0 | .au | .av => some 0
    | .s0 => some 2
    | .e0 => none
    | .k1 => some 1
    | .fl => some 3
  δ q o := match q, o with
    | .k0, some true => some (.k0, P 1 [true])
    | .k0, _ => some (.n0, P0)
    | .n0, some true => some (.n0, P2 2 [true] 3 TT)
    | .n0, _ => some (.s0, P 3 TF)
    | .s0, some _ => some (.s1, P0)
    | .s0, none => some (.m0, P0)
    | .s1, some true => some (.s1, P0)
    | .s1, _ => some (.s0, P0)
    | .m0, some true => some (.m0, P0)
    | .m0, _ => some (.a0, P0)
    | .a0, some true => some (.au, P 3 (TT ++ [true, false]))
    | .a0, some false => some (.av, P 3 (TF ++ [true, false]))
    | .a0, none => some (.e0, P0)
    | .au, some true => some (.au, P 3 TT)
    | .au, _ => some (.av, P 3 TF)
    | .av, some true => some (.av, P 3 TT)
    | .av, _ => some (.a0, P 3 TF)
    | .e0, _ => some (.k1, P 3 [false, false])
    | .k1, some _ => some (.k1, P 3 TT)
    | .k1, none => some (.fl, P 3 TF)
    | .fl, some b => some (.fl, P 4 [b])
    | .fl, none => none

/-- One step, as a rewriting lemma on explicit stacks. -/
theorem st (q q' : DQ) (S S' : Fin 5 → List Bool) (h : step spec (.run q S) = some (.run q' S')) :
    Runs spec (.run q S) (.run q' S') 1 := Runs.single h

abbrev C (q : DQ) (a b c d e : List Bool) : Cfg (Fin 5) DQ := .run q ![a, b, c, d, e]

def nb (x : ℕ) : List Bool := natBits x

theorem tk_succ_rev (j : ℕ) : (tk (j + 1)).reverse = (tk j).reverse ++ TT := by
  simp [tk, TT]

theorem k_loop (N O : List Bool) : ∀ (j : ℕ) (w K : List Bool),
    Runs spec (C .k0 (List.replicate j true ++ false :: w) K N O [])
      (C .n0 w (List.replicate j true ++ K) N O []) (j + 1)
  | 0, w, K => by
    apply Runs.single; simp [step, popS, spec, P0]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w, K => by
    have h1 : Runs spec (C .k0 (List.replicate (j + 1) true ++ false :: w) K N O [])
        (C .k0 (List.replicate j true ++ false :: w) (true :: K) N O []) 1 := by
      apply Runs.single; simp [step, popS, spec, P, List.replicate_succ]; try (funext i; fin_cases i <;> rfl)
    have h2 := k_loop N O j w (true :: K)
    rw [show List.replicate j true ++ true :: K = List.replicate (j + 1) true ++ K by
      simp [List.replicate_succ']] at h2
    exact (h1.trans h2).cast (by omega)

theorem n_loop (K : List Bool) : ∀ (j : ℕ) (w N O : List Bool),
    Runs spec (C .n0 (List.replicate j true ++ false :: w) K N O [])
      (C .s0 w K (List.replicate j true ++ N) ((tk j).reverse ++ O) []) (j + 1)
  | 0, w, N, O => by
    apply Runs.single; simp [step, popS, spec, P, tk, TF]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w, N, O => by
    have h1 : Runs spec (C .n0 (List.replicate (j + 1) true ++ false :: w) K N O [])
        (C .n0 (List.replicate j true ++ false :: w) K (true :: N) (TT ++ O) []) 1 := by
      apply Runs.single; simp [step, popS, spec, P2, List.replicate_succ, TT]; try (funext i; fin_cases i <;> rfl)
    have h2 := n_loop K j w (true :: N) (TT ++ O)
    rw [show List.replicate j true ++ true :: N = List.replicate (j + 1) true ++ N by
      simp [List.replicate_succ'], ← List.append_assoc, ← tk_succ_rev] at h2
    exact (h1.trans h2).cast (by omega)

theorem s1_loop (K N O : List Bool) : ∀ (j : ℕ) (w : List Bool),
    Runs spec (C .s1 (List.replicate j true ++ false :: w) K N O []) (C .s0 w K N O []) (j + 1)
  | 0, w => by
    apply Runs.single; simp [step, popS, spec, P0]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w => by
    have h1 : Runs spec (C .s1 (List.replicate (j + 1) true ++ false :: w) K N O [])
        (C .s1 (List.replicate j true ++ false :: w) K N O []) 1 := by
      apply Runs.single; simp [step, popS, spec, P0, List.replicate_succ]; try (funext i; fin_cases i <;> rfl)
    exact (h1.trans (s1_loop K N O j w)).cast (by omega)

/-- Skip the names: `L` unary words, one unit of `N` per word. -/
theorem skip_loop (K O : List Bool) : ∀ (L : List ℕ) (w : List Bool),
    ∃ t ≤ 2 * (L.flatMap nb).length + 1,
      Runs spec (C .s0 ((L.flatMap nb) ++ w) K (List.replicate L.length true) O []) (C .m0 w K [] O []) t
  | [], w => ⟨1, by simp, by apply Runs.single; simp [step, popS, spec, P0]; try (funext i; fin_cases i <;> rfl)⟩
  | x :: L, w => by
    obtain ⟨t, ht, h⟩ := skip_loop K O L w
    have h1 : Runs spec (C .s0 (((x :: L).flatMap nb) ++ w) K (List.replicate (x :: L).length true) O [])
        (C .s1 (List.replicate x true ++ false :: ((L.flatMap nb) ++ w)) K (List.replicate L.length true) O []) 1 := by
      apply Runs.single
      simp [step, popS, spec, P0, nb, natBits, List.replicate_succ]
      funext i; fin_cases i <;> rfl
    refine ⟨1 + (x + 1) + t, ?_, (h1.trans (s1_loop K _ O x _)).trans h⟩
    simp [nb, natBits] at ht ⊢; omega

theorem m_loop (K O : List Bool) : ∀ (j : ℕ) (w : List Bool),
    Runs spec (C .m0 (List.replicate j true ++ false :: w) K [] O []) (C .a0 w K [] O []) (j + 1)
  | 0, w => by
    apply Runs.single; simp [step, popS, spec, P0]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w => by
    have h1 : Runs spec (C .m0 (List.replicate (j + 1) true ++ false :: w) K [] O [])
        (C .m0 (List.replicate j true ++ false :: w) K [] O []) 1 := by
      apply Runs.single; simp [step, popS, spec, P0, List.replicate_succ]; try (funext i; fin_cases i <;> rfl)
    exact (h1.trans (m_loop K O j w)).cast (by omega)

theorem av_loop (K : List Bool) : ∀ (j : ℕ) (w O : List Bool),
    Runs spec (C .av (List.replicate j true ++ false :: w) K [] O [])
      (C .a0 w K [] ((tk j).reverse ++ O) []) (j + 1)
  | 0, w, O => by
    apply Runs.single; simp [step, popS, spec, P, tk, TF]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w, O => by
    have h1 : Runs spec (C .av (List.replicate (j + 1) true ++ false :: w) K [] O [])
        (C .av (List.replicate j true ++ false :: w) K [] (TT ++ O) []) 1 := by
      apply Runs.single; simp [step, popS, spec, P, List.replicate_succ, TT]; try (funext i; fin_cases i <;> rfl)
    have h2 := av_loop K j w (TT ++ O)
    rw [← List.append_assoc, ← tk_succ_rev] at h2
    exact (h1.trans h2).cast (by omega)

theorem au_loop (K : List Bool) : ∀ (j : ℕ) (w O : List Bool),
    Runs spec (C .au (List.replicate j true ++ false :: w) K [] O [])
      (C .av w K [] ((tk j).reverse ++ O) []) (j + 1)
  | 0, w, O => by
    apply Runs.single; simp [step, popS, spec, P, tk, TF]; try (funext i; fin_cases i <;> rfl)
  | j + 1, w, O => by
    have h1 : Runs spec (C .au (List.replicate (j + 1) true ++ false :: w) K [] O [])
        (C .au (List.replicate j true ++ false :: w) K [] (TT ++ O) []) 1 := by
      apply Runs.single; simp [step, popS, spec, P, List.replicate_succ, TT]; try (funext i; fin_cases i <;> rfl)
    have h2 := au_loop K j w (TT ++ O)
    rw [← List.append_assoc, ← tk_succ_rev] at h2
    exact (h1.trans h2).cast (by omega)

/-- The stream of one arc. -/
def arcS (e : ℕ × ℕ) : List Bool := lits [true] ++ tk e.1 ++ tk e.2

theorem arc_run (K : List Bool) (e : ℕ × ℕ) (w O : List Bool) :
    Runs spec (C .a0 (nb e.1 ++ nb e.2 ++ w) K [] O [])
      (C .a0 w K [] ((arcS e).reverse ++ O) []) (e.1 + 1 + (e.2 + 1)) := by
  rcases e with ⟨u, v⟩
  cases u with
  | zero =>
    have h1 : Runs spec (C .a0 (nb 0 ++ nb v ++ w) K [] O [])
        (C .av (List.replicate v true ++ false :: w) K [] ((lits [true] ++ tk 0).reverse ++ O) []) 1 := by
      apply Runs.single; simp [step, popS, spec, P, nb, natBits, lits, tk, TF]; try (funext i; fin_cases i <;> rfl)
    have h2 := av_loop K v w ((lits [true] ++ tk 0).reverse ++ O)
    have := h1.trans h2
    simp only [arcS, List.reverse_append, List.append_assoc] at this ⊢
    exact this.cast (by omega)
  | succ j =>
    have h1 : Runs spec (C .a0 (nb (j + 1) ++ nb v ++ w) K [] O [])
        (C .au (List.replicate j true ++ false :: (nb v ++ w)) K [] ((lits [true] ++ [true, true]).reverse ++ O) []) 1 := by
      apply Runs.single; simp [step, popS, spec, P, nb, natBits, lits, TT, List.replicate_succ]
      funext i; fin_cases i <;> rfl
    have h2 := au_loop K j (nb v ++ w) ((lits [true] ++ [true, true]).reverse ++ O)
    have h3 := av_loop K v w ((tk j).reverse ++ ((lits [true] ++ [true, true]).reverse ++ O))
    have := (h1.trans h2)
    simp only [nb, natBits, List.append_assoc, List.singleton_append] at this h3
    have h4 := this.trans h3
    have e : (tk v).reverse ++ ((tk j).reverse ++ ((lits [true] ++ [true, true]).reverse ++ O)) =
        (arcS (j + 1, v)).reverse ++ O := by
      simp [arcS, tk, List.reverse_append]
    rw [e] at h4
    simpa [nb, natBits, List.append_assoc] using h4.cast (by omega)

def arcsS (L : List (ℕ × ℕ)) : List Bool := L.flatMap arcS

def arcsB (L : List (ℕ × ℕ)) : List Bool := L.flatMap fun e => nb e.1 ++ nb e.2

theorem arcs_run (K : List Bool) : ∀ (L : List (ℕ × ℕ)) (O : List Bool),
    Runs spec (C .a0 (arcsB L) K [] O []) (C .a0 [] K [] ((arcsS L).reverse ++ O) []) (arcsB L).length
  | [], O => by simpa [arcsB, arcsS] using Runs.refl spec (C .a0 [] K [] O [])
  | e :: L, O => by
    have h1 := arc_run K e (arcsB L) O
    have h2 := arcs_run K L ((arcS e).reverse ++ O)
    have := h1.trans h2
    simp only [arcsB, arcsS, List.flatMap_cons, List.reverse_append, List.append_assoc] at this ⊢
    exact this.cast (by simp [nb, natBits]; omega)

theorem end_run (j : ℕ) (O : List Bool) :
    Runs spec (C .a0 [] (List.replicate j true) [] O [])
      (C .fl [] [] [] ((lits [false] ++ tk j).reverse ++ O) []) (j + 3) := by
  have h1 : Runs spec (C .a0 [] (List.replicate j true) [] O []) (C .e0 [] (List.replicate j true) [] O []) 1 := by
    apply Runs.single; simp [step, popS, spec, P0]; try (funext i; fin_cases i <;> rfl)
  have h2 : Runs spec (C .e0 [] (List.replicate j true) [] O [])
      (C .k1 [] (List.replicate j true) [] ([false, false] ++ O) []) 1 := by
    apply Runs.single; simp [step, popS, spec, P]; try (funext i; fin_cases i <;> rfl)
  have k1 : ∀ (i : ℕ) (O' : List Bool), Runs spec (C .k1 [] (List.replicate i true) [] O' [])
      (C .fl [] [] [] ((tk i).reverse ++ O') []) (i + 1) := by
    intro i; induction i with
    | zero => intro O'; apply Runs.single; simp [step, popS, spec, P, tk, TF]; try (funext i; fin_cases i <;> rfl)
    | succ i ih =>
      intro O'
      have h1 : Runs spec (C .k1 [] (List.replicate (i + 1) true) [] O' [])
          (C .k1 [] (List.replicate i true) [] (TT ++ O') []) 1 := by
        apply Runs.single; simp [step, popS, spec, P, List.replicate_succ, TT]; try (funext i; fin_cases i <;> rfl)
      have h2 := ih (TT ++ O')
      rw [← List.append_assoc, ← tk_succ_rev] at h2
      exact (h1.trans h2).cast (by omega)
  have := (h1.trans h2).trans (k1 j _)
  simpa [lits, List.reverse_append, List.append_assoc] using this.cast (by omega)

theorem fl_run : ∀ (O out : List Bool),
    Runs spec (C .fl [] [] [] O out) (.done ![[], [], [], [], O.reverse ++ out]) (O.length + 1)
  | [], out => by apply Runs.single; simp [step, popS, spec]
  | b :: O, out => by
    have h1 : Runs spec (C .fl [] [] [] (b :: O) out) (C .fl [] [] [] O (b :: out)) 1 := by
      apply Runs.single; simp [step, popS, spec, P]; try (funext i; fin_cases i <;> rfl)
    have e : (b :: O).reverse ++ out = O.reverse ++ b :: out := by simp
    rw [e]
    exact (h1.trans (fl_run O (b :: out))).cast (by simp; omega)

/-! ## The function and the run on frozen words -/

/-- Arcs as pairs of naturals. -/
def arcsN (G : Digraph) : List (ℕ × ℕ) := G.arcs.map fun e => (e.1.val, e.2.val)

/-- The pair stream of a gap instance. -/
def streamD (I : GapInstance) : List Bool :=
  tk I.graph.n ++ arcsS (arcsN I.graph) ++ (lits [false] ++ tk I.k)

theorem bits_eq (I : GapInstance) :
    I.bits = nb I.k ++ (nb I.graph.n ++ ((List.range I.graph.n).flatMap nb ++
      (nb I.graph.arcs.length ++ arcsB (arcsN I.graph)))) := by
  have ha : ∀ L : List (Fin I.graph.n × Fin I.graph.n),
      (L.flatMap (fun e => [e.1.val, e.2.val])).flatMap natBits =
        L.flatMap (fun a => natBits a.1.val ++ natBits a.2.val) := by
    intro L; induction L with
    | nil => rfl
    | cons a L ih => simp [List.flatMap_cons, List.flatMap_append, ih]
  rw [show (nb : ℕ → List Bool) = natBits from rfl]
  simp [GapInstance.bits, Digraph.bits, arcsB, arcsN, List.flatMap_append, List.flatMap_map,
    List.append_assoc, ha, nb]

theorem stream_len_arcs : ∀ L : List (ℕ × ℕ), (arcsS L).length ≤ 3 * (arcsB L).length
  | [] => by simp [arcsS, arcsB]
  | e :: L => by
    have := stream_len_arcs L
    simp [arcsS, arcsB, arcS, lits, tk, nb, natBits] at this ⊢
    have h1 : (tk e.1).length = 2 * e.1 + 2 := by
      induction e.1 with
      | zero => simp [tk]
      | succ x ih => simp [tk, ih]; omega
    have h2 : (tk e.2).length = 2 * e.2 + 2 := by
      induction e.2 with
      | zero => simp [tk]
      | succ x ih => simp [tk, ih]; omega
    omega

theorem tk_length (x : ℕ) : (tk x).length = 2 * x + 2 := by
  induction x with
  | zero => simp [tk]
  | succ x ih => simp [tk, ih]; omega

theorem run_all (I : GapInstance) : ∃ t ≤ 20 * I.bits.length + 20,
    Runs spec (.run .k0 (Function.update (fun _ => []) 0 I.bits))
      (.done (Function.update (fun _ => []) 4 (streamD I))) t := by
  rw [StackMachines.upd5, StackMachines.upd5']
  set n := I.graph.n; set k := I.k; set m := I.graph.arcs.length
  set A := arcsN I.graph
  have hb := bits_eq I
  have r1 := k_loop [] [] k (nb n ++ ((List.range n).flatMap nb ++ (nb m ++ arcsB A))) []
  have r2 := n_loop (List.replicate k true) n ((List.range n).flatMap nb ++ (nb m ++ arcsB A)) [] []
  obtain ⟨t3, ht3, r3⟩ := skip_loop (List.replicate k true) ((tk n).reverse ++ [])
    (List.range n) (nb m ++ arcsB A)
  have r4 := m_loop (List.replicate k true) ((tk n).reverse ++ []) m (arcsB A)
  have r5 := arcs_run (List.replicate k true) A ((tk n).reverse ++ [])
  have r6 := end_run k ((arcsS A).reverse ++ ((tk n).reverse ++ []))
  have r7 := fl_run ((lits [false] ++ tk k).reverse ++ ((arcsS A).reverse ++ ((tk n).reverse ++ []))) []
  simp only [List.length_range, List.append_nil] at r1 r2 r3 r4 r5 r6 r7
  simp only [nb, natBits, List.append_assoc, List.singleton_append] at r1 r2 r3 r4 hb
  have hall := ((((((r1.trans r2).trans r3).trans r4).trans r5).trans r6).trans r7)
  have hs : ((lits [false] ++ tk k).reverse ++ ((arcsS A).reverse ++ (tk n).reverse)).reverse = streamD I := by
    simp [streamD, List.reverse_append, List.append_assoc, n, k, A]
  rw [hs] at hall
  refine ⟨k + 1 + (n + 1) + t3 + (m + 1) + (arcsB A).length + (k + 3) +
      (((lits [false] ++ tk k).reverse ++ ((arcsS A).reverse ++ (tk n).reverse)).length + 1), ?_,
      by rw [hb]; exact hall⟩
  have hsa := stream_len_arcs A
  have hnb : ∀ x, (nb x).length = x + 1 := fun x => by simp [nb, natBits]
  have hL : I.bits.length = (k + 1) + ((n + 1) + (((List.range n).flatMap nb).length + ((m + 1) +
      (arcsB A).length))) := by
    simp only [n, k, m, A]
    rw [bits_eq]; simp only [List.length_append, hnb]
  have hlen : ((lits [false] ++ tk k).reverse ++ ((arcsS A).reverse ++ (tk n).reverse)).length =
      2 + (2 * k + 2) + (arcsS A).length + (2 * n + 2) := by
    simp [tk_length, lits]; omega
  rw [hlen, hL]
  omega

/-- **The converter's first stage is a polynomial-time TM2 computation** on frozen gap-instance words. -/
noncomputable def comp : Turing.TM2ComputableInPolyTime GapInstance.bits (id : List Bool → List Bool) streamD :=
  UGA.computableT GapInstance.bits (id : List Bool → List Bool) streamD spec .k0 0 4
    (Polynomial.C 20 * Polynomial.X + Polynomial.C 20) fun I => by
    obtain ⟨t, ht, h⟩ := run_all I
    exact ⟨t, by simpa using ht, h⟩

theorem comp_fin : ∀ k, Finite (comp.tm.Γ k) := fun _ => by change Finite Bool; infer_instance

end DFVSA

#print axioms DFVSA.comp
