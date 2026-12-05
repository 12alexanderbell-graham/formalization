import Closure.MUCMachine2

/-!
# O155 reader C, Min-UnCut converter: threshold, header, assembly, polynomial time (run 2026-12-05T0228Z)
-/

open StackMachine UGB MCB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

namespace MUC

/-! ## The threshold: `frame l` to `lits (tr l)` on the hold stack -/

theorem n_loop (s1 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (l r sc h : List Bool),
    RL (.run .nA ![frm l ++ r, s1, sc, s3, s4, s5, s6, s7, s8, h, s10, s11])
      (.run .nR ![r, s1, l.reverse ++ sc, s3, s4, s5, s6, s7, s8,
        [false, false] ++ (List.replicate l.length [true, false]).flatten ++ h, s10, s11]) (2 * l.length + 1)
  | [], r, sc, h => by simp only [frm]; cs
  | b :: l, r, sc, h => by
    have h1 : RL (.run .nA ![frm (b :: l) ++ r, s1, sc, s3, s4, s5, s6, s7, s8, h, s10, s11])
        (.run .nB ![b :: (frm l ++ r), s1, sc, s3, s4, s5, s6, s7, s8, h, s10, s11]) 1 := by simp only [frm]; cs
    have h2 : RL (.run .nB ![b :: (frm l ++ r), s1, sc, s3, s4, s5, s6, s7, s8, h, s10, s11])
        (.run .nA ![frm l ++ r, s1, b :: sc, s3, s4, s5, s6, s7, s8, [true, false] ++ h, s10, s11]) 1 := by cs
    refine RL.mono (((h1.trans h2).trans (n_loop s1 s3 s4 s5 s6 s7 s8 s10 s11 l r (b :: sc)
      ([true, false] ++ h))).cast ?_) (by simp; omega)
    simp [List.replicate_succ', List.flatten_append]

theorem r_loop (s1 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (x w h : List Bool),
    RL (.run .nR ![w, s1, x, s3, s4, s5, s6, s7, s8, h, s10, s11])
      (.run .hd ![w, s1, [], s3, s4, s5, s6, s7, s8, (lits x).reverse ++ h, s10, s11]) (x.length + 1)
  | [], w, h => by simp [lits]; cs
  | b :: x, w, h => by
    have h1 : RL (.run .nR ![w, s1, b :: x, s3, s4, s5, s6, s7, s8, h, s10, s11])
        (.run .nR ![w, s1, x, s3, s4, s5, s6, s7, s8, [b, false] ++ h, s10, s11]) 1 := by cs
    refine RL.mono ((h1.trans (r_loop s1 s3 s4 s5 s6 s7 s8 s10 s11 x w ([b, false] ++ h))).cast ?_) (by simp; omega)
    simp [lits]

theorem lits_tr_rev (l : List Bool) :
    (lits (tr l)).reverse = (lits l.reverse).reverse ++ [false, false] ++
      (List.replicate l.length [true, false]).flatten := by
  simp only [tr, lits, List.flatMap_append, List.flatMap_cons, List.reverse_append, List.flatMap_replicate,
    List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  simp

theorem q_num (s1 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) (l r h : List Bool) :
    RL (.run .nA ![frm l ++ r, s1, [], s3, s4, s5, s6, s7, s8, h, s10, s11])
      (.run .hd ![r, s1, [], s3, s4, s5, s6, s7, s8, (lits (tr l)).reverse ++ h, s10, s11]) (3 * l.length + 2) := by
  have h1 := n_loop s1 s3 s4 s5 s6 s7 s8 s10 s11 l r [] h
  rw [List.append_nil] at h1
  refine RL.mono ((h1.trans (r_loop s1 s3 s4 s5 s6 s7 s8 s10 s11 l.reverse r _)).cast ?_) (by simp; omega)
  simp [lits_tr_rev]

/-! ## Header, moves, drain, flush -/

theorem q_hd (s0 s1 s2 s3 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (a : ℕ) (o : List Bool),
    RL (.run .hd ![s0, s1, s2, s3, rep a, s5, s6, s7, s8, s9, o, s11])
      (.run .hd2 ![s0, s1, s2, s3, [], s5, s6, s7, s8, s9, (tk a).reverse ++ o, s11]) (a + 1)
  | 0, o => by simp only [tk]; cs
  | a + 1, o => by
    refine RL.mono ((RL.trans (b := .run .hd ![s0, s1, s2, s3, rep a, s5, s6, s7, s8, s9, true :: true :: o, s11])
      (by cs) (q_hd s0 s1 s2 s3 s5 s6 s7 s8 s9 s11 a (true :: true :: o))).cast ?_) (by omega)
    simp [tk_rev, List.replicate_succ', show 2 * (a + 1) = 2 * a + 1 + 1 by ring]

theorem q_hd2 (s0 s1 s2 s3 s4 s5 s6 s7 s9 s11 : List Bool) : ∀ (a : ℕ) (o : List Bool),
    RL (.run .hd2 ![s0, s1, s2, s3, s4, s5, s6, s7, rep a, s9, o, s11])
      (.run .mv1 ![s0, s1, s2, s3, s4, s5, s6, s7, [], s9, (tk a).reverse ++ o, s11]) (a + 1)
  | 0, o => by simp only [tk]; cs
  | a + 1, o => by
    refine RL.mono ((RL.trans (b := .run .hd2 ![s0, s1, s2, s3, s4, s5, s6, s7, rep a, s9, true :: true :: o, s11])
      (by cs) (q_hd2 s0 s1 s2 s3 s4 s5 s6 s7 s9 s11 a (true :: true :: o))).cast ?_) (by omega)
    simp [tk_rev, List.replicate_succ', show 2 * (a + 1) = 2 * a + 1 + 1 by ring]

theorem q_mv1 (s0 s1 s3 s4 s5 s6 s7 s8 s10 s11 : List Bool) : ∀ (x y : List Bool),
    RL (.run .mv1 ![s0, s1, y, s3, s4, s5, s6, s7, s8, x, s10, s11])
      (.run .mv2 ![s0, s1, x.reverse ++ y, s3, s4, s5, s6, s7, s8, [], s10, s11]) (x.length + 1)
  | [], y => by cs
  | b :: x, y => by
    refine RL.mono ((RL.trans (b := .run .mv1 ![s0, s1, b :: y, s3, s4, s5, s6, s7, s8, x, s10, s11])
      (by cs) (q_mv1 s0 s1 s3 s4 s5 s6 s7 s8 s10 s11 x (b :: y))).cast (by simp)) (by simp; omega)

theorem q_mv2 (s0 s1 s3 s4 s5 s6 s7 s8 s9 s11 : List Bool) : ∀ (x y : List Bool),
    RL (.run .mv2 ![s0, s1, x, s3, s4, s5, s6, s7, s8, s9, y, s11])
      (.run .dU ![s0, s1, [], s3, s4, s5, s6, s7, s8, s9, x.reverse ++ y, s11]) (x.length + 1)
  | [], y => by cs
  | b :: x, y => by
    refine RL.mono ((RL.trans (b := .run .mv2 ![s0, s1, x, s3, s4, s5, s6, s7, s8, s9, b :: y, s11])
      (by cs) (q_mv2 s0 s1 s3 s4 s5 s6 s7 s8 s9 s11 x (b :: y))).cast (by simp)) (by simp; omega)

theorem q_dU (s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 : List Bool) : ∀ a : ℕ,
    RL (.run .dU ![s0, s1, s2, s3, s4, s5, rep a, s7, s8, s9, s10, s11])
      (.run .fl ![s0, s1, s2, s3, s4, s5, [], s7, s8, s9, s10, s11]) (a + 1)
  | 0 => by cs
  | a + 1 => RL.mono ((RL.trans (b := .run .dU ![s0, s1, s2, s3, s4, s5, rep a, s7, s8, s9, s10, s11])
      (by cs) (q_dU s0 s1 s2 s3 s4 s5 s7 s8 s9 s10 s11 a))) (by omega)

theorem q_fl : ∀ (o u : List Bool),
    RL (.run .fl ![[], [], [], [], [], [], [], [], [], [], o, u])
      (.done (Function.update (fun _ => []) 11 (o.reverse ++ u))) (o.length + 1)
  | [], u => by
    apply RL.single
    simp [step, popS, spec]
    funext k; fin_cases k <;> simp
  | b :: o, u => by
    refine RL.mono ((RL.trans (b := .run .fl ![[], [], [], [], [], [], [], [], [], [], o, b :: u]) (by cs)
      (q_fl o (b :: u))).cast (by simp)) (by simp <;> omega)

end MUC
