import Closure.UGCIn
import Closure.UGCConvMachine

/-!
# O155 reader C, Vertex Cover: reader A's graph word to a pair stream for reader C (run 2026-12-05T0228Z)

The converter for reader C's `reading_vc_gap` is `ubC 0 ∘ gS ∘ F_A`: run 2026-12-05T0028Z's `VCA.F` turns the frozen
`ExplicitGraph.bits` into reader A's `encSGraph` (header `frame n.bits`, then `true :: frame u.bits ++ frame v.bits`
per edge, then `false`); this file's stack machine turns reader A's word into the pair stream `gS G`:
`lits (tr n.bits)`, `tk |edges|` (one tick per edge marker), then `lits (tr u.bits ++ tr v.bits)` per edge, where
`tr l = 1^|l| 0 (reverse l)` is reader C's `encNum` of the number with little-endian digits `l`; reader C's counting
machine `UGC.ubCComp` then writes the edge count in `encNum`.

Stacks (`Fin 5`): 0 input, 1 output (reversed), 2 scratch (digits of the current number), 3 hold (the edge part,
reversed, while it is counted), 4 final output. Typed (`UGC.computableT`): only reader A's graph words matter.
-/

open StackMachine UGB

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VCC

/-- Reader C's code of a number from its little-endian digits. -/
def tr (l : List Bool) : List Bool := List.replicate l.length true ++ false :: l.reverse

theorem encNum_eq (k : ℕ) : ReaderC.encNum k = tr k.bits := by
  simp [ReaderC.encNum, tr, UGC.binDigits_eq]

/-- OpenAI's / reader A's `frame`. -/
def frm : List Bool → List Bool
  | [] => [false]
  | b :: bs => true :: b :: frm bs

theorem encNat_frm : ∀ l : List Bool, (l.flatMap fun b => [true, b]) ++ [false] = frm l
  | [] => rfl
  | b :: l => by simp [frm, ← encNat_frm l]

/-- Reader A's edge part. -/
def edW (E : List (ℕ × ℕ)) : List Bool := E.flatMap fun e => true :: (frm e.1.bits ++ frm e.2.bits)

theorem encSGraph_eq (G : ReaderA.SGraph) : ReaderA.encSGraph G = frm G.n.bits ++ edW G.edges ++ [false] := by
  simp [ReaderA.encSGraph, ReaderA.encList, ReaderA.encNat, encNat_frm, edW]

/-- The pair stream. -/
def gS (G : ReaderA.SGraph) : List Bool :=
  lits (tr G.n.bits) ++ tk G.edges.length ++ G.edges.flatMap (fun e => lits (tr e.1.bits ++ tr e.2.bits))

/-! ## The machine -/

inductive Sl | h | e1 | e2
  deriving DecidableEq

instance : Fintype Sl := ⟨{.h, .e1, .e2}, by intro x; cases x <;> simp⟩

inductive CQ | nA (s : Sl) | nB (s : Sl) | nR (s : Sl) | cM | cF (p : Bool) | cB (p : Bool) | mv | eM | fl
  deriving DecidableEq, Fintype

def nxt : Sl → CQ
  | .h => .cM
  | .e1 => .nA .e2
  | .e2 => .eM

@[simp] def nil5 : Fin 5 → List Bool := ![[], [], [], [], []]

@[simp] def cSpec : Spec (Fin 5) CQ where
  rd q := match q with
    | .nA _ => some 0
    | .nB _ => some 0
    | .nR _ => some 2
    | .cM => some 0
    | .cF _ => some 0
    | .cB _ => some 0
    | .mv => some 3
    | .eM => some 0
    | .fl => some 1
  δ q o := match q, o with
    | .nA s, some true => some (.nB s, nil5)
    | .nA s, some false => some (.nR s, ![[], [false, false], [], [], []])
    | .nA _, none => some (.fl, nil5)
    | .nB s, some b => some (.nA s, ![[], [true, false], [b], [], []])
    | .nB _, none => some (.fl, nil5)
    | .nR s, some b => some (.nR s, ![[], [b, false], [], [], []])
    | .nR s, none => some (nxt s, nil5)
    | .cM, some true => some (.cF true, ![[], [true, true], [], [true], []])
    | .cM, some false => some (.mv, ![[], [false, true], [], [], []])
    | .cM, none => some (.fl, nil5)
    | .cF p, some true => some (.cB p, ![[], [], [], [true], []])
    | .cF true, some false => some (.cF false, ![[], [], [], [false], []])
    | .cF false, some false => some (.cM, ![[], [], [], [false], []])
    | .cF _, none => some (.fl, nil5)
    | .cB p, some b => some (.cF p, ![[], [], [], [b], []])
    | .cB _, none => some (.fl, nil5)
    | .mv, some b => some (.mv, ![[b], [], [], [], []])
    | .mv, none => some (.eM, nil5)
    | .eM, some true => some (.nA .e1, nil5)
    | .eM, some false => some (.fl, nil5)
    | .eM, none => some (.fl, nil5)
    | .fl, some b => some (.fl, ![[], [], [], [], [b]])
    | .fl, none => none

/-! ## Loops -/

theorem rc {c c' c'' : Cfg (Fin 5) CQ} {t t' : ℕ} (h : Runs cSpec c c' t) (e1 : c' = c'') (e2 : t = t') :
    Runs cSpec c c'' t' := e1 ▸ e2 ▸ h

theorem n_loop (s : Sl) : ∀ (l r o sc h : List Bool),
    Runs cSpec (.run (.nA s) ![frm l ++ r, o, sc, h, []])
      (.run (.nR s) ![r, [false, false] ++ (List.replicate l.length [true, false]).flatten ++ o,
        l.reverse ++ sc, h, []]) (2 * l.length + 1)
  | [], r, o, sc, h => by simp [frm]; sm_step
  | b :: l, r, o, sc, h => by
    have h1 : Runs cSpec (.run (.nA s) ![frm (b :: l) ++ r, o, sc, h, []])
        (.run (.nB s) ![b :: (frm l ++ r), o, sc, h, []]) 1 := by simp [frm]; sm_step
    have h2 : Runs cSpec (.run (.nB s) ![b :: (frm l ++ r), o, sc, h, []])
        (.run (.nA s) ![frm l ++ r, [true, false] ++ o, b :: sc, h, []]) 1 := by sm_step
    refine rc ((h1.trans h2).trans (n_loop s l r ([true, false] ++ o) (b :: sc) h)) ?_ (by simp; omega)
    simp [List.replicate_succ', List.flatten_append]

theorem r_loop (s : Sl) : ∀ (x w o h : List Bool),
    Runs cSpec (.run (.nR s) ![w, o, x, h, []]) (.run (nxt s) ![w, (lits x).reverse ++ o, [], h, []])
      (x.length + 1)
  | [], w, o, h => by simp [lits]; sm_step
  | b :: x, w, o, h => by
    have h1 : Runs cSpec (.run (.nR s) ![w, o, b :: x, h, []]) (.run (.nR s) ![w, [b, false] ++ o, x, h, []]) 1 := by
      sm_step
    refine rc (h1.trans (r_loop s x w ([b, false] ++ o) h)) ?_ (by simp; omega)
    simp [lits]

theorem lits_tr_rev (l : List Bool) :
    (lits (tr l)).reverse = (lits l.reverse).reverse ++ [false, false] ++
      (List.replicate l.length [true, false]).flatten := by
  simp only [tr, lits, List.flatMap_append, List.flatMap_cons, List.reverse_append, List.flatMap_replicate,
    List.reverse_flatten, List.map_replicate, List.reverse_replicate]
  simp

/-- Transform one number: `frame l` to `lits (tr l)` on the output. -/
theorem num (s : Sl) (l r o h : List Bool) :
    Runs cSpec (.run (.nA s) ![frm l ++ r, o, [], h, []]) (.run (nxt s) ![r, (lits (tr l)).reverse ++ o, [], h, []])
      (3 * l.length + 2) := by
  have h1 := n_loop s l r o [] h
  rw [List.append_nil] at h1
  refine rc (h1.trans (r_loop s l.reverse r _ h)) ?_ (by simp; omega)
  simp [lits_tr_rev]

theorem frm_copy : ∀ (p : Bool) (l r o h : List Bool),
    Runs cSpec (.run (.cF p) ![frm l ++ r, o, [], h, []])
      (.run (if p then .cF false else .cM) ![r, o, [], (frm l).reverse ++ h, []]) (2 * l.length + 1)
  | p, [], r, o, h => by cases p <;> (simp [frm]; sm_step)
  | p, b :: l, r, o, h => by
    have h1 : Runs cSpec (.run (.cF p) ![frm (b :: l) ++ r, o, [], h, []])
        (.run (.cB p) ![b :: (frm l ++ r), o, [], true :: h, []]) 1 := by simp [frm]; sm_step
    have h2 : Runs cSpec (.run (.cB p) ![b :: (frm l ++ r), o, [], true :: h, []])
        (.run (.cF p) ![frm l ++ r, o, [], b :: true :: h, []]) 1 := by sm_step
    refine rc ((h1.trans h2).trans (frm_copy p l r o (b :: true :: h))) ?_ (by simp; omega)
    simp [frm]

theorem frm_len (l : List Bool) : (frm l).length = 2 * l.length + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [frm, ih]; omega

theorem cnt : ∀ (E : List (ℕ × ℕ)) (r o h : List Bool),
    Runs cSpec (.run .cM ![edW E ++ false :: r, o, [], h, []])
      (.run .mv ![r, [false, true] ++ (List.replicate E.length [true, true]).flatten ++ o, [],
        (edW E).reverse ++ h, []]) ((edW E).length + 1)
  | [], r, o, h => by simp [edW]; sm_step
  | e :: E, r, o, h => by
    have h1 : Runs cSpec (.run .cM ![edW (e :: E) ++ false :: r, o, [], h, []])
        (.run (.cF true) ![frm e.1.bits ++ (frm e.2.bits ++ (edW E ++ false :: r)), [true, true] ++ o, [],
          true :: h, []]) 1 := by simp [edW]; sm_step
    have h2 := frm_copy true e.1.bits (frm e.2.bits ++ (edW E ++ false :: r)) ([true, true] ++ o) (true :: h)
    have h3 := frm_copy false e.2.bits (edW E ++ false :: r) ([true, true] ++ o)
      ((frm e.1.bits).reverse ++ true :: h)
    simp only [if_true, Bool.false_eq_true, if_false] at h2 h3
    refine rc (((h1.trans h2).trans h3).trans (cnt E r ([true, true] ++ o)
      ((frm e.2.bits).reverse ++ ((frm e.1.bits).reverse ++ true :: h)))) ?_ (by simp [edW, frm_len]; omega)
    simp [List.replicate_succ', List.flatten_append, edW]

theorem mv_loop : ∀ (y w o : List Bool),
    Runs cSpec (.run .mv ![w, o, [], y, []]) (.run .eM ![y.reverse ++ w, o, [], [], []]) (y.length + 1)
  | [], w, o => by sm_step
  | b :: y, w, o => by
    have h1 : Runs cSpec (.run .mv ![w, o, [], b :: y, []]) (.run .mv ![b :: w, o, [], y, []]) 1 := by sm_step
    exact rc (h1.trans (mv_loop y (b :: w) o)) (by simp) (by simp; omega)

theorem edW_cons (e : ℕ × ℕ) (E : List (ℕ × ℕ)) :
    edW (e :: E) = true :: (frm e.1.bits ++ (frm e.2.bits ++ edW E)) := by simp [edW]

theorem edW_cons_len (e : ℕ × ℕ) (E : List (ℕ × ℕ)) :
    (edW (e :: E)).length = (edW E).length + 2 * e.1.bits.length + 2 * e.2.bits.length + 3 := by
  rw [edW_cons]; simp [frm_len]; omega

theorem edges : ∀ (E : List (ℕ × ℕ)) (o : List Bool), ∃ t ≤ 2 * (edW E).length + 1,
    Runs cSpec (.run .eM ![edW E, o, [], [], []])
      (.run .fl ![[], (E.flatMap (fun e => lits (tr e.1.bits ++ tr e.2.bits))).reverse ++ o, [], [], []]) t
  | [], o => ⟨1, by simp [edW], by simp [edW]; sm_step⟩
  | e :: E, o => by
    have h1 : Runs cSpec (.run .eM ![edW (e :: E), o, [], [], []])
        (.run (.nA .e1) ![frm e.1.bits ++ (frm e.2.bits ++ edW E), o, [], [], []]) 1 := by rw [edW_cons]; sm_step
    have h2 := num .e1 e.1.bits (frm e.2.bits ++ edW E) o []
    have h3 := num .e2 e.2.bits (edW E) ((lits (tr e.1.bits)).reverse ++ o) []
    simp only [nxt] at h2 h3
    obtain ⟨t, ht, hr⟩ := edges E ((lits (tr e.2.bits)).reverse ++ ((lits (tr e.1.bits)).reverse ++ o))
    refine ⟨_, ?_, rc (((h1.trans h2).trans h3).trans hr) ?_ rfl⟩
    · rw [edW_cons_len]; omega
    · simp [lits]

theorem fl_loop : ∀ (o z : List Bool),
    Runs cSpec (.run .fl ![[], o, [], [], z]) (.done ![[], [], [], [], o.reverse ++ z]) (o.length + 1)
  | [], z => by sm_step
  | b :: o, z => by
    have h1 : Runs cSpec (.run .fl ![[], b :: o, [], [], z]) (.run .fl ![[], o, [], [], b :: z]) 1 := by sm_step
    exact rc (h1.trans (fl_loop o (b :: z))) (by simp) (by simp; omega)

theorem lits_len (x : List Bool) : (lits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [lits] at *; omega

theorem tk_len (n : ℕ) : (tk n).length = 2 * n + 2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tk, ih]; omega

theorem edW_len_ge (E : List (ℕ × ℕ)) : E.length ≤ (edW E).length := by
  induction E with
  | nil => simp [edW]
  | cons e E ih => simp [edW] at *; omega

theorem out_len_le (E : List (ℕ × ℕ)) :
    (E.flatMap (fun e => lits (tr e.1.bits ++ tr e.2.bits))).length ≤ 2 * (edW E).length := by
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.flatMap_cons, List.length_append, lits_len, tr, List.length_cons, List.length_replicate,
      List.length_reverse] at *
    simp [edW, frm_len] at *
    omega

/-- **Full run** on reader A's graph word. -/
theorem run_all (G : ReaderA.SGraph) :
    ∃ t ≤ 20 * (ReaderA.encSGraph G).length + 20, Runs cSpec
      (.run (.nA .h) (Function.update (fun _ => []) 0 (ReaderA.encSGraph G)))
      (.done (Function.update (fun _ => []) 4 (gS G))) t := by
  rw [StackMachines.upd5, StackMachines.upd5', encSGraph_eq]
  have h1 := num .h G.n.bits (edW G.edges ++ [false]) [] []
  simp only [nxt, List.append_nil] at h1
  have h2 := cnt G.edges [] ((lits (tr G.n.bits)).reverse) []
  have h3 := mv_loop ((edW G.edges).reverse) [] ([false, true] ++
    (List.replicate G.edges.length [true, true]).flatten ++ (lits (tr G.n.bits)).reverse)
  simp only [List.reverse_reverse, List.append_nil] at h3
  obtain ⟨t4, ht4, hr4⟩ := edges G.edges ([false, true] ++
    (List.replicate G.edges.length [true, true]).flatten ++ (lits (tr G.n.bits)).reverse)
  set O := (G.edges.flatMap (fun e => lits (tr e.1.bits ++ tr e.2.bits))).reverse ++
    ([false, true] ++ (List.replicate G.edges.length [true, true]).flatten ++ (lits (tr G.n.bits)).reverse) with hO
  have h5 := fl_loop O []
  have htk : ∀ n : ℕ, (List.replicate n [true, true]).flatten.reverse ++ [true, false] = tk n := by
    have hf : ∀ n : ℕ, (List.replicate n [true, true]).flatten = List.replicate (2 * n) true := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih,
          show 2 * (n + 1) = (2 * n) + 1 + 1 by omega, List.replicate_succ, List.replicate_succ]; simp
    have ht : ∀ n : ℕ, tk n = List.replicate (2 * n) true ++ [true, false] := by
      intro n; induction n with
      | zero => rfl
      | succ n ih => rw [show 2 * (n + 1) = (2 * n) + 1 + 1 by omega, List.replicate_succ,
          List.replicate_succ]; simp [tk, ih]
    intro n; rw [hf, ht, List.reverse_replicate]
  have hOr : O.reverse ++ [] = gS G := by
    simp only [hO, gS, List.reverse_append, List.reverse_reverse, List.append_nil, List.append_assoc]
    rw [← htk]; simp
  rw [hOr] at h5
  rw [List.append_assoc]
  have hrun := (((h1.trans (by simpa [List.append_assoc] using h2)).trans h3).trans hr4).trans h5
  refine ⟨_, ?_, hrun⟩
  have e1 := out_len_le G.edges
  have e2 := edW_len_ge G.edges
  have e3 : O.length ≤ 2 * (edW G.edges).length + 2 + 2 * G.edges.length + 2 * (2 * G.n.bits.length + 1) := by
    have f1 : (List.replicate G.edges.length [true, true]).flatten.length = 2 * G.edges.length := by
      simp [List.length_flatten, List.map_replicate, List.sum_replicate]; ring
    have f2 : (lits (tr G.n.bits)).length = 2 * (2 * G.n.bits.length + 1) := by
      rw [lits_len]; simp [tr]; ring
    rw [hO]
    simp only [List.length_append, List.length_reverse, f1, f2, List.length_cons, List.length_nil]
    omega
  simp only [List.length_append, frm_len, List.length_cons, List.length_nil, List.length_reverse] at e3 ⊢
  omega

/-- **The generator is a polynomial-time TM2 computation** on reader A's graph words. -/
noncomputable def comp : Turing.TM2ComputableInPolyTime ReaderA.encSGraph (id : List Bool → List Bool) gS :=
  UGC.computableT ReaderA.encSGraph (id : List Bool → List Bool) gS cSpec (.nA .h) 0 4
    (Polynomial.C 20 * Polynomial.X + Polynomial.C 20) fun G => by
    obtain ⟨t, ht, hr⟩ := run_all G
    refine ⟨t, ?_, hr⟩
    simpa using ht

theorem comp_fin : ∀ k, Finite (comp.tm.Γ k) := fun _ => inferInstanceAs (Finite Bool)

end VCC

#print axioms VCC.comp
