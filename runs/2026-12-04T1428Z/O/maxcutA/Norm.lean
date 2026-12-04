import Closure.MaxCutAIface
import Closure.MaxCutANormMachine
import Closure.MaxCutBConv

/-!
# O155 reader A: the answer normalizer `MaxCutA.norm : MaxCutA.NormA`

`MaxCutANorm.outF` (`NormMachine.lean`, time `12 |w| + 81` on every word) sends
`enc (encList encBool l) ++ [false, false] ++ G.bits` to `enc (List.ofFn fun v : Fin n => l.getD v false) ++
[false, false] ++ G.bits`; proved here by following the run phase by phase (Horner arithmetic from
`MaxCutBConv.horner_bits`, `hcost_le`).
-/

open StackMachine OAI OAI.OptimalMaxCut MaxCutGames.BinaryEncoding

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MaxCutANorm

def Reach (c c' : Cfg (Fin 10) NQ) : Prop := ∃ t, Runs spec c c' t

theorem Reach.trans {a b c : Cfg (Fin 10) NQ} (h1 : Reach a b) (h2 : Reach b c) : Reach a c := by
  obtain ⟨t1, h1⟩ := h1; obtain ⟨t2, h2⟩ := h2; exact ⟨_, h1.trans h2⟩

theorem Reach.refl (a : Cfg (Fin 10) NQ) : Reach a a := ⟨0, Runs.refl _ _⟩

theorem Reach.single {a b : Cfg (Fin 10) NQ} (h : step spec a = some b) : Reach a b := ⟨1, Runs.single h⟩

macro "cs" : tactic => `(tactic| (
  apply Reach.single
  simp [step, popS, spec, P, P2, P0, nextDr, List.replicate_succ]
  try (funext k; fin_cases k <;> simp [P, P2, P0])))

abbrev rep (v : ℕ) : List Bool := List.replicate v true

/-! ## Phase 1: the pair code and reader A's list -/

theorem ph_l (rest s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) : ∀ (l s1 : List Bool),
    Reach (.run (.pP false) ![l.flatMap (fun a => [true, true, true, a]) ++ rest, s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (.run (.pP false) ![rest, l.reverse ++ s1, s2, s3, s4, s5, s6, s7, s8, s9])
  | [], s1 => by simpa using Reach.refl _
  | a :: l, s1 => by
    refine Reach.trans (b := .run (.pP false) ![l.flatMap (fun a => [true, true, true, a]) ++ rest, a :: s1, s2,
      s3, s4, s5, s6, s7, s8, s9]) ?_ ?_
    · simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc]
      refine Reach.trans (b := .run (.pV false) ![true :: true :: a :: (l.flatMap (fun a => [true, true, true, a]) ++ rest), s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
      refine Reach.trans (b := .run (.pP true) ![true :: a :: (l.flatMap (fun a => [true, true, true, a]) ++ rest), s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
      refine Reach.trans (b := .run (.pV true) ![a :: (l.flatMap (fun a => [true, true, true, a]) ++ rest), s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
      cs
    · simpa using ph_l rest s2 s3 s4 s5 s6 s7 s8 s9 l (a :: s1)

theorem ph_sep (rest s1 s2 s3 s4 s5 s6 s7 s8 s9 : List Bool) :
    Reach (.run (.pP false) ![true :: false :: false :: false :: rest, s1, s2, s3, s4, s5, s6, s7, s8, s9])
      (.run .gA ![rest, s1, s2, s3, s4, s5, s6, s7, s8, s9]) := by
  refine Reach.trans (b := .run (.pV false) ![false :: false :: false :: rest, s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
  refine Reach.trans (b := .run (.pP false) ![false :: false :: rest, s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
  refine Reach.trans (b := .run .pS ![false :: rest, s1, s2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
  cs

/-! ## Phase 2: copy `G.bits`, reading `n` and counting the table -/

theorem ph_n : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 x s8 s9 : List Bool),
    Reach (.run .gA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, x, s8, s9])
      (.run .qA ![s0, s1, s2, bs.reverse ++ s3, s4, s5, s6, (frame bs).reverse ++ x, s8, s9])
  | [], s0, s1, s2, s3, s4, s5, s6, x, s8, s9 => by simp only [frame]; cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, x, s8, s9 => by
    refine Reach.trans (b := .run .gA ![frame bs ++ s0, s1, s2, b :: s3, s4, s5, s6, b :: true :: x, s8, s9]) ?_ ?_
    · simp only [frame, List.cons_append]
      exact Reach.trans (b := .run .gB ![b :: (frame bs ++ s0), s1, s2, s3, s4, s5, s6, true :: x, s8, s9])
        (by cs) (by cs)
    · refine (ph_n bs s0 s1 s2 (b :: s3) s4 s5 s6 (b :: true :: x) s8 s9).trans ?_
      simp [frame]; exact Reach.refl _

theorem ph_q : ∀ (bs : List Bool) (s0 s1 s2 s3 s4 s5 s6 x s8 s9 : List Bool),
    Reach (.run .qA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, x, s8, s9])
      (.run .tb ![s0, s1, s2, s3, s4, s5, s6, (frame bs).reverse ++ x, s8, s9])
  | [], s0, s1, s2, s3, s4, s5, s6, x, s8, s9 => by simp only [frame]; cs
  | b :: bs, s0, s1, s2, s3, s4, s5, s6, x, s8, s9 => by
    refine Reach.trans (b := .run .qA ![frame bs ++ s0, s1, s2, s3, s4, s5, s6, b :: true :: x, s8, s9]) ?_ ?_
    · simp only [frame, List.cons_append]
      exact Reach.trans (b := .run .qB ![b :: (frame bs ++ s0), s1, s2, s3, s4, s5, s6, true :: x, s8, s9])
        (by cs) (by cs)
    · refine (ph_q bs s0 s1 s2 s3 s4 s5 s6 (b :: true :: x) s8 s9).trans ?_
      simp [frame]; exact Reach.refl _

theorem ph_tb (s1 s2 s3 s4 s5 s8 s9 : List Bool) : ∀ (t : List Bool) (k : ℕ) (x : List Bool),
    Reach (.run .tb ![t, s1, s2, s3, s4, s5, rep k, x, s8, s9])
      (.run .hR ![[], s1, s2, s3, s4, s5, rep (k + t.length), t.reverse ++ x, s8, s9])
  | [], k, x => by cs
  | b :: t, k, x => by
    refine Reach.trans (b := .run .tb ![t, s1, s2, s3, s4, s5, rep (k + 1), b :: x, s8, s9]) (by cs) ?_
    refine (ph_tb s1 s2 s3 s4 s5 s8 s9 t (k + 1) (b :: x)).trans ?_
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    rw [show k + 1 + t.length = k + (t.length + 1) by omega]; exact Reach.refl _

/-! ## Phase 3: Horner's rule, paid by the budget -/

open MaxCutBConv in
theorem ph_db (d : Bool) (s0 s1 s2 s3 s7 s8 s9 : List Bool) : ∀ (a b e : ℕ),
    Reach (.run (.db d) ![s0, s1, s2, s3, rep a, rep b, rep (2 * a + e), s7, s8, s9])
      (.run (.ad d) ![s0, s1, s2, s3, [], rep (b + 2 * a), rep e, s7, s8, s9])
  | 0, b, e => by simp; cs
  | a + 1, b, e => by
    refine Reach.trans (b := .run (.db d) ![s0, s1, s2, s3, rep a, rep (b + 2), rep (2 * a + e), s7, s8, s9]) ?_ ?_
    · rw [show 2 * (a + 1) + e = (2 * a + e) + 1 + 1 by ring]
      refine Reach.trans (b := .run (.p1 d) ![s0, s1, s2, s3, rep a, rep b, rep (2 * a + e + 1 + 1), s7, s8, s9]) (by cs) ?_
      refine Reach.trans (b := .run (.p2 d) ![s0, s1, s2, s3, rep a, rep (b + 1), rep (2 * a + e + 1), s7, s8, s9]) (by cs) ?_
      cs
    · rw [show b + 2 * (a + 1) = b + 2 + 2 * a by ring]; exact ph_db d s0 s1 s2 s3 s7 s8 s9 a (b + 2) e

theorem ph_cb (s0 s1 s2 s3 s6 s7 s8 s9 : List Bool) : ∀ (a b : ℕ),
    Reach (.run .cb ![s0, s1, s2, s3, rep a, rep b, s6, s7, s8, s9])
      (.run .hR ![s0, s1, s2, s3, rep (a + b), [], s6, s7, s8, s9])
  | a, 0 => by cs
  | a, b + 1 => by
    refine Reach.trans (b := .run .cb ![s0, s1, s2, s3, rep (a + 1), rep b, s6, s7, s8, s9]) (by cs) ?_
    rw [show a + (b + 1) = a + 1 + b by omega]; exact ph_cb s0 s1 s2 s3 s6 s7 s8 s9 (a + 1) b

open MaxCutBConv in
theorem ph_h (s0 s1 s2 s7 s8 s9 : List Bool) : ∀ (ds : List Bool) (v e : ℕ),
    Reach (.run .hR ![s0, s1, s2, ds, rep v, [], rep (hcost v ds + e), s7, s8, s9])
      (.run .hR ![s0, s1, s2, [], rep (horner v ds), [], rep e, s7, s8, s9])
  | [], v, e => by simp [hcost, horner]; exact Reach.refl _
  | d :: ds, v, e => by
    simp only [hcost, horner]
    refine Reach.trans (b := .run (.db d) ![s0, s1, s2, ds, rep v, [], rep (2 * v + (d.toNat + hcost (2 * v + d.toNat) ds + e)), s7, s8, s9])
      (by rw [show 2 * v + d.toNat + hcost (2 * v + d.toNat) ds + e = 2 * v + (d.toNat + hcost (2 * v + d.toNat) ds + e) by ring]; cs) ?_
    refine (ph_db d s0 s1 s2 ds s7 s8 s9 v 0 _).trans ?_
    cases d with
    | false =>
      refine Reach.trans (b := .run .cb ![s0, s1, s2, ds, [], rep (2 * v), rep (hcost (2 * v) ds + e), s7, s8, s9])
        (by simp; cs) ?_
      refine (ph_cb s0 s1 s2 ds _ s7 s8 s9 0 (2 * v)).trans ?_
      simpa using ph_h s0 s1 s2 s7 s8 s9 ds (2 * v) e
    | true =>
      refine Reach.trans (b := .run .cb ![s0, s1, s2, ds, [], rep (2 * v + 1), rep (hcost (2 * v + 1) ds + e), s7, s8, s9])
        (by rw [show Bool.toNat true + hcost (2 * v + Bool.toNat true) ds + e = (hcost (2 * v + 1) ds + e) + 1 by simp; omega]; cs) ?_
      refine (ph_cb s0 s1 s2 ds _ s7 s8 s9 0 (2 * v + 1)).trans ?_
      simpa using ph_h s0 s1 s2 s7 s8 s9 ds (2 * v + 1) e

/-! ## Phases 4–5: reverse the list, one sign per tick, output -/

theorem ph_rv (s0 s3 s4 s5 s6 s7 s8 s9 : List Bool) : ∀ (L L2 : List Bool),
    Reach (.run .rv ![s0, L, L2, s3, s4, s5, s6, s7, s8, s9])
      (.run .sg ![s0, [], L.reverse ++ L2, s3, s4, s5, s6, s7, s8, s9])
  | [], L2 => by cs
  | c :: L, L2 => by
    refine Reach.trans (b := .run .rv ![s0, L, c :: L2, s3, s4, s5, s6, s7, s8, s9]) (by cs) ?_
    simpa using ph_rv s0 s3 s4 s5 s6 s7 s8 s9 L (c :: L2)

/-- The signs read off `m` for `k` vertices. -/
def sigs : List Bool → ℕ → List Bool
  | _, 0 => []
  | m, k + 1 => m.headD false :: sigs m.tail k

theorem ph_sg (s0 s1 s3 s5 s6 s7 s9 : List Bool) : ∀ (k : ℕ) (m y : List Bool),
    Reach (.run .sg ![s0, s1, m, s3, rep k, s5, s6, s7, y, s9])
      (.run .ox ![s0, s1, m.drop k, s3, [], s5, s6, s7, (sigs m k).reverse ++ y, s9])
  | 0, m, y => by simp [sigs]; cs
  | k + 1, [], y => by
    refine Reach.trans (b := .run .sl ![s0, s1, [], s3, rep k, s5, s6, s7, y, s9]) (by cs) ?_
    refine Reach.trans (b := .run .sg ![s0, s1, [], s3, rep k, s5, s6, s7, false :: y, s9]) (by cs) ?_
    refine (ph_sg s0 s1 s3 s5 s6 s7 s9 k [] (false :: y)).trans ?_
    simp [sigs]; exact Reach.refl _
  | k + 1, c :: m, y => by
    refine Reach.trans (b := .run .sl ![s0, s1, c :: m, s3, rep k, s5, s6, s7, y, s9]) (by cs) ?_
    refine Reach.trans (b := .run .sg ![s0, s1, m, s3, rep k, s5, s6, s7, c :: y, s9]) (by cs) ?_
    refine (ph_sg s0 s1 s3 s5 s6 s7 s9 k m (c :: y)).trans ?_
    simp [sigs]; exact Reach.refl _

theorem ph_ox (s0 s1 s2 s3 s4 s5 s6 s8 : List Bool) : ∀ (x o : List Bool),
    Reach (.run .ox ![s0, s1, s2, s3, s4, s5, s6, x, s8, o])
      (.run .ff ![s0, s1, s2, s3, s4, s5, s6, [], s8, x.reverse ++ o])
  | [], o => by cs
  | b :: x, o => by
    refine Reach.trans (b := .run .ox ![s0, s1, s2, s3, s4, s5, s6, x, s8, b :: o]) (by cs) ?_
    simpa using ph_ox s0 s1 s2 s3 s4 s5 s6 s8 x (b :: o)

theorem ph_oy (s0 s1 s2 s3 s4 s5 s6 s7 : List Bool) : ∀ (y o : List Bool),
    Reach (.run .oy ![s0, s1, s2, s3, s4, s5, s6, s7, y, o])
      (.run (.dr 0) ![s0, s1, s2, s3, s4, s5, s6, s7, [], TM2Keep.enc y.reverse ++ o])
  | [], o => by simp [TM2Keep.enc]; cs
  | c :: y, o => by
    refine Reach.trans (b := .run .oy ![s0, s1, s2, s3, s4, s5, s6, s7, y, true :: c :: o]) (by cs) ?_
    refine (ph_oy s0 s1 s2 s3 s4 s5 s6 s7 y (true :: c :: o)).trans ?_
    simp [TM2Keep.enc]; exact Reach.refl _

/-! ## Drain -/

theorem dr_pop (j : Fin 9) : ∀ (l : List Bool) (S : Fin 10 → List Bool), S ⟨j.val, by omega⟩ = l →
    Reach (.run (.dr j) S) (.run (.dr j) (Function.update S ⟨j.val, by omega⟩ []))
  | [], S, h => by
    have : Function.update S ⟨j.val, by omega⟩ [] = S := by
      funext k; by_cases hk : k = ⟨j.val, by omega⟩
      · subst hk; simp [h]
      · simp [Function.update_of_ne hk]
    rw [this]; exact Reach.refl _
  | b :: l, S, h => by
    refine Reach.trans (b := .run (.dr j) (Function.update S ⟨j.val, by omega⟩ l)) ?_ ?_
    · apply Reach.single
      simp only [step, popS, spec, h, List.head?_cons, List.tail_cons, Option.some.injEq, Cfg.run.injEq]
      constructor <;> (try trivial) <;> (funext k; simp [P0])
    · have := dr_pop j l (Function.update S ⟨j.val, by omega⟩ l) (by simp)
      simpa using this

theorem drain_from : ∀ (r : ℕ) (j : ℕ) (hj : j < 9), j + r = 8 → ∀ S : Fin 10 → List Bool,
    (∀ k : Fin 10, k.val < j → S k = []) →
    Reach (.run (.dr ⟨j, hj⟩) S) (.done (Function.update (fun _ => []) 9 (S 9)))
  | r, j, hj, hr, S, hS => by
    refine Reach.trans (dr_pop ⟨j, hj⟩ _ S rfl) ?_
    have hS' : ∀ k : Fin 10, k.val < j + 1 → Function.update S ⟨j, by omega⟩ [] k = [] := by
      intro k hk
      by_cases hk' : k.val = j
      · rw [show k = ⟨j, by omega⟩ from Fin.ext hk']; simp
      · rw [Function.update_of_ne (fun e => hk' (by rw [e]))]; exact hS k (by omega)
    have h9 : Function.update S ⟨j, by omega⟩ [] 9 = S 9 :=
      Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp at this; omega) _ _
    by_cases h : j + 1 < 9
    · refine Reach.trans (b := .run (.dr ⟨j + 1, h⟩) (Function.update S ⟨j, by omega⟩ [])) ?_ ?_
      · apply Reach.single
        simp [step, popS, spec, nextDr, h]
        try (funext k; simp [P0])
      · have := drain_from (r - 1) (j + 1) h (by omega) _ hS'
        rwa [h9] at this
    · apply Reach.single
      simp only [step, popS, spec]
      simp [nextDr, h]
      funext k
      by_cases hk : k = 9
      · subst hk; simp [h9]
      · rw [Function.update_of_ne hk]
        exact hS' k (by have := k.isLt; have : k.val ≠ 9 := fun e => hk (Fin.ext e); omega)


/-! ## The whole run on a valid input -/

theorem sigs_eq : ∀ (n : ℕ) (l : List Bool), sigs l n = List.ofFn (fun v : Fin n => l.getD v.val false)
  | 0, l => by simp [sigs]
  | n + 1, l => by
    rw [sigs, List.ofFn_succ, sigs_eq n l.tail]
    cases l with
    | nil => simp
    | cons a l => simp

theorem input_eq (l rest : List Bool) :
    TM2Keep.enc (ReaderA.encList ReaderA.encBool l) ++ [false, false] ++ rest =
      l.flatMap (fun a => [true, true, true, a]) ++ (true :: false :: false :: false :: rest) := by
  induction l with
  | nil => simp [TM2Keep.enc, ReaderA.encList, ReaderA.encBool]
  | cons a l ih =>
    simp only [TM2Keep.enc, ReaderA.encList, ReaderA.encBool, List.flatMap_cons, List.cons_append,
      List.nil_append, List.append_assoc] at ih ⊢
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, List.append_assoc] at ih ⊢
    rw [ih]

set_option maxHeartbeats 2000000 in
theorem run_valid (G : ScaledGraph) (l : List Bool) :
    Reach (init (TM2Keep.enc (ReaderA.encList ReaderA.encBool l) ++ [false, false] ++ G.bits))
      (.done (Function.update (fun _ => []) 9 (TM2Keep.enc (List.ofFn (fun v : Fin G.graph.vertices =>
        l.getD v.val false)) ++ [false, false] ++ G.bits))) := by
  set n := G.graph.vertices with hn
  set tab := (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => G.graph.adj u v)) with htab
  have hlen : tab.length = n * n := by simp [tab]
  have hbits : G.bits = frame n.bits ++ (frame G.scale.bits ++ tab) := by
    simp only [ScaledGraph.bits, nameBits, List.append_assoc]; rfl
  have e0 : init (TM2Keep.enc (ReaderA.encList ReaderA.encBool l) ++ [false, false] ++ G.bits) =
      .run (.pP false) ![l.flatMap (fun a => [true, true, true, a]) ++ (true :: false :: false :: false :: G.bits),
        [], [], [], [], [], [], [], [], []] := by
    rw [input_eq]; simp only [init]
    congr 1; funext k; fin_cases k <;> rfl
  rw [e0]
  have h1 := ph_l (true :: false :: false :: false :: G.bits) [] [] [] [] [] [] [] [] l []
  have h2 := ph_sep G.bits (l.reverse ++ []) [] [] [] [] [] [] [] []
  have h3 := ph_n n.bits (frame G.scale.bits ++ tab) (l.reverse ++ []) [] [] [] [] [] [] [] []
  rw [← hbits] at h3
  have h4 := ph_q G.scale.bits tab (l.reverse ++ []) [] (n.bits.reverse ++ []) [] [] []
    ((frame n.bits).reverse ++ []) [] []
  have h5 := ph_tb (l.reverse ++ []) [] (n.bits.reverse ++ []) [] [] [] [] tab 0
    ((frame G.scale.bits).reverse ++ ((frame n.bits).reverse ++ []))
  set X := tab.reverse ++ ((frame G.scale.bits).reverse ++ ((frame n.bits).reverse ++ [])) with hX
  have hXr : X.reverse = G.bits := by rw [hX, hbits]; simp
  set c := MaxCutBConv.hcost 0 n.bits.reverse with hc
  have hcl : c ≤ tab.length := by rw [hlen, hc]; exact MaxCutBConv.hcost_le n
  have h6 := ph_h [] (l.reverse ++ []) [] X [] [] n.bits.reverse 0 (tab.length - c)
  rw [(MaxCutBConv.horner_bits n).1, ← hc, show c + (tab.length - c) = 0 + tab.length by omega] at h6
  have h7 : Reach (.run .hR ![[], l.reverse ++ [], [], [], rep n, [], rep (tab.length - c), X, [], []])
      (.run .rv ![[], l.reverse ++ [], [], [], rep n, [], rep (tab.length - c), X, [], []]) := by cs
  have h8 := ph_rv [] [] (rep n) [] (rep (tab.length - c)) X [] [] (l.reverse ++ []) []
  have h9 := ph_sg [] [] [] [] (rep (tab.length - c)) X [] n ((l.reverse ++ []).reverse ++ []) []
  have h10 := ph_ox [] [] (((l.reverse ++ []).reverse ++ []).drop n) [] [] [] (rep (tab.length - c))
    ((sigs ((l.reverse ++ []).reverse ++ []) n).reverse ++ []) X []
  have h11 : Reach (.run .ff ![[], [], (((l.reverse ++ []).reverse ++ []).drop n), [], [], [], rep (tab.length - c), [],
        (sigs ((l.reverse ++ []).reverse ++ []) n).reverse ++ [], X.reverse ++ []])
      (.run .oy ![[], [], (((l.reverse ++ []).reverse ++ []).drop n), [], [], [], rep (tab.length - c), [],
        (sigs ((l.reverse ++ []).reverse ++ []) n).reverse ++ [], false :: false :: (X.reverse ++ [])]) := by cs
  have h12 := ph_oy [] [] (((l.reverse ++ []).reverse ++ []).drop n) [] [] [] (rep (tab.length - c)) []
    ((sigs ((l.reverse ++ []).reverse ++ []) n).reverse ++ []) (false :: false :: (X.reverse ++ []))
  have h13 := drain_from 8 0 (by norm_num) (by norm_num)
    ![[], [], (((l.reverse ++ []).reverse ++ []).drop n), [], [], [], rep (tab.length - c), [], [],
      TM2Keep.enc ((sigs ((l.reverse ++ []).reverse ++ []) n).reverse ++ []).reverse ++
        false :: false :: (X.reverse ++ [])] (fun k hk => by simp at hk)
  have hall := h1.trans (h2.trans (h3.trans (h4.trans ((by simpa using h5 : Reach _ _).trans
    ((by simpa using h6 : Reach _ _).trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans
      (h12.trans h13)))))))))))
  convert hall using 3
  simp [hXr, sigs_eq]

end MaxCutANorm

namespace MaxCutA

/-- **The normalizer**: reader A's answer, in front of the kept frozen encoding, to the sign vector of length `n`
that `sideSet` reads off it, by a polynomial-time TM2 machine (time `12 |w| + 81` on every word). -/
noncomputable def norm : NormA where
  F := MaxCutANorm.outF
  spec G l := by
    obtain ⟨t, h⟩ := MaxCutANorm.run_valid G l
    exact MaxCutANorm.outF_eq _ _ t h
  comp := MaxCutANorm.computable
  fin := MaxCutANorm.computable_finite

end MaxCutA

#print axioms MaxCutA.norm
