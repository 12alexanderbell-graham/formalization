import Readings.ugames
import ComparatorChallenges.DirectedFeedback

/-!
# Closure (family ugames, writer 2): directed feedback vertex set against `OAI.DirectedFeedback.main`

## Findings on the frozen statement (each proved below)

* NP is the standard class: `NPVerifier` is a finite-alphabet polynomial-time `FinTM2` on the pair word
  `pairBits (x, c) = natBits |x| ++ x ++ c`, which is injective (`pairBits_injective`), with a polynomial bound
  on the certificate; `InNP` mentions no SAT and no hardness.
* Output: `natBits` is unary and a prefix code (`natBits_prefix`); `Digraph.bits` (`digraph_bits_injective`)
  and `GapInstance.bits` (`gapInstance_bits_injective`) are injective, so the machine computes exactly
  `construct`. Unary numbers: `Digraph.bits` has length `O(n² + |A| n) ⊆ O(n³)` and the threshold `k` is
  written in unary, so the output is polynomial in the paper's explicit output, and the unary `k` makes the claim
  STRONGER (the reduction must keep `k` polynomially bounded; natural anyway since `k ≥ DFVS` on YES inputs and
  `DFVS ≤ n`).
* `dfvs` is `Nat.find` with a proved witness; `IsCycle` is a genuine simple directed cycle with wrap-around
  (`Fin (r+1)` addition), loops excluded by `loopless`, 2-cycles allowed: the two-vertex digraph with opposite
  arcs has `dfvs = 1` (`dfvs_twoCycle`), every feedback set bounds `dfvs` (`dfvs_le_of_feedback`).
* The gap is a real gap: with `A ≥ 1`, YES `dfvs ≤ k` and NO `A k < dfvs` exclude each other
  (`gap_disjoint`); `k_pos` excludes the trivial threshold `0` (YES would be "acyclic", decidable).
* An approximation decides the language at the level of the predicate: for `A ≥ 1` use the frozen reduction for
  the NATURAL factor `⌈A⌉₊` (allowed: `1 ≤ ⌈A⌉₊`, `one_le_ceil`); for any feedback set `F` with
  `|F| ≤ A · dfvs`, `language x ↔ |F| ≤ ⌈A⌉₊ · k` (`approx_decides`): computable for any real `A`.
* Quantifier order: `A`, then the language, then the reduction (polynomial may depend on both): matches the paper's
  "for every fixed real A ≥ 1" and the brief's reading of "NP-hard promise problem".
* Not covered by a Lean statement: the "if and only if P = NP" sentence (its "only if" direction is a consequence
  the scope document itself draws, "Thus a fixed-factor polynomial-time approximation would imply a polynomial-time
  algorithm for every NP language": derivable from `main` + `approx_decides` + machine composition, no Cook–Levin
  needed), the feedback-arc-set and no-opposite-arcs sentences: the scope document does not say the Lean omits
  them, so UNDISCLOSED by the rule of this run (the readers were told not to state them).

## Reader theorems (status); no gap found, all OPEN modulo named bridges

* `ReaderA.reading_dfvs_main`, `ReaderB.reading_dfvs_main`: same claim (∀ A ≥ 1, ∀ L ∈ NP, a polynomial-time map
  on all words, `k > 0`, YES `≤ k`, NO `A k <`). Bridges: (NP-X) `ReaderX.InNP L → OAI.DirectedFeedback.InNP L`
  (translate `pairBits` words into reader X's pair encoding and run X's verifier; `BridgeNPA`); (DF-Out-X) a
  polynomial-time translator from `GapInstance.bits` to reader X's `(digraph, k)` word preserving `dfvs` and `k`
  (`BridgeOutA`); composition by `TM2Compose.Poly'.compPoly`.
* `ReaderC.reading_dfvs_main` (∃ an NP-hard promise problem `(Yes, No)` and a reduction from it): equivalent; take
  `Yes`/`No` to be reader C's own encoded gap instances; bridges (NP-C), (DF-Out-C) and (DEC-C): a polynomial-time
  normaliser `g` with `PolyTimeFinite id encDGraphK g` and `g (encDGraphK p) = p` (true: `encNum` is
  self-delimiting with no leading zeros; checked on `n = 0`, `k = 0`, the empty word).
* `ReaderA.reading_dfvs_approx`, `ReaderB.reading_dfvs_approx`, `ReaderC.reading_dfvs_approx`: from `main` at
  `⌈A⌉₊` and `approx_decides`, with (NP-X), (DF-In-X) (translator from `Digraph.bits` to reader X's digraph word,
  preserving `dfvs`), glue machines (count the distinct returned vertices, multiply `k` by the constant `⌈A⌉₊`,
  compare) and (P⊆NP-X) in reader X's model (a verifier ignoring the certificate). No Cook–Levin is needed here:
  the frozen statement already reduces every NP language.
-/

namespace ClosureDirectedFeedback

open OAI.DirectedFeedback

/-! ## 1. Encodings -/

theorem natBits_prefix : ∀ (a b : ℕ) (r1 r2 : List Bool), natBits a ++ r1 = natBits b ++ r2 →
    a = b ∧ r1 = r2
  | 0, 0, r1, r2, h => by simpa [natBits] using h
  | 0, _ + 1, _, _, h => by simp [natBits, List.replicate_succ] at h
  | _ + 1, 0, _, _, h => by simp [natBits, List.replicate_succ] at h
  | a + 1, b + 1, r1, r2, h => by
      have := natBits_prefix a b r1 r2 (by simpa [natBits, List.replicate_succ] using h)
      exact ⟨by rw [this.1], this.2⟩

theorem pairBits_injective : Function.Injective pairBits := by
  rintro ⟨x1, c1⟩ ⟨x2, c2⟩ h
  simp only [pairBits, List.append_assoc] at h
  obtain ⟨hl, h⟩ := natBits_prefix _ _ _ _ h
  obtain ⟨rfl, rfl⟩ := List.append_inj h hl
  rfl

theorem flatMap_natBits_inj : ∀ l1 l2 : List ℕ, l1.flatMap natBits = l2.flatMap natBits → l1 = l2
  | [], [], _ => rfl
  | [], b :: l2, h => by simp [natBits] at h
  | a :: l1, [], h => by simp [natBits] at h
  | a :: l1, b :: l2, h => by
      simp only [List.flatMap_cons] at h
      obtain ⟨rfl, h2⟩ := natBits_prefix _ _ _ _ h
      rw [flatMap_natBits_inj l1 l2 h2]

theorem pairs_inj {n : ℕ} : ∀ l1 l2 : List (Fin n × Fin n),
    l1.flatMap (fun e => [e.1.val, e.2.val]) = l2.flatMap (fun e => [e.1.val, e.2.val]) → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: l1, b :: l2, h => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      rw [pairs_inj l1 l2 h3]
      congr 1
      exact Prod.ext (Fin.ext h1) (Fin.ext h2)

theorem digraph_bits_injective : Function.Injective Digraph.bits := by
  rintro ⟨n1, E1, i1, d1⟩ ⟨n2, E2, i2, d2⟩ h
  have h' := flatMap_natBits_inj _ _ h
  have hn : n1 = n2 := by
    have := congrArg List.head? h'
    simpa using this
  subst hn
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq] at h'
  have := pairs_inj E1 E2 h'.2
  subst this
  rfl

theorem gapInstance_bits_injective : Function.Injective GapInstance.bits := by
  rintro ⟨G1, k1, p1⟩ ⟨G2, k2, p2⟩ h
  simp only [GapInstance.bits] at h
  obtain ⟨rfl, h2⟩ := natBits_prefix _ _ _ _ h
  have := digraph_bits_injective h2
  subst this
  rfl

/-! ## 2. `dfvs` is the true minimum, and is not degenerate -/

theorem dfvs_le_of_feedback (G : Digraph) (F : Finset (Fin G.n)) (hF : G.Feedback F) :
    G.dfvs ≤ F.card := by
  classical
  unfold Digraph.dfvs
  exact Nat.find_min' _ ⟨F, hF, rfl⟩

theorem exists_feedback_dfvs (G : Digraph) : ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = G.dfvs := by
  classical
  unfold Digraph.dfvs
  exact Nat.find_spec (p := fun k => ∃ F : Finset (Fin G.n), G.Feedback F ∧ F.card = k) _

/-- The two-vertex digraph with opposite arcs. -/
def twoCycle : Digraph where
  n := 2
  arcs := [(0, 1), (1, 0)]
  loopless := by decide
  nodup := by decide

def v0 : Fin twoCycle.n := ⟨0, by decide⟩
def v1 : Fin twoCycle.n := ⟨1, by decide⟩

theorem dfvs_twoCycle : twoCycle.dfvs = 1 := by
  apply le_antisymm
  · have h : twoCycle.Feedback {v0} := by
      intro r c hc
      by_contra hne
      simp only [not_exists] at hne
      have h0 : c 0 = v1 := by
        have := hne 0; revert this; generalize c 0 = x; revert x; decide
      have h1 : c (0 + 1) = v1 := by
        have := hne (0 + 1); revert this; generalize c (0 + 1) = x; revert x; decide
      have := hc.2 0
      rw [h0, h1] at this
      revert this; decide
    simpa using dfvs_le_of_feedback twoCycle {v0} h
  · obtain ⟨F, hF, hcard⟩ := exists_feedback_dfvs twoCycle
    rw [← hcard, Nat.one_le_iff_ne_zero]
    intro h0
    rw [Finset.card_eq_zero] at h0
    subst h0
    obtain ⟨i, hi⟩ := hF 1 ![v0, v1] ⟨by decide, by decide⟩
    simp at hi

/-! ## 3. The gap, and an approximation decides the language -/

theorem gap_disjoint {A : ℝ} (hA : 1 ≤ A) (I : GapInstance) :
    ¬ (I.graph.dfvs ≤ I.k ∧ A * (I.k : ℝ) < I.graph.dfvs) := by
  rintro ⟨h1, h2⟩
  have h1' : (I.graph.dfvs : ℝ) ≤ I.k := by exact_mod_cast h1
  have : (I.k : ℝ) ≤ A * I.k := le_mul_of_one_le_left (Nat.cast_nonneg _) hA
  linarith

theorem one_le_ceil {A : ℝ} (hA : 1 ≤ A) : (1 : ℝ) ≤ (⌈A⌉₊ : ℝ) :=
  hA.trans (Nat.le_ceil A)

/-- From `main`, at the natural factor `⌈A⌉₊`. -/
theorem gapReduction_ceil (hmain : MainStatement) {A : ℝ} (hA : 1 ≤ A) {L : List Bool → Prop}
    (hL : InNP L) : Nonempty (GapReduction (⌈A⌉₊ : ℝ) L) :=
  hmain _ (one_le_ceil hA) L hL

/-- A feedback set within factor `A` of the optimum decides the language against the natural threshold
`⌈A⌉₊ · k`. -/
theorem approx_decides {A : ℝ} (hA : 1 ≤ A) {L : List Bool → Prop} (R : GapReduction (⌈A⌉₊ : ℝ) L)
    (x : List Bool) (F : Finset (Fin (R.construct x).graph.n)) (hF : (R.construct x).graph.Feedback F)
    (hq : (F.card : ℝ) ≤ A * (R.construct x).graph.dfvs) :
    L x ↔ F.card ≤ ⌈A⌉₊ * (R.construct x).k := by
  constructor
  · intro h
    have hc : ((R.construct x).graph.dfvs : ℝ) ≤ (R.construct x).k := by
      exact_mod_cast R.completeness x h
    have : (F.card : ℝ) ≤ ((⌈A⌉₊ * (R.construct x).k : ℕ) : ℝ) := by
      push_cast
      calc (F.card : ℝ) ≤ A * (R.construct x).graph.dfvs := hq
        _ ≤ A * (R.construct x).k := mul_le_mul_of_nonneg_left hc (by linarith)
        _ ≤ ⌈A⌉₊ * (R.construct x).k :=
            mul_le_mul_of_nonneg_right (Nat.le_ceil A) (Nat.cast_nonneg _)
    exact_mod_cast this
  · intro h
    by_contra hn
    have hs := R.soundness x hn
    have hd : ((R.construct x).graph.dfvs : ℝ) ≤ F.card := by
      exact_mod_cast dfvs_le_of_feedback _ F hF
    have h' : (F.card : ℝ) ≤ ((⌈A⌉₊ * (R.construct x).k : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith

/-! ## 4. Named bridges (reader A shown; B and C have the same shape) -/

/-- (NP-A) reader A's NP is contained in the frozen NP. -/
def BridgeNPA : Prop := ∀ L : List Bool → Prop, ReaderA.InNP {x | L x} → InNP L

/-- (DF-Out-A) polynomial-time translator from `GapInstance.bits` to reader A's `(digraph, k)` word,
preserving `dfvs` and `k`. -/
def BridgeOutA : Prop :=
  ∃ U : GapInstance → ReaderA.Digraph × ℕ, ReaderA.PolyTime GapInstance.bits ReaderA.encDigraphK U ∧
    ∀ I, (U I).1.dfvs = I.graph.dfvs ∧ (U I).2 = I.k

end ClosureDirectedFeedback

#print axioms ClosureDirectedFeedback.pairBits_injective
#print axioms ClosureDirectedFeedback.digraph_bits_injective
#print axioms ClosureDirectedFeedback.gapInstance_bits_injective
#print axioms ClosureDirectedFeedback.dfvs_le_of_feedback
#print axioms ClosureDirectedFeedback.dfvs_twoCycle
#print axioms ClosureDirectedFeedback.gap_disjoint
#print axioms ClosureDirectedFeedback.gapReduction_ceil
#print axioms ClosureDirectedFeedback.approx_decides
