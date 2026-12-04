import Readings.ugames
import ComparatorChallenges.MinUncut

/-!
# Closure (family ugames, writer 2): Min-UnCut against `OAI.MinUncut.main`

## Findings on the frozen statement (each proved below)

* Input: the frozen reduction is a map on structured formulas `reduce : ℕ → Formula → Output`; the machine reads
  `inputBits (K, φ) = nameBits K ++ formulaBits φ`. Both encodings are injective (`formulaBits_injective`,
  `inputBits_injective`; `nameBits`, literals, clauses and clause lists are prefix codes), so the machine's input
  determines `(K, φ)`. `formulaBits` is the same encoding as `encodeFormula` of `ClosureVertexCover` (inverted by
  the frozen `decodeFormula` of the VertexCover challenge). Clauses are `Vector Literal 3`; formulas are
  arbitrary lists; no restriction on occurrences: the standard 3SAT.
* Output: `Output.bits` (binary `n`, the full `n × n` adjacency matrix, binary threshold) is injective
  (`output_bits_injective`), so the machine computes exactly `reduce K φ`. Size `O(n² + log n + log k)`:
  polynomial in the paper's explicit output, not exponential; `output_size` also bounds `n`.
* `Output.opt` is `Finset.min'` of the (nonempty) image, a true minimum (`opt_le_uncut`, `exists_cut_opt`).
* The gap is a real gap: YES `opt ≤ k` and NO `K k < opt` exclude each other (`gap_disjoint`), and NO forces
  `opt ≥ K + 1` because `threshold ≥ 1` (`no_forces_large`). Without `threshold_pos` the threshold `0` would turn
  YES into "bipartite", decidable in polynomial time: the field is what makes the statement a hardness claim.
* An approximation decides 3SAT at the level of the predicate: for a real `C ≥ 1` take the NATURAL
  `K = max 2 ⌈C⌉₊`; for any cut value `u` with `opt ≤ u ≤ C · opt`, `φ.Satisfiable ↔ u ≤ K · k`
  (`approx_decides`): a natural-number comparison, computable even for an uncomputable real `C`.
* Quantifier order: ONE machine for all `K`, with a time polynomial `time K` depending on `K` and evaluated at the
  formula's length (the binary `K` on the input is not counted). This is stronger than the paper's "for every fixed
  `K` a reduction" (per-`K` machines follow by prefixing the constant word `nameBits K`).
* Claims of the paper no frozen statement covers: the sentence "a deterministic polynomial-time `C`-approximation
  would imply P = NP" (scope: "establishing hardness for every fixed approximation factor greater than one",
  presented as a consequence; it follows from `approx_decides` plus machine composition plus Cook–Levin);
  Corollary cor:min-2cnf-deletion (minimum 2CNF deletion) and the `NP ⊆ RP` remark: the scope document is
  silent on both, so UNDISCLOSED by the rule of this run (the corollary is derivable: each edge `uv` becomes the
  clauses `x_u ∨ x_v`, `¬x_u ∨ ¬x_v`, an assignment violates exactly one of them iff `uv` is uncut, so
  `OPT_del = OPT_uncut`).

## Reader theorems (status); no gap found, all OPEN modulo named bridges

* `ReaderA.reading_minuncut_main`, `ReaderB.reading_minuncut_main`, `ReaderC.reading_minuncut_main`: the frozen
  statement is stronger (one machine, all `K`; same `k ≥ 1`, same `≤` / strict `K k <`). Bridges: (MU-In-X) a
  polynomial-time translator from reader X's formula word to `inputBits (K, toFrozen φ)` for the fixed `K`,
  preserving satisfiability (`BridgeInA` for A); (MU-Out-X) a polynomial-time translator from `Output.bits` to
  reader X's `(graph, k)` encoding preserving `opt` and `threshold` (`BridgeOutA`); composition by
  `TM2Compose.Poly'.compPoly` (C's explicit output-length clause follows from the time bound).
* `ReaderA.reading_minuncut_approx`, `ReaderB.reading_minuncut_c_approx`, `ReaderC.reading_minuncut_C`
  (`C`-approximation implies `P = NP`): from `main` with `K = max 2 ⌈C⌉₊` and `approx_decides`, the translators
  above, a total many-one translator from reader X's 3SAT words to frozen inputs (non-encodings to a NO
  formula), small glue machines (evaluate `uncut` of the returned cut, multiply by the constant `K`, compare),
  and (CL-X) Cook–Levin in reader X's model (`InP 3SAT_X → PEqNP_X`; no frozen statement of the
  release reduces NP to 3SAT).
* `ReaderA.reading_minuncut_2cnf`, `ReaderB.reading_minuncut_2cnf`, `ReaderB.reading_minuncut_2cnf_approx`,
  `ReaderC.reading_minuncut_2cnf`: no frozen statement (undisclosed, see above). Derivable from `main` with the
  bridge (MU-2CNF-X): `optDel_X (F_G) = G.opt` for the two-clauses-per-edge formula `F_G`, plus translators and,
  for the `P = NP` forms, (CL-X).
-/

namespace ClosureMinUncut

open OAI.MinUncutGames.BinaryEncoding OAI.MinUncutGames.BinaryFormula OAI.MinUncut

/-! ## 1. Input encodings are injective -/

def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec with
  | zero => simp [bitsValue]
  | bit b n ih =>
    by_cases h : n = 0 → b = true
    · rw [Nat.bits_append_bit n b h]; simp [bitsValue, ih]
    · push_neg at h
      obtain ⟨rfl, hb⟩ := h
      simp only [Bool.not_eq_true] at hb
      subst hb
      simp [bitsValue]

theorem frame_prefix : ∀ (a b r1 r2 : List Bool), frame a ++ r1 = frame b ++ r2 → a = b ∧ r1 = r2
  | [], [], r1, r2, h => by simpa [frame] using h
  | [], _ :: _, _, _, h => by simp [frame] at h
  | _ :: _, [], _, _, h => by simp [frame] at h
  | x :: a, y :: b, r1, r2, h => by
      simp only [frame, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl⟩ := frame_prefix a b r1 r2 h
      exact ⟨rfl, rfl⟩

theorem nameBits_prefix (a b : ℕ) (r1 r2 : List Bool) (h : nameBits a ++ r1 = nameBits b ++ r2) :
    a = b ∧ r1 = r2 := by
  obtain ⟨h1, h2⟩ := frame_prefix _ _ _ _ h
  exact ⟨by rw [← bitsValue_bits a, ← bitsValue_bits b, h1], h2⟩

theorem literal_prefix (l1 l2 : Literal) (r1 r2 : List Bool)
    (h : literalBits l1 ++ r1 = literalBits l2 ++ r2) : l1 = l2 ∧ r1 = r2 := by
  cases l1; cases l2
  simp only [literalBits, List.cons_append, List.cons.injEq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨rfl, rfl⟩ := nameBits_prefix _ _ _ _ h
  exact ⟨rfl, rfl⟩

theorem clause_prefix (c1 c2 : Clause) (r1 r2 : List Bool)
    (h : clauseBits c1 ++ r1 = clauseBits c2 ++ r2) : c1 = c2 ∧ r1 = r2 := by
  simp only [clauseBits, List.append_assoc] at h
  obtain ⟨h0, h⟩ := literal_prefix _ _ _ _ h
  obtain ⟨h1, h⟩ := literal_prefix _ _ _ _ h
  obtain ⟨h2, h⟩ := literal_prefix _ _ _ _ h
  refine ⟨?_, h⟩
  ext i hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2

theorem clauses_prefix : ∀ (cs1 cs2 : List Clause) (r1 r2 : List Bool),
    clausesBits cs1 ++ r1 = clausesBits cs2 ++ r2 → cs1 = cs2 ∧ r1 = r2
  | [], [], r1, r2, h => by simpa [clausesBits] using h
  | [], _ :: _, _, _, h => by simp [clausesBits] at h
  | _ :: _, [], _, _, h => by simp [clausesBits] at h
  | c1 :: cs1, c2 :: cs2, r1, r2, h => by
      simp only [clausesBits, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at h
      obtain ⟨rfl, h'⟩ := clause_prefix _ _ _ _ h
      obtain ⟨rfl, rfl⟩ := clauses_prefix cs1 cs2 r1 r2 h'
      exact ⟨rfl, rfl⟩

theorem formulaBits_injective : Function.Injective formulaBits := by
  rintro ⟨cs1⟩ ⟨cs2⟩ h
  have := clauses_prefix cs1 cs2 [] [] (by simpa [formulaBits] using h)
  rw [this.1]

theorem inputBits_injective : Function.Injective inputBits := by
  rintro ⟨K1, φ1⟩ ⟨K2, φ2⟩ h
  simp only [inputBits] at h
  obtain ⟨rfl, h2⟩ := nameBits_prefix _ _ _ _ h
  rw [formulaBits_injective h2]

/-! ## 2. The output encoding is injective -/

theorem flatten_rows_inj (k : ℕ) : ∀ L1 L2 : List (List Bool), (∀ r ∈ L1, r.length = k) →
    (∀ r ∈ L2, r.length = k) → L1.length = L2.length → L1.flatten = L2.flatten → L1 = L2
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | r1 :: L1, r2 :: L2, h1, h2, hl, h => by
      simp only [List.flatten_cons] at h
      have hr : r1.length = r2.length := by rw [h1 r1 (by simp), h2 r2 (by simp)]
      obtain ⟨rfl, h'⟩ := List.append_inj h hr
      rw [flatten_rows_inj k L1 L2 (fun r hr => h1 r (by simp [hr]))
        (fun r hr => h2 r (by simp [hr])) (by simpa using hl) h']

theorem output_bits_injective : Function.Injective Output.bits := by
  rintro ⟨v1, a1, s1, l1, t1, p1⟩ ⟨v2, a2, s2, l2, t2, p2⟩ h
  simp only [Output.bits, List.append_assoc] at h
  obtain ⟨rfl, h⟩ := nameBits_prefix _ _ _ _ h
  have hlen : ((List.finRange v1).flatMap fun u => (List.finRange v1).map fun v => a1 u v).length =
      ((List.finRange v1).flatMap fun u => (List.finRange v1).map fun v => a2 u v).length := by
    simp
  obtain ⟨hM, ht⟩ := List.append_inj h hlen
  obtain ⟨rfl, -⟩ := nameBits_prefix t1 t2 [] [] (by simpa using ht)
  have hrows : ((List.finRange v1).map fun u => (List.finRange v1).map fun v => a1 u v) =
      ((List.finRange v1).map fun u => (List.finRange v1).map fun v => a2 u v) :=
    flatten_rows_inj v1 _ _ (by simp) (by simp) (by simp) (by simpa [List.flatMap_def] using hM)
  have ha : a1 = a2 := by
    funext u w
    have h1 := List.map_inj_left.mp hrows u (List.mem_finRange u)
    exact List.map_inj_left.mp h1 w (List.mem_finRange w)
  subst ha
  rfl

/-! ## 3. Optimum, gap, approximation -/

theorem opt_le_uncut (G : Output) (cut : Fin G.vertices → Bool) : G.opt ≤ G.uncut cut :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem exists_cut_opt (G : Output) : ∃ cut, G.uncut cut = G.opt := by
  have := Finset.min'_mem (Finset.univ.image G.uncut)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  simpa [Output.opt] using this

theorem gap_disjoint (R : Reduction) (K : ℕ) (hK : 2 ≤ K) (φ : Formula) :
    ¬ ((R.reduce K φ).opt ≤ (R.reduce K φ).threshold ∧
      K * (R.reduce K φ).threshold < (R.reduce K φ).opt) := by
  rintro ⟨h1, h2⟩
  have : (R.reduce K φ).threshold ≤ K * (R.reduce K φ).threshold := Nat.le_mul_of_pos_left _ (by omega)
  omega

theorem no_forces_large (R : Reduction) (K : ℕ) (hK : 2 ≤ K) (φ : Formula) (h : ¬ φ.Satisfiable) :
    K + 1 ≤ (R.reduce K φ).opt := by
  have h1 := R.no K hK φ h
  have h2 := (R.reduce K φ).threshold_pos
  have : K ≤ K * (R.reduce K φ).threshold := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A `C`-approximate cut value decides satisfiability against the natural threshold `K · k`,
`K = max 2 ⌈C⌉₊`. -/
theorem approx_decides (R : Reduction) {C : ℝ} (hC : 1 ≤ C) (φ : Formula) (u : ℕ)
    (hlo : (R.reduce (max 2 ⌈C⌉₊) φ).opt ≤ u)
    (hhi : (u : ℝ) ≤ C * (R.reduce (max 2 ⌈C⌉₊) φ).opt) :
    φ.Satisfiable ↔ u ≤ max 2 ⌈C⌉₊ * (R.reduce (max 2 ⌈C⌉₊) φ).threshold := by
  set K := max 2 ⌈C⌉₊
  have hK : 2 ≤ K := le_max_left _ _
  have hCK : C ≤ K := (Nat.le_ceil C).trans (by exact_mod_cast le_max_right 2 _)
  constructor
  · intro h
    have hy := R.yes K hK φ h
    have hy' : ((R.reduce K φ).opt : ℝ) ≤ (R.reduce K φ).threshold := by exact_mod_cast hy
    have : (u : ℝ) ≤ (K * (R.reduce K φ).threshold : ℕ) := by
      push_cast
      calc (u : ℝ) ≤ C * (R.reduce K φ).opt := hhi
        _ ≤ C * (R.reduce K φ).threshold := mul_le_mul_of_nonneg_left hy' (by linarith)
        _ ≤ K * (R.reduce K φ).threshold :=
            mul_le_mul_of_nonneg_right hCK (Nat.cast_nonneg _)
    exact_mod_cast this
  · intro h
    by_contra hn
    have := R.no K hK φ hn
    omega

/-! ## 4. Named bridges (reader A shown; B and C have the same shape) -/

/-- (MU-In-A) for each fixed `K`, a polynomial-time translator from reader A's formula word to the frozen
input word, preserving satisfiability. -/
def BridgeInA (K : ℕ) : Prop :=
  ∃ T : ReaderA.Formula3 → ℕ × Formula,
    ReaderA.PolyTime ReaderA.encFormula3 inputBits T ∧
    ∀ φ, (T φ).1 = K ∧ ((T φ).2.Satisfiable ↔ ReaderA.Satisfiable3 φ)

/-- (MU-Out-A) a polynomial-time translator from `Output.bits` to reader A's `(graph, k)` word, preserving the
optimum and the threshold. -/
def BridgeOutA : Prop :=
  ∃ U : Output → ReaderA.SGraph × ℕ, ReaderA.PolyTime Output.bits ReaderA.encGraphK U ∧
    ∀ G, (U G).1.optUncut = G.opt ∧ (U G).2 = G.threshold

end ClosureMinUncut

#print axioms ClosureMinUncut.formulaBits_injective
#print axioms ClosureMinUncut.inputBits_injective
#print axioms ClosureMinUncut.output_bits_injective
#print axioms ClosureMinUncut.opt_le_uncut
#print axioms ClosureMinUncut.exists_cut_opt
#print axioms ClosureMinUncut.gap_disjoint
#print axioms ClosureMinUncut.no_forces_large
#print axioms ClosureMinUncut.approx_decides
