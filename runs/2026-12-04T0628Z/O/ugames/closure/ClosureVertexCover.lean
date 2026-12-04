import Readings.ugames
import ComparatorChallenges.VertexCover

/-!
# Closure (family ugames, writer 2): Vertex Cover against `OAI.VertexCover.explicit_cover_gap` and
`OAI.VertexCover.every_fixed_factor_below_two`

## Findings on the frozen statements (each proved below)

* The frozen 3SAT language is the standard one. `encodeFormula` (written here: clause flag `true`, three
  literals `sign :: nameBits name`, terminator `false`) is inverted by the frozen `decodeFormula`
  (`decode_encode`), so every formula is an input and `ThreeSAT (encodeFormula φ) ↔ φ.Satisfiable`
  (`threeSAT_encode`); conversely every decodable word IS the encoding of its formula (`decode_inv`: the
  parser rejects leading zeros, bad frames and trailing bits), so the frozen language is exactly
  `{encodeFormula φ | φ satisfiable}` (`threeSAT_iff`), no aliases. Words that decode to nothing are NO instances (`not_threeSAT_of_decode_none`,
  e.g. the empty word, `not_threeSAT_nil`). Clauses are `Vector Literal 3`, three slots, repeats allowed
  (`repeated_clause_ok`). Both sides are inhabited: `threeSAT_empty_formula` (YES) and
  `not_threeSAT_contradiction` (the formula `x0 ∨ x0 ∨ x0`, `¬x0 ∨ ¬x0 ∨ ¬x0`, NO).
* Output encodings are injective: `ExplicitGraph.bits` (`explicitGraph_bits_injective`) and `natListBits`
  (`natListBits_injective`), both from `nameBits` being a prefix code (`flatMap_nameBits_inj`). Sizes:
  `ExplicitGraph.bits` writes `n`, the names `0, …, n-1` and the edge list, all in framed binary, so its length
  is `O((n + |E|) log n)`: the paper's explicit output up to a logarithmic factor (the `List.range n` block lists
  isolated vertices; not exponential).
* The gap is a real gap: for `m ≥ 4` the YES condition `τ < (1/2 + 1/m) n` and the NO condition
  `(1 - 1/m) n < τ` are mutually exclusive (`gap_disjoint`), and both force `n > 0`.
* `coverNumber` is `Nat.find` with a proved witness (no junk); every cover bounds it
  (`coverNumber_le_of_cover`).
* The corollary follows from the gap at the level of the predicate: for `1 ≤ α < 2` there is `m ≥ 4` with
  `α (1/2 + 1/m) ≤ 1 - 1/m` (`exists_m`), and then for any `GapReduction m` and any `Approximation α`,
  `ThreeSAT input ↔ |run (construct input)| ≤ (1 - 1/m) n` (`approx_decides`): a RATIONAL threshold, so the
  decider is computable even for an uncomputable real `α`. The remaining step is machine composition
  (`TM2Compose.Poly'.compPoly`) and a comparison machine; this is OpenAI's burden inside
  `every_fixed_factor_below_two`, which states it directly.
* Quantifier order: `m` (resp. `α`) is fixed before the reduction (resp. before the algorithm); the reduction is
  a map on all words with a finite-alphabet `FinTM2` polynomial in the raw input length. Matches the paper.
* Conclusion form: `every_fixed_factor_below_two` concludes `Nonempty ThreeSATDecision` (3SAT ∈ P), not
  `P = NP`; the scope document says exactly this ("would give a polynomial-time decision algorithm for 3SAT"),
  so the `P = NP` form (paper's "unless P = NP" sentence) needs Cook–Levin: disclosed.

## Reader theorems (status)

All readings below agree with the frozen statements AT THE LEVEL OF THE CLAIM (same quantifier order, strict
inequalities with `|V(G)|`, approximations returning actual covers on every graph, `1 ≤ α < 2`); no gap was found.
They are OPEN modulo the following named bridges (stated as Lean `Prop`s below where they mention only
existing names; tried to refute each on `n = 0`, the empty formula, garbage words: true in each case):

* `ReaderA.reading_vc_gap`, `ReaderB.reading_vc_gap`, `ReaderC.reading_vc_gap`: from `explicit_cover_gap m`
  composed with (VC-In-X) a polynomial-time translator from reader X's formula encoding to the frozen words
  preserving satisfiability (`BridgeInA` for A; same shape for B with `ReaderB.encCNF3`, `ReaderB.Sat`, for C with
  `ReaderC.encCNF3`, `ReaderC.Satisfiable3`) and (VC-Out-X) a polynomial-time translator from
  `ExplicitGraph.bits` to reader X's graph encoding preserving `n` and the minimum cover (`BridgeOutA` for A; B
  needs the adjacency-matrix form `ReaderB.encGraph`, C `ReaderC.encVGraph` with `WF`), via `compPoly`.
  Reader A states the inequalities in `ℚ`, the frozen one in `ℝ`: cast only.
* `ReaderA.reading_vc_hardness` (conclusion `InP ThreeSAT`): from `every_fixed_factor_below_two`: reader A's
  algorithm becomes an `Approximation α` through (VC-Out-A) on the input side and (VC-Ret-A) on the output side
  (`BridgeRetA`: reader A's `encList encNat L` to `natListBits L.dedup`; reader A counts `toFinset.card`, the
  frozen statement the length of a duplicate-free list); the frozen decider becomes reader A's decider through
  the TOTAL many-one translator (VC-Dec-A) (`BridgeDecA`: words that encode no reader-A formula must go to a frozen
  NO word; the formula-level (VC-In-A) is not enough for a decider on all words).
* `ReaderA.reading_vc_hardness_unless`, `ReaderB.reading_vc_hardness`, `ReaderB.reading_vc_two_minus_eps`,
  `ReaderC.reading_vc_hardness`, `ReaderC.reading_vc_2eps` (conclusion `P = NP`; `2 - ε ∈ [1, 2)`): as above,
  plus (CL-X) Cook–Levin in reader X's model, `InP ThreeSAT_X → PEqNP_X` (`BridgeCookLevinA`; for B and C the
  same with their 3SAT language `{encCNF3 φ | Sat φ}`). No frozen statement of this release contains a
  reduction from every NP language to 3SAT, so (CL) is a genuine external bridge (true: Cook–Levin plus P ⊆ NP).
-/

namespace ClosureVertexCover

open OAI.UniqueGames.BinaryEncoding OAI.UniqueGames.BinaryFormula OAI.VertexCover

/-! ## 1. The frozen 3SAT language -/

def literalBits (l : Literal) : List Bool := l.positive :: nameBits l.name

def clauseBits (cl : Clause) : List Bool := literalBits cl[0] ++ literalBits cl[1] ++ literalBits cl[2]

def clausesBits : List Clause → List Bool
  | [] => [false]
  | cl :: cs => true :: (clauseBits cl ++ clausesBits cs)

/-- A concrete binary encoding of formulas. -/
def encodeFormula (φ : Formula) : List Bool := clausesBits φ.clauses

theorem frame_ne_nil (l : List Bool) : frame l ≠ [] := by cases l <;> simp [frame]

theorem nameBits_ne_nil (n : ℕ) : nameBits n ≠ [] := frame_ne_nil _

theorem parseFrame_frame (l rest : List Bool) : parseFrame (frame l ++ rest) = some (l, rest) := by
  induction l with
  | nil => simp [frame, parseFrame]
  | cons b l ih => simp [frame, parseFrame, ih]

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

theorem parseName_nameBits (n : ℕ) (rest : List Bool) :
    parseName (nameBits n ++ rest) = some (n, rest) := by
  simp [parseName, nameBits, parseFrame_frame, bitsValue_bits]

theorem parseLiteral_bits (l : Literal) (rest : List Bool) :
    parseLiteral (literalBits l ++ rest) = some (l, rest) := by
  cases l
  simp [literalBits, parseLiteral, parseName_nameBits]

theorem vec3_eta (cl : Clause) : (#v[cl[0], cl[1], cl[2]] : Clause) = cl := by
  ext i hi
  interval_cases i <;> rfl

theorem parseClause_bits (cl : Clause) (rest : List Bool) :
    parseClause (clauseBits cl ++ rest) = some (cl, rest) := by
  simp [parseClause, clauseBits, List.append_assoc, parseLiteral_bits, vec3_eta]

theorem parseClauses_bits : ∀ (cs : List Clause) (fuel : ℕ) (rest : List Bool), cs.length < fuel →
    parseClauses fuel (clausesBits cs ++ rest) = some (cs, rest)
  | _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | [], _ + 1, rest, _ => by simp [clausesBits, parseClauses]
  | c :: cs, fuel + 1, rest, h => by
      have ih := parseClauses_bits cs fuel rest (by simp at h; omega)
      simp [clausesBits, parseClauses, List.append_assoc, parseClause_bits, ih]

theorem length_clausesBits (cs : List Clause) : cs.length < (clausesBits cs).length := by
  induction cs with
  | nil => simp [clausesBits]
  | cons c cs ih => simp [clausesBits]; omega

/-- `decodeFormula` inverts `encodeFormula`: every formula is an input of the frozen language. -/
theorem decode_encode (φ : Formula) : decodeFormula (encodeFormula φ) = some φ := by
  have h := parseClauses_bits φ.clauses ((clausesBits φ.clauses).length + 1) []
    (by have := length_clausesBits φ.clauses; omega)
  simp only [List.append_nil] at h
  simp [decodeFormula, encodeFormula, h]

theorem threeSAT_encode (φ : Formula) : ThreeSAT (encodeFormula φ) ↔ φ.Satisfiable := by
  simp [ThreeSAT, decode_encode]

/-- Garbage words are NO instances. -/
theorem not_threeSAT_of_decode_none (w : List Bool) (h : decodeFormula w = none) : ¬ ThreeSAT w := by
  rintro ⟨φ, hφ, -⟩
  rw [h] at hφ
  cases hφ

theorem not_threeSAT_nil : ¬ ThreeSAT [] := not_threeSAT_of_decode_none _ rfl

theorem threeSAT_empty_formula : ThreeSAT (encodeFormula ⟨[]⟩) :=
  (threeSAT_encode _).2 ⟨fun _ => true, by simp⟩

/-- Three slots, repetitions allowed. -/
theorem repeated_clause_ok (l : Literal) :
    ThreeSAT (encodeFormula ⟨[#v[l, l, l]]⟩) := by
  rw [threeSAT_encode]
  refine ⟨fun _ => l.positive, ?_⟩
  intro c hc
  simp only [List.mem_singleton] at hc
  subst hc
  cases l with
  | mk name pos => cases pos <;> simp [Clause.eval, Literal.eval]

theorem not_threeSAT_contradiction :
    ¬ ThreeSAT (encodeFormula ⟨[#v[⟨0, true⟩, ⟨0, true⟩, ⟨0, true⟩],
      #v[⟨0, false⟩, ⟨0, false⟩, ⟨0, false⟩]]⟩) := by
  rw [threeSAT_encode]
  rintro ⟨a, ha⟩
  have h1 := ha _ (List.mem_cons_self ..)
  have h2 := ha _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  cases h : a 0 <;> simp_all [Clause.eval, Literal.eval]


/-! ### The frozen language has no aliases: every decodable word is the encoding of its formula -/

theorem parseFrame_inv : ∀ (w bits rest : List Bool), parseFrame w = some (bits, rest) →
    w = frame bits ++ rest
  | [], _, _, h => by simp [parseFrame] at h
  | [true], _, _, h => by simp [parseFrame] at h
  | false :: r, bits, rest, h => by
      simp [parseFrame] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [frame]
  | true :: b :: r, bits, rest, h => by
      simp only [parseFrame] at h
      cases hr : parseFrame r with
      | none => simp [hr] at h
      | some p =>
        obtain ⟨bits', t⟩ := p
        simp [hr] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [parseFrame_inv r bits' t hr]
        simp [frame]

theorem parseName_inv (w : List Bool) (n : ℕ) (rest : List Bool) (h : parseName w = some (n, rest)) :
    w = nameBits n ++ rest := by
  unfold parseName at h
  cases hp : parseFrame w with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨digits, t⟩ := p
    simp [hp] at h
    obtain ⟨hd, rfl, rfl⟩ := h
    rw [parseFrame_inv _ _ _ hp, nameBits, ← hd]

theorem parseLiteral_inv : ∀ (w : List Bool) (l : Literal) (rest : List Bool),
    parseLiteral w = some (l, rest) → w = literalBits l ++ rest
  | [], _, _, h => by simp [parseLiteral] at h
  | s :: w, l, rest, h => by
      simp only [parseLiteral] at h
      cases hp : parseName w with
      | none => simp [hp] at h
      | some p =>
        obtain ⟨name, t⟩ := p
        simp [hp] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [parseName_inv _ _ _ hp]
        simp [literalBits]

theorem parseClause_inv (w : List Bool) (cl : Clause) (rest : List Bool)
    (h : parseClause w = some (cl, rest)) : w = clauseBits cl ++ rest := by
  unfold parseClause at h
  cases h1 : parseLiteral w with
  | none => simp [h1] at h
  | some p1 =>
    obtain ⟨a, w1⟩ := p1
    cases h2 : parseLiteral w1 with
    | none => simp [h1, h2] at h
    | some p2 =>
      obtain ⟨b, w2⟩ := p2
      cases h3 : parseLiteral w2 with
      | none => simp [h1, h2, h3] at h
      | some p3 =>
        obtain ⟨c3, w3⟩ := p3
        simp [h1, h2, h3] at h
        obtain ⟨hcl, rfl⟩ := h
        obtain ⟨arr, harr⟩ := cl
        simp only at hcl
        subst hcl
        rw [parseLiteral_inv _ _ _ h1, parseLiteral_inv _ _ _ h2, parseLiteral_inv _ _ _ h3]
        simp [clauseBits]

theorem parseClauses_inv : ∀ (fuel : ℕ) (w : List Bool) (cs : List Clause) (rest : List Bool),
    parseClauses fuel w = some (cs, rest) → w = clausesBits cs ++ rest
  | 0, _, _, _, h => by simp [parseClauses] at h
  | _ + 1, [], _, _, h => by simp [parseClauses] at h
  | _ + 1, false :: w, cs, rest, h => by
      simp [parseClauses] at h
      obtain ⟨rfl, rfl⟩ := h
      simp [clausesBits]
  | fuel + 1, true :: w, cs, rest, h => by
      simp only [parseClauses] at h
      cases h1 : parseClause w with
      | none => simp [h1] at h
      | some p =>
        obtain ⟨cl, w1⟩ := p
        cases h2 : parseClauses fuel w1 with
        | none => simp [h1, h2] at h
        | some q =>
          obtain ⟨cs', w2⟩ := q
          simp [h1, h2] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [parseClause_inv _ _ _ h1, parseClauses_inv fuel w1 cs' w2 h2]
          simp [clausesBits]

theorem decode_inv (w : List Bool) (φ : Formula) (h : decodeFormula w = some φ) :
    w = encodeFormula φ := by
  unfold decodeFormula at h
  cases h1 : parseClauses (w.length + 1) w with
  | none => simp [h1] at h
  | some p =>
    obtain ⟨cs, rest⟩ := p
    simp [h1] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [parseClauses_inv _ _ _ _ h1]
    simp [encodeFormula]

/-- The frozen language is exactly `{encodeFormula φ | φ satisfiable}`. -/
theorem threeSAT_iff (w : List Bool) :
    ThreeSAT w ↔ ∃ φ : Formula, w = encodeFormula φ ∧ φ.Satisfiable := by
  constructor
  · rintro ⟨φ, h, hs⟩
    exact ⟨φ, decode_inv w φ h, hs⟩
  · rintro ⟨φ, rfl, hs⟩
    exact (threeSAT_encode φ).2 hs

/-! ## 2. Output encodings are injective -/

theorem flatMap_nameBits_inj : ∀ l1 l2 : List ℕ,
    l1.flatMap nameBits = l2.flatMap nameBits → l1 = l2
  | [], [], _ => rfl
  | [], b :: l2, h => by simp [nameBits_ne_nil] at h
  | a :: l1, [], h => by simp [nameBits_ne_nil] at h
  | a :: l1, b :: l2, h => by
      simp only [List.flatMap_cons] at h
      have h1 := parseName_nameBits a (l1.flatMap nameBits)
      rw [h, parseName_nameBits] at h1
      simp only [Option.some.injEq, Prod.mk.injEq] at h1
      obtain ⟨rfl, h2⟩ := h1
      rw [flatMap_nameBits_inj l1 l2 h2.symm]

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

theorem explicitGraph_bits_injective : Function.Injective ExplicitGraph.bits := by
  rintro ⟨n1, E1, i1, d1⟩ ⟨n2, E2, i2, d2⟩ h
  have h' := flatMap_nameBits_inj _ _ h
  have hn : n1 = n2 := by
    have := congrArg List.head? h'
    simpa using this
  subst hn
  simp only [List.append_assoc, List.append_cancel_left_eq, List.singleton_append,
    List.cons.injEq] at h'
  have := pairs_inj E1 E2 h'.2
  subst this
  rfl

theorem natListBits_injective : Function.Injective natListBits := by
  intro L1 L2 h
  have := flatMap_nameBits_inj _ _ h
  simp only [List.cons.injEq] at this
  exact this.2

/-! ## 3. The gap is a gap, and an approximation decides the frozen language -/

theorem gap_disjoint (m : ℕ) (hm : 4 ≤ m) (n c : ℕ) :
    ¬ ((c : ℝ) < (1 / 2 + 1 / (m : ℝ)) * n ∧ (1 - 1 / (m : ℝ)) * n < c) := by
  rintro ⟨h1, h2⟩
  have hm' : (4 : ℝ) ≤ m := by exact_mod_cast hm
  have hinv : (1 : ℝ) / m ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hm'
  have hle : (1 / 2 + 1 / (m : ℝ)) * n ≤ (1 - 1 / (m : ℝ)) * n :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  linarith

theorem coverNumber_le_of_cover (G : ExplicitGraph) (L : List ℕ) (hv : ∀ v ∈ L, v < G.n)
    (hc : ∀ e ∈ G.edges, e.1.val ∈ L ∨ e.2.val ∈ L) : G.coverNumber ≤ L.length := by
  classical
  let S : Finset (Fin G.n) := Finset.univ.filter fun v => v.val ∈ L
  have hS : G.Cover S := by
    intro e he
    rcases hc e he with h | h
    · exact Or.inl (by simp [S, h])
    · exact Or.inr (by simp [S, h])
  have hcard : S.card ≤ L.length := by
    have : S.card ≤ L.toFinset.card :=
      Finset.card_le_card_of_injOn (fun v => v.val)
        (fun v hv => by simpa [S] using hv) (fun a _ b _ hab => Fin.ext hab)
    exact this.trans (List.toFinset_card_le L)
  have : G.coverNumber ≤ S.card := Nat.find_min' _ ⟨S, hS, rfl⟩
  have _ := hv
  omega

theorem exists_m (α : ℝ) (hα2 : α < 2) :
    ∃ m : ℕ, 4 ≤ m ∧ α * (1 / 2 + 1 / (m : ℝ)) ≤ 1 - 1 / (m : ℝ) := by
  refine ⟨max 4 ⌈2 * (α + 1) / (2 - α)⌉₊, le_max_left _ _, ?_⟩
  set m := max 4 ⌈2 * (α + 1) / (2 - α)⌉₊
  have hm4 : (4 : ℝ) ≤ m := by exact_mod_cast le_max_left 4 _
  have hpos : (0 : ℝ) < m := by linarith
  have hceil : 2 * (α + 1) / (2 - α) ≤ m :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 4 _)
  have key : 2 * (α + 1) ≤ m * (2 - α) := by
    rw [div_le_iff₀ (by linarith)] at hceil; linarith
  have h1 : (α + 1) / (m : ℝ) ≤ (2 - α) / 2 := by
    rw [div_le_iff₀ hpos]; nlinarith
  have h2 : α * (1 / 2 + 1 / (m : ℝ)) = α / 2 + α / m := by ring
  have h3 : α / (m : ℝ) + 1 / m = (α + 1) / m := by ring
  rw [h2]; linarith

/-- An `α`-approximation (`1 ≤ α`) composed with a gap reduction for a suitable `m` decides the frozen
3SAT language by comparing the output length with the rational `(1 - 1/m) n`. -/
theorem approx_decides {α : ℝ} (hα : 1 ≤ α) (m : ℕ) (hm : 4 ≤ m)
    (hmα : α * (1 / 2 + 1 / (m : ℝ)) ≤ 1 - 1 / (m : ℝ)) (R : GapReduction m) (A : Approximation α)
    (input : List Bool) :
    ThreeSAT input ↔
      ((A.run (R.construct input)).length : ℝ) ≤ (1 - 1 / (m : ℝ)) * (R.construct input).n := by
  set G := R.construct input
  have hq := A.quality G
  have hcov : (G.coverNumber : ℝ) ≤ (A.run G).length := by
    exact_mod_cast coverNumber_le_of_cover G _ (A.vertices G) (A.covers G)
  constructor
  · intro h
    have hc := R.completeness input h
    have hn : (0 : ℝ) ≤ G.n := Nat.cast_nonneg _
    calc ((A.run G).length : ℝ) ≤ α * G.coverNumber := hq
      _ ≤ α * ((1 / 2 + 1 / (m : ℝ)) * G.n) :=
          mul_le_mul_of_nonneg_left hc.le (by linarith)
      _ = (α * (1 / 2 + 1 / (m : ℝ))) * G.n := by ring
      _ ≤ (1 - 1 / (m : ℝ)) * G.n := mul_le_mul_of_nonneg_right hmα hn
  · intro h
    by_contra hn
    have := R.soundness input hn
    linarith

/-! ## 4. Named bridges (reader A shown; B and C have the same shape, see the module doc) -/

/-- (VC-In-A) polynomial-time translator from reader A's formula encoding to frozen words. -/
def BridgeInA : Prop :=
  ∃ T : ReaderA.Formula3 → List Bool, ReaderA.PolyTime ReaderA.encFormula3 id T ∧
    ∀ φ, (ThreeSAT (T φ) ↔ ReaderA.Satisfiable3 φ)

/-- (VC-Out-A) polynomial-time translator from `ExplicitGraph.bits` to reader A's graph encoding,
preserving the vertex count and the minimum cover. -/
def BridgeOutA : Prop :=
  ∃ U : ExplicitGraph → ReaderA.SGraph, ReaderA.PolyTime ExplicitGraph.bits ReaderA.encSGraph U ∧
    ∀ G, (U G).n = G.n ∧ (U G).tau = G.coverNumber

/-- (VC-Dec-A) a total polynomial-time many-one reduction from reader A's 3SAT language to the frozen one. -/
def BridgeDecA : Prop :=
  ∃ T : List Bool → List Bool, ReaderA.PolyTime id id T ∧ ∀ w, (ThreeSAT (T w) ↔ w ∈ ReaderA.ThreeSAT)

/-- (VC-Ret-A) polynomial-time conversion of reader A's output list to the frozen duplicate-free list. -/
def BridgeRetA : Prop :=
  ReaderA.PolyTime (ReaderA.encList ReaderA.encNat) natListBits (fun L : List ℕ => L.dedup)

/-- (CL-A) Cook–Levin (with `P ⊆ NP`) in reader A's model. -/
def BridgeCookLevinA : Prop := ReaderA.InP ReaderA.ThreeSAT → ReaderA.PEqNP

end ClosureVertexCover

#print axioms ClosureVertexCover.decode_encode
#print axioms ClosureVertexCover.threeSAT_encode
#print axioms ClosureVertexCover.threeSAT_iff
#print axioms ClosureVertexCover.not_threeSAT_nil
#print axioms ClosureVertexCover.repeated_clause_ok
#print axioms ClosureVertexCover.not_threeSAT_contradiction
#print axioms ClosureVertexCover.explicitGraph_bits_injective
#print axioms ClosureVertexCover.natListBits_injective
#print axioms ClosureVertexCover.gap_disjoint
#print axioms ClosureVertexCover.exists_m
#print axioms ClosureVertexCover.approx_decides
