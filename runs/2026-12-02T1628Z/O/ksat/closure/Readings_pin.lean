import Mathlib

/-! PIN COPY (run 2026-12-02T1628Z) of `Readings.lean` in this folder, for the replay at OpenAI's Mathlib pin d13f23b, which has no `MeasureTheory.Measure.uniformOfFinset` (reader A uses it). The only change: that definition is added below with the body of this repository's Mathlib (`Mathlib/Probability/Distributions/Uniform.lean`: the sum over s of (card s)⁻¹ • dirac a). Every reader's text is otherwise byte-identical. -/
/-- PIN SHIM: `Measure.uniformOfFinset` as in the newer Mathlib. -/
noncomputable def MeasureTheory.Measure.uniformOfFinset {α : Type*} [MeasurableSpace α]
    (s : Finset α) : MeasureTheory.Measure α :=
  ∑ a ∈ s, ((s.card : ENNReal)⁻¹) • MeasureTheory.Measure.dirac a


/-! Target O, run 2026-12-02T1628Z: readers A, B, C of ksat, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T1628Z/O/ksat/A/reading.lean

/-!
# Blind reading A of O114: random k-SAT threshold, hitting-time variance, computability of the
# 3-SAT threshold

Sources: `ksat/sources/threshold.tex`, `ksat/sources/variance.tex`, `ksat/sources/computing.tex`.

Model (the same in all three excerpts; see the notes at the end of the file):
* variables `x_1, …, x_n` are indexed by `Fin n` (variable `x_{i+1}` is `i : Fin n`);
* an assignment is a map `Fin n → Bool`;
* a proper k-clause is a `k`-element set of variables together with a sign for each of them;
  the sign `true` means the positive literal, the sign `false` the negated literal;
* a CNF formula with `m` clauses is a map `Fin m → ProperClause n k` (the empty formula is true);
* `P k n m` is the exact finite count of satisfiable `m`-tuples of clauses divided by
  `(2^k * choose n k)^m`;
* the infinite clause sequence `C_1, C_2, …` lives on `ℕ → ProperClause n k` with
  `MeasureTheory.Measure.infinitePi` of the uniform law; `C_{i+1}` is coordinate `i`;
* the hitting time `H_n` takes values in `ℕ∞` (it is `⊤` if no prefix is unsatisfiable).
-/

namespace ReaderA

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## Clauses, formulas, satisfiability -/

/-- A proper `k`-clause on the variables `Fin n`: a set of exactly `k` distinct variables,
and for each of them a sign (`true` = the variable itself, `false` = its negation). -/
def ProperClause (n k : ℕ) : Type :=
  Σ s : {s : Finset (Fin n) // s.card = k}, (↥s.1 → Bool)

noncomputable instance (n k : ℕ) : Fintype (ProperClause n k) := by
  unfold ProperClause; infer_instance

instance (n k : ℕ) : DecidableEq (ProperClause n k) := by
  unfold ProperClause; infer_instance

/-- Clauses form a discrete measurable space. -/
instance (n k : ℕ) : MeasurableSpace (ProperClause n k) := ⊤

instance (n k : ℕ) : DiscreteMeasurableSpace (ProperClause n k) := ⟨fun _ => trivial⟩

/-- A literal with variable `v` and sign `b` is true under `σ` iff `σ v = b`; a clause (a
disjunction) is true iff one of its literals is true. -/
def ClauseSat {n k : ℕ} (σ : Fin n → Bool) (C : ProperClause n k) : Prop :=
  ∃ v : ↥C.1.1, σ v.1 = C.2 v

/-- A CNF formula `C_1 ∧ ⋯ ∧ C_m` is satisfiable iff some assignment makes every clause true.
For `m = 0` this holds (the empty conjunction is true). -/
def FormulaSat {n k m : ℕ} (F : Fin m → ProperClause n k) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i : Fin m, ClauseSat σ (F i)

/-! ## The finite-size satisfiability probability `P_n(m)` -/

/-- `P_n(m) = ℙ(F_{n,m} ∈ SAT)`, written as an exact count: the number of `m`-tuples of proper
`k`-clauses whose conjunction is satisfiable, divided by `(2^k * C(n,k))^m`, the number of all
`m`-tuples. Only meaningful for `n ≥ k` (for `n < k` there are no clauses and the value is junk;
all statements below only use `n ≥ k` or limits as `n → ∞`). -/
noncomputable def P (k n m : ℕ) : ℝ :=
  (Nat.card {F : Fin m → ProperClause n k // FormulaSat F} : ℝ) /
    ((2 ^ k * Nat.choose n k : ℕ) : ℝ) ^ m

/-- The 3-SAT probability `p(n,m)` of the computing paper: the same quantity with `k = 3`. -/
noncomputable def p3 (n m : ℕ) : ℝ := P 3 n m

/-! ## The infinite i.i.d. clause sequence -/

lemma properClause_nonempty {n k : ℕ} (hk : k ≤ n) : Nonempty (ProperClause n k) := by
  obtain ⟨t, -, ht⟩ :=
    Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
      (by simpa using hk)
  exact ⟨⟨⟨t, ht⟩, fun _ => true⟩⟩

/-- The law of one random proper `k`-clause: uniform on the `2^k * C(n,k)` proper clauses.
Needs `k ≤ n` (otherwise there is no clause). -/
noncomputable def clauseLaw {n k : ℕ} (_hk : k ≤ n) : Measure (ProperClause n k) :=
  Measure.uniformOfFinset (Finset.univ : Finset (ProperClause n k))

/-- The law of the infinite sequence `C_1, C_2, …` of independent uniform proper clauses
(sampled with replacement). Coordinate `i : ℕ` is the clause `C_{i+1}`. -/
noncomputable def seqLaw {n k : ℕ} (hk : k ≤ n) : Measure (ℕ → ProperClause n k) :=
  Measure.infinitePi (fun _ : ℕ => clauseLaw hk)

/-- `F_m = C_1 ∧ ⋯ ∧ C_m` is satisfiable (`F_0 = true`). -/
def PrefixSat {n k : ℕ} (ω : ℕ → ProperClause n k) (m : ℕ) : Prop :=
  ∃ σ : Fin n → Bool, ∀ i, i < m → ClauseSat σ (ω i)

/-- The hitting time `H_n = min {m ≥ 1 : F_m unsatisfiable}`, valued in `ℕ∞`; it is `⊤`
(not a junk `0`) if every prefix is satisfiable. -/
noncomputable def hittingTime {n k : ℕ} (ω : ℕ → ProperClause n k) : ℕ∞ :=
  ⨅ m ∈ {m : ℕ | 1 ≤ m ∧ ¬ PrefixSat ω m}, (m : ℕ∞)

/-- The capped first failure time `T_{n,B} = min {H_n, ⌊B n⌋}` (always finite). -/
noncomputable def cappedTime {n k : ℕ} (B : ℝ) (ω : ℕ → ProperClause n k) : ℕ∞ :=
  min (hittingTime ω) ((⌊B * (n : ℝ)⌋₊ : ℕ) : ℕ∞)

/-- `H_n` as a real random variable (finite almost surely, see `reading_H_finite_moments`;
`ENat.toNat` sends `⊤` to `0` only on a null set). -/
noncomputable def Hr {n k : ℕ} (ω : ℕ → ProperClause n k) : ℝ := ((hittingTime ω).toNat : ℝ)

/-- `T_{n,B}` as a real random variable. -/
noncomputable def Tr {n k : ℕ} (B : ℝ) (ω : ℕ → ProperClause n k) : ℝ :=
  ((cappedTime (n := n) (k := k) B ω).toNat : ℝ)

/-- `ℓ_k(n) = log(e n)` for `k = 3` and `1` for `k ≥ 4` (used only for `k ≥ 3`, `n ≥ k`,
so the logarithm has a positive argument). -/
noncomputable def ell (k n : ℕ) : ℝ :=
  if k = 3 then Real.log (Real.exp 1 * (n : ℝ)) else 1

/-- `U_k = log 2 / (-log(1 - 2^{-k}))`; for `k ≥ 1`, `1 - 2^{-k} ∈ (0,1)`, so the
denominator is positive. -/
noncomputable def U (k : ℕ) : ℝ :=
  Real.log 2 / (-Real.log (1 - ((2 : ℝ) ^ k)⁻¹))

/-! ## Threshold and computability notions -/

/-- `α` is a strict-side limiting satisfiability threshold for random `k`-SAT:
`P_n(⌊c n⌋) → 1` for `0 ≤ c < α` and `→ 0` for `c > α`; nothing at `c = α`. -/
def IsLimitingThreshold (k : ℕ) (α : ℝ) : Prop :=
  (∀ c : ℝ, 0 ≤ c → c < α →
      Tendsto (fun n : ℕ => P k n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
  (∀ c : ℝ, α < c →
      Tendsto (fun n : ℕ => P k n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 0))

/-- A rational `num / (den + 1)` from a pair `(num, den) : ℤ × ℕ` (the denominator is
positive by construction, so there is no division by zero). -/
noncomputable def pairToReal (q : ℤ × ℕ) : ℝ := (q.1 : ℝ) / ((q.2 : ℝ) + 1)

/-- "One finite deterministic machine which on input `r ≥ 1` halts with a rational `q_r`,
`|q_r - α| ≤ 2^{-r}`": a (Mathlib-)computable total function `ℕ → ℤ × ℕ`, read as
`r ↦ q_r = num / (den + 1)`. -/
def HasComputableApprox (α : ℝ) : Prop :=
  ∃ f : ℕ → ℤ × ℕ, Computable f ∧
    ∀ r : ℕ, 1 ≤ r → |pairToReal (f r) - α| ≤ ((2 : ℝ) ^ r)⁻¹

/-! ## Threshold paper -/

/-- Threshold paper, Theorem (thm:main). -/
theorem reading_threshold_theorem (k : ℕ) (hk : 3 ≤ k) :
    ∃ α : ℝ, 0 < α ∧
      (∀ c : ℝ, 0 ≤ c → c < α →
        Tendsto (fun n : ℕ => P k n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
      (∀ c : ℝ, α < c →
        Tendsto (fun n : ℕ => P k n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 0)) := sorry

/-- Threshold paper, abstract, first sentence: for every fixed `k ≥ 3`, random `k`-SAT has a
finite positive limiting satisfiability threshold. -/
theorem reading_threshold_abstract (k : ℕ) (hk : 3 ≤ k) :
    ∃ α : ℝ, 0 < α ∧ IsLimitingThreshold k α := sorry

/-! ## Variance paper -/

/-- Variance paper, display (eq:intro-first-moment) and the next sentence: for `n ≥ k`,
`ℙ(H_n > m) ≤ 2^n (1 - 2^{-k})^m`; hence `H_n` is a.s. finite and has finite moments. -/
theorem reading_H_finite_moments (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : k ≤ n) :
    (∀ m : ℕ, (seqLaw hn {ω | (m : ℕ∞) < hittingTime ω}).toReal ≤
        (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m) ∧
    (∀ᵐ ω ∂(seqLaw hn), hittingTime ω ≠ ⊤) ∧
    (∀ p : ℕ, MemLp (fun ω => Hr ω) (p : ENNReal) (seqLaw hn)) := sorry

/-- Variance paper, the identity `ℙ(F_m satisfiable) = ℙ(H_n > m)`, together with the
identification of this probability with the exact count `P_n(m)` used above (this second
equality is my own consistency statement linking the two encodings of the same law). -/
theorem reading_variance_identity (k : ℕ) (hk : 3 ≤ k) (n : ℕ) (hn : k ≤ n) (m : ℕ) :
    seqLaw hn {ω | PrefixSat ω m} = seqLaw hn {ω | (m : ℕ∞) < hittingTime ω} ∧
    (seqLaw hn {ω | PrefixSat ω m}).toReal = P k n m := sorry

/-- Variance paper, Theorem (thm:variance): all four inequalities. The same `c_k` serves both
lower bounds. The first conjunct records that `H_n` is a.s. finite and square integrable for
every `n ≥ k`, so that Mathlib's `variance` is the true variance (it would be `0` otherwise). -/
theorem reading_variance_theorem (k : ℕ) (hk : 3 ≤ k) :
    (∀ n : ℕ, ∀ hn : k ≤ n,
        (∀ᵐ ω ∂(seqLaw hn), hittingTime ω ≠ ⊤) ∧ MemLp (fun ω => Hr ω) 2 (seqLaw hn)) ∧
    ∃ Ck ck : ℝ, 0 < Ck ∧ 0 < ck ∧
      (∀ n : ℕ, ∀ hn : k ≤ n,
        variance (fun ω => Hr ω) (seqLaw hn) ≤ Ck * (n : ℝ) * ell k n) ∧
      (∃ N : ℕ, ∀ n : ℕ, ∀ hn : k ≤ n, N ≤ n →
        ck * (n : ℝ) ≤ variance (fun ω => Hr ω) (seqLaw hn)) ∧
      (∀ B : ℝ, 0 < B → ∃ CkB : ℝ, ∀ n : ℕ, ∀ hn : k ≤ n,
        variance (fun ω => Tr B ω) (seqLaw hn) ≤ CkB * (n : ℝ) * ell k n) ∧
      (∀ B : ℝ, U k < B → ∃ N : ℕ, ∀ n : ℕ, ∀ hn : k ≤ n, N ≤ n →
        ck * (n : ℝ) ≤ variance (fun ω => Tr B ω) (seqLaw hn)) := sorry

/-- Variance paper, abstract: "For every fixed `k ≥ 4`, `Var(H_n) = Θ_k(n)`"
(`Θ_k` read as: positive constants depending on `k`, for all sufficiently large `n`). -/
theorem reading_variance_abstract_k_ge_4 (k : ℕ) (hk : 4 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, ∀ hn : k ≤ n, N ≤ n →
      c * (n : ℝ) ≤ variance (fun ω => Hr ω) (seqLaw hn) ∧
      variance (fun ω => Hr ω) (seqLaw hn) ≤ C * (n : ℝ) := sorry

/-- Variance paper, abstract: "For `k = 3`, the variance is bounded below by a positive multiple
of `n` and above by a constant multiple of `n log n`" (for all sufficiently large `n`). -/
theorem reading_variance_abstract_k_eq_3 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, ∀ hn : 3 ≤ n, N ≤ n →
      c * (n : ℝ) ≤ variance (fun ω => Hr ω) (seqLaw hn) ∧
      variance (fun ω => Hr ω) (seqLaw hn) ≤ C * (n : ℝ) * Real.log (n : ℝ) := sorry

/-! ## Computing paper -/

/-- Computing paper, Theorem (thm:main), first sentence. -/
theorem reading_computing_theorem_first :
    ∃ α3 : ℝ, 0 < α3 ∧ ∀ a : ℝ, 0 ≤ a →
      (a < α3 → Tendsto (fun n : ℕ => p3 n ⌊a * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
      (α3 < a → Tendsto (fun n : ℕ => p3 n ⌊a * (n : ℝ)⌋₊) atTop (𝓝 0)) := sorry

/-- Computing paper, Theorem (thm:main), both sentences: the threshold `α_3` of the first
sentence is approximated by one computable map `r ↦ q_r` with `|q_r - α_3| ≤ 2^{-r}`. -/
theorem reading_computing_theorem_second :
    ∃ α3 : ℝ, 0 < α3 ∧
      (∀ a : ℝ, 0 ≤ a →
        (a < α3 → Tendsto (fun n : ℕ => p3 n ⌊a * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
        (α3 < a → Tendsto (fun n : ℕ => p3 n ⌊a * (n : ℝ)⌋₊) atTop (𝓝 0))) ∧
      HasComputableApprox α3 := sorry

/-- Computing paper, abstract, first sentence: the limiting satisfiability threshold of uniform
random 3-SAT is a computable real. -/
theorem reading_computing_abstract :
    ∃ α3 : ℝ, IsLimitingThreshold 3 α3 ∧ HasComputableApprox α3 := sorry

end ReaderA

/-
NOTES: ambiguities and choices (reader A)

1. Same model in all three papers? Yes, as far as I can read. All three: proper clauses on k
   distinct variables chosen uniformly, independent fair signs, uniform over the 2^k C(n,k)
   possibilities, clauses i.i.d. with replacement, empty formula satisfiable. The computing paper
   is the case k = 3 (8 C(n,3) clauses), so `p3 n m := P 3 n m`. The threshold paper writes
   "0 ≤ c < α_k", the computing paper "a ≥ 0 and a < α_3"; these are the same condition.

2. Variables: `Fin n`, with `i : Fin n` standing for x_{i+1}. Assignments `Fin n → Bool`
   (the text's {0,1}).

3. Proper clause: `Σ s : {s : Finset (Fin n) // s.card = k}, (s → Bool)`: an unordered set of k
   distinct variables plus a sign per variable. Its cardinality is C(n,k) * 2^k, exactly the
   text's count, so the uniform measure on this finite type is the text's law ("each of the
   2^k C(n,k) possible clauses has the same probability"). Sign convention: literal true iff
   σ v = sign v (sign `true` = positive literal); the opposite convention gives the same law by
   symmetry. Choosing unordered variable sets avoids the k! overcount of ordered tuples.

4. Formulas: `Fin m → ProperClause n k` (an ordered tuple, repetition allowed = "sampled with
   replacement"). Satisfiability: some assignment satisfies every clause; for m = 0 it holds.

5. P_n(m): defined as an exact count, Nat.card of satisfiable m-tuples divided by
   (2^k C(n,k))^m. Since the m clauses are i.i.d. uniform on a finite set of size 2^k C(n,k),
   the m-tuple is uniform on the product of size (2^k C(n,k))^m, so this ratio is exactly
   ℙ(F_{n,m} ∈ SAT). Junk: for n < k, C(n,k) = 0 and the ratio is 0/0 or 0/1; this never
   matters, since every statement uses P only through limits n → ∞ (only the tail n ≥ k
   counts) or under k ≤ n. `reading_variance_identity` records (as my own consistency claim)
   that the count equals the probability under the infinite-product law.

6. Infinite sequence: Ω = ℕ → ProperClause n k with `Measure.infinitePi` of the uniform law
   `Measure.uniformOfFinset Finset.univ` (mass 1/card on each clause; discrete σ-algebra ⊤ on
   clauses). This is a probability measure only for a nonempty clause type (lemma
   `properClause_nonempty`), otherwise it is 0 and `infinitePi` is 0, so `clauseLaw` and `seqLaw` take a proof `k ≤ n`, and every
   statement about H_n or T_{n,B} quantifies over `n` together with `hn : k ≤ n` (as in the
   text "(n ≥ k)"). Coordinate i is C_{i+1}; F_m uses coordinates 0, …, m-1.

7. H_n = min{m ≥ 1 : F_m unsat}: valued in ℕ∞ as an iInf, which is ⊤ on an empty set (no
   `Nat.find`/`sInf ∅ = 0` junk). Since F_0 is satisfiable, "m ≥ 1" changes nothing but is kept.
   For the variance I use Mathlib's `variance` of `((H_n).toNat : ℝ)`. Two junk risks: (a) `ENat.toNat ⊤ = 0`, harmless once H_n < ⊤ a.s.; (b) `variance` is 0 for a non-L² variable. Both are excluded
   by conclusions I state: `reading_H_finite_moments` (the text's first-moment display and "a.s.
   finite with finite moments") and the first conjunct of `reading_variance_theorem` (a.s.
   finite, MemLp 2). I chose the infinite product rather than a tail-sum formula for Var(H_n)
   because it is the literal object; the tail identity ℙ(H_n > m) = P_n(m) is stated separately.

8. T_{n,B} = min{H_n, ⌊B n⌋}: B > 0 in the text, so B n ≥ 0 and `Nat.floor` is the true floor.
   It is finite everywhere, so its `toNat` cast has no junk and is bounded (in L²).

9. ℓ_k(n) = log(e n) for k = 3 and 1 for k ≥ 4: `Real.log (exp 1 * n)` with n ≥ k ≥ 3 > 0, so
   the argument is positive. U_k = log 2 / (−log(1 − 2^{-k})): 1 − 2^{-k} ∈ (0,1), so the
   denominator is positive (no division by zero, no log of non-positive).

10. Quantifier structure of the variance Theorem: ∃ C_k, c_k > 0 with (i) Var(H_n) ≤ C_k n ℓ_k(n)
    for all n ≥ k; (ii) Var(H_n) ≥ c_k n for all n ≥ N (N depending on k); (iii) for every
    B > 0 there is a real C_{k,B} (text: "< ∞", no sign required) with Var(T_{n,B}) ≤
    C_{k,B} n ℓ_k(n) for all n ≥ k; (iv) for every B > U_k there is N (depending on k, B) with
    Var(T_{n,B}) ≥ c_k n for n ≥ N, with the SAME c_k as in (ii) (the text says "Var(T_{n,B})
    ≥ c_k n", reusing the symbol). B > U_k already forces B > 0.

11. Abstract "Var(H_n) = Θ_k(n) for k ≥ 4": read as two-sided bounds with positive constants
    depending on k, for all sufficiently large n. The k = 3 sentence: c n ≤ Var(H_n) ≤
    C n log n eventually (log n > 0 for n ≥ 3). The companion-paper sharpening to Θ(n) and
    the "clipping" sentence of the abstract are not formalized (not asked; not proved here).

12. Floors ⌊c n⌋, ⌊a n⌋: `Nat.floor` of c * n, only used with c ≥ 0 (case c < α has
    hypothesis 0 ≤ c; case c > α has c > α > 0 in the theorems), so no floor of a negative.
    In `IsLimitingThreshold` alone α is arbitrary, but it is always used with 0 < α.

13. Threshold: "α_k ∈ (0, ∞)" = a real α with 0 < α. Nothing is asserted at c = α. Limits are
    `Tendsto … atTop (𝓝 _)`, not `limUnder`, so existence of the limit is part of the claim.

14. Computability: "one finite deterministic Turing machine, input 1^r, halts with rational
    q_r, |q_r − α_3| ≤ 2^{-r}, no oracle/advice" is written as ∃ f : ℕ → ℤ × ℕ with Mathlib's
    `Computable f` (partial recursive w.r.t. the standard `Primcodable` encodings of ℕ, ℤ and
    pairs; total since f is a function, i.e. the machine halts on every input), read as
    q_r = num / (den + 1). Pairs (ℤ, ℕ) are used instead of ℚ to avoid relying on the less
    standard `Primcodable ℚ` instance (it exists via `Denumerable ℚ`) and to avoid x/0 = 0:
    the denominator den + 1 is positive. Unary input 1^r versus a natural-number input r:
    the conversion is computable, so the notions agree. Mathlib's `Computable` is the
    partial-recursive-function notion, equivalent by Church–Turing/standard simulation to
    Turing-machine computability. The bound is only required for r ≥ 1, as in the text.
    The theorem's second sentence refers to the α_3 of the first; I state the two sentences
    jointly (`reading_computing_theorem_second`) with a single α_3, and the first sentence
    alone separately. Since the threshold is unique
    (two thresholds would give opposite limits between them), ∃ is the same as "the".

15. Computing abstract, first sentence: ∃ α with `IsLimitingThreshold 3 α` and a computable
    approximation; "the" threshold is unique as remarked in the text, so ∃ is faithful.
-/

-- ===== reader B: runs/2026-12-02T1628Z/O/ksat/B/reading.lean

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace ReaderB

/-! Blind reading B of O114 (random k-SAT). See the comment block at the end. -/

/-- Variables are `Fin n` (x_1,…,x_n are `0,…,n-1`); a literal is `(i, b)`: variable `i` with
sign `b` (`true` = positive literal, `false` = negated). A proper `k`-clause is a set of `k`
literals on `k` distinct variables: `s.card = k` and the set of variables has `k` elements.
There are exactly `2^k * C(n,k)` of them. -/
def Clause (n k : ℕ) : Type := {s : Finset (Fin n × Bool) // s.card = k ∧ (s.image Prod.fst).card = k}

instance (n k : ℕ) : Fintype (Clause n k) := by unfold Clause; infer_instance

instance (n k : ℕ) : MeasurableSpace (Clause n k) := ⊤

/-- An assignment gives each variable a Boolean value. -/
abbrev Assignment (n : ℕ) := Fin n → Bool

/-- The clause is true under `a`: some literal `(i,b)` has `a i = b`. -/
def Clause.Holds {n k : ℕ} (a : Assignment n) (C : Clause n k) : Prop :=
  ∃ l ∈ C.1, a l.1 = l.2

/-- A CNF formula of `m` clauses (an `m`-tuple) is satisfiable; `m = 0` gives `True`. -/
def SatTuple {n k m : ℕ} (F : Fin m → Clause n k) : Prop :=
  ∃ a : Assignment n, ∀ j, (F j).Holds a

/-- The first `m` clauses of an infinite clause sequence are simultaneously satisfiable. -/
def SatPrefix {n k : ℕ} (ω : ℕ → Clause n k) (m : ℕ) : Prop :=
  ∃ a : Assignment n, ∀ j < m, (ω j).Holds a

open scoped Classical in
/-- `P_n(m)`: exact count of `m`-tuples of proper clauses that are satisfiable, divided by
`(2^k C(n,k))^m`. Equal to the probability for i.i.d. uniform clauses (uniform on the finite
product). For `n < k` the denominator is `0^m` and the value is junk; never used there. -/
noncomputable def P (n k m : ℕ) : ℝ :=
  (Fintype.card {F : Fin m → Clause n k // SatTuple F} : ℝ) / (Fintype.card (Clause n k) : ℝ) ^ m

/-- Uniform probability measure on proper clauses (a probability measure when `n ≥ k`). -/
noncomputable def clauseLaw (n k : ℕ) : Measure (Clause n k) :=
  (Fintype.card (Clause n k) : ℝ≥0∞)⁻¹ • Measure.count

/-- The i.i.d. clause sequence `C_1, C_2, …` (indexed from 0): product measure on `ℕ → Clause n k`. -/
noncomputable def clauseSeq (n k : ℕ) : Measure (ℕ → Clause n k) :=
  Measure.infinitePi (fun _ : ℕ => clauseLaw n k)

/-- Hitting time `H_n = min {m ≥ 1 : F_m unsatisfiable}`. `sInf` of an empty set would be `0`,
but that happens only on a null set (see comments). -/
noncomputable def H (n k : ℕ) (ω : ℕ → Clause n k) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ ¬ SatPrefix ω m}

/-- `T_{n,B} = min {H_n, ⌊Bn⌋}`; floor of the nonnegative `B*n` (we always take `B > 0`). -/
noncomputable def T (n k : ℕ) (B : ℝ) (ω : ℕ → Clause n k) : ℕ :=
  min (H n k ω) ⌊B * n⌋₊

/-- Variance of `H_n`. -/
noncomputable def varH (n k : ℕ) : ℝ := variance (fun ω => (H n k ω : ℝ)) (clauseSeq n k)

/-- Variance of `T_{n,B}`. -/
noncomputable def varT (n k : ℕ) (B : ℝ) : ℝ := variance (fun ω => (T n k B ω : ℝ)) (clauseSeq n k)

/-- `α` is the limiting threshold for `k`-SAT: positive, strict-side limits, nothing at `c = α`. -/
def IsThreshold (k : ℕ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ c : ℝ, 0 ≤ c →
    (c < α → Tendsto (fun n : ℕ => P n k ⌊c * n⌋₊) atTop (𝓝 1)) ∧
    (α < c → Tendsto (fun n : ℕ => P n k ⌊c * n⌋₊) atTop (𝓝 0))

/-- `ℓ_k(n)`. -/
noncomputable def ell (k n : ℕ) : ℝ := if k = 3 then Real.log (Real.exp 1 * n) else 1

/-- `U_k = log 2 / (-log (1 - 2^{-k}))`. -/
noncomputable def U (k : ℕ) : ℝ := Real.log 2 / (-Real.log (1 - (2 : ℝ)⁻¹ ^ k))

/-- Sanity: `P_n(m) = Pr(H_n > m)` for `n ≥ k` (same law as the prefix of the infinite sequence). -/
theorem readingIdentity (n k m : ℕ) (hk : 3 ≤ k) (hn : k ≤ n) :
    P n k m = ((clauseSeq n k) {ω | m < H n k ω}).toReal := sorry

/-! ### Threshold paper -/

theorem readingThresholdTheorem (k : ℕ) (hk : 3 ≤ k) : ∃ α : ℝ, IsThreshold k α := sorry

/-- Abstract: "has a finite positive limiting satisfiability threshold" (unique, hence "the"). -/
theorem readingThresholdAbstract (k : ℕ) (hk : 3 ≤ k) : ∃! α : ℝ, IsThreshold k α := sorry

/-! ### Variance paper -/

theorem readingVarianceTheorem (k : ℕ) (hk : 3 ≤ k) :
    ∃ Ck ck : ℝ, 0 < Ck ∧ 0 < ck ∧
      (∀ n : ℕ, k ≤ n → MeasureTheory.MemLp (fun ω => (H n k ω : ℝ)) 2 (clauseSeq n k)) ∧
      (∀ n : ℕ, k ≤ n → varH n k ≤ Ck * n * ell k n) ∧
      (∃ N : ℕ, ∀ n ≥ N, ck * n ≤ varH n k) ∧
      (∀ B : ℝ, 0 < B → ∃ CkB : ℝ, ∀ n : ℕ, k ≤ n → varT n k B ≤ CkB * n * ell k n) ∧
      (∀ B : ℝ, U k < B → ∃ N : ℕ, ∀ n ≥ N, ck * n ≤ varT n k B) := sorry

/-- Abstract: for every fixed `k ≥ 4`, `Var(H_n) = Θ_k(n)`. -/
theorem readingVarianceAbstractK4 (k : ℕ) (hk : 4 ≤ k) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, c * n ≤ varH n k ∧ varH n k ≤ C * n := sorry

/-- Abstract, `k = 3`: lower bound a positive multiple of `n`, upper bound a multiple of `n log n`. -/
theorem readingVarianceAbstractK3 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧
      ∀ n ≥ N, c * n ≤ varH n 3 ∧ varH n 3 ≤ C * n * Real.log n := sorry

/-! ### Computing paper -/

/-- First sentence of the theorem: the 3-SAT threshold exists (`a ≥ 0` real, `p(n,⌊an⌋)`). -/
theorem readingComputingFirst : ∃ α : ℝ, IsThreshold 3 α := sorry

/-- The full theorem: the same `α_3` is approximated by a computable `ℕ → ℚ`, `r ≥ 1`. -/
theorem readingComputingTheorem :
    ∃ α : ℝ, IsThreshold 3 α ∧
      ∃ q : ℕ → ℚ, Computable q ∧ ∀ r : ℕ, 1 ≤ r → |(q r : ℝ) - α| ≤ (2 : ℝ)⁻¹ ^ r := sorry

/-- Abstract: the threshold is a computable real. -/
theorem readingComputingAbstract :
    ∃ α : ℝ, IsThreshold 3 α ∧ ∃ q : ℕ → ℚ, Computable q ∧ ∀ r : ℕ, |(q r : ℝ) - α| ≤ (2 : ℝ)⁻¹ ^ r := sorry

/-!
Ambiguities and choices.
* Model: the three papers use the same model (uniform proper clause, independent, with replacement);
  I see no difference. Variables `Fin n`; a clause is a Finset of k literals `(i, sign)` on k distinct
  variables, so there are exactly 2^k C(n,k) of them; a clause is true if some literal is true.
* P_n(m): defined as an exact count over m-tuples divided by (card Clause)^m. This is the law of
  F_{n,m} since i.i.d. uniform on a finite type is uniform on the product. `readingIdentity` links it
  to the infinite sequence. For n < k the value is junk (0/0); only n ≥ k is used where it matters
  (limits n → ∞; variance statements require n ≥ k or n ≥ N).
* Infinite sequence: `Measure.infinitePi` of the uniform measure (card⁻¹ • count) on `ℕ → Clause n k`,
  indexed from 0 (C_{j+1} is `ω j`). H_n uses `sInf` on ℕ; the set is empty only if all prefixes are
  satisfiable, a null event for n ≥ k (first-moment bound in the text), so the junk value 0 is on a null
  set. Var(H_n) is Mathlib's `variance`; to rule out the junk value for non-integrable variables the
  variance theorem includes `MemLp H 2` for n ≥ k. T_{n,B} is bounded, hence integrable.
* ⌊cn⌋ is `Nat.floor` of the nonnegative real c*n (c ≥ 0, B > 0), no negative floors. ℕ subtraction is
  not used. ℓ_k(n) = log(e n) for k = 3, uses n ≥ k ≥ 3 > 0 so no log of non-positives; `U k` has
  denominator -log(1-2^-k) > 0. Abstract k=3 uses `Real.log n` for n ≥ N ≥ 2.
* Quantifiers in the variance theorem: C_k, c_k are fixed first (c_k shared by the H and T lower
  bounds, as in the text "also Var(T) ≥ c_k n"); C_{k,B} depends on B; the T lower bound is for
  every B > U_k with N depending on k, B. Upper bounds for all n ≥ k, lower for n ≥ N.
* Threshold: α real with 0 < α; limits along n ∈ ℕ via `Tendsto … atTop`; no claim at c = α. The
  abstract version uses ∃! (the computing text notes the strict-side limits determine α).
* Computability: `Computable (q : ℕ → ℚ)` (Mathlib, via Primcodable ℚ) = partial recursive total
  function = Turing computable by Church–Turing; the text's input 1^r, r ≥ 1, is the number r. The
  accuracy 2^{-r} is `(2:ℝ)⁻¹ ^ r`. The theorem ties the computable q to the same α as the limits.
  The abstract version quantifies over all r (r = 0 follows from r = 1 by q 0 := q 1 modification
  being computable; harmless, though not literally the text).
* No oracle/advice: ruled out because `Computable` has none.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T1628Z/O/ksat/C/reading.lean

/-!
Reading of the O114 excerpts on random k-SAT: the limiting threshold for every k >= 3,
the variance of the hitting time, and computability of the 3-SAT threshold.
Definitions are written from the source excerpts. Only the reading theorems carry `sorry`.
-/

open Filter Topology

namespace ReaderC

/-! ### Model -/

/-- A literal on the variable set `Fin n`: a pair (i, s). The literal is the variable at
index `i` when `s = true` and its negation when `s = false`. -/
abbrev Lit (n : ℕ) : Type := Fin n × Bool

/-- A Boolean assignment: each variable index gets a value (`Bool`). -/
abbrev Assign (n : ℕ) : Type := Fin n → Bool

/-- A literal is true under an assignment when the assigned value of its variable equals its sign. -/
def LitTrue {n : ℕ} (σ : Assign n) (l : Lit n) : Prop :=
  σ l.1 = l.2

/-- A clause with k literals (a disjunction) is satisfied when some literal is true. -/
def ClauseSat {n k : ℕ} (σ : Assign n) (c : Fin k → Lit n) : Prop :=
  ∃ i : Fin k, LitTrue σ (c i)

/-- The finite set of proper k-clauses on n variables: k literals on pairwise distinct
variables (signs are arbitrary). Its cardinality is 2^k * C(n,k). -/
def properClauses (n k : ℕ) : Finset (Fin k → Lit n) :=
  Finset.univ.filter (fun c : Fin k → Lit n => ∀ i j : Fin k, i ≠ j → (c i).1 ≠ (c j).1)

/-- An m-tuple of clauses, read as the conjunction F_{n,m}, is satisfiable. -/
def FormulaSat {n k m : ℕ} (G : Fin m → Fin k → Lit n) : Prop :=
  ∃ σ : Assign n, ∀ i : Fin m, ClauseSat σ (G i)

/- P_n(m) as an exact finite count: the number of m-tuples of proper k-clauses whose
conjunction is satisfiable, divided by (number of proper clauses)^m. This is
P(F_{n,m} satisfiable) for i.i.d. uniform proper clauses, since each m-tuple has probability
(2^k C(n,k))^{-m} under the product law. Only meaningful for n >= k (else the denominator is 0). -/
open Classical in
/-- P_n(m): see the comment above. -/
noncomputable def Pn (n k m : ℕ) : ℝ :=
  (((Fintype.piFinset (fun _ : Fin m => properClauses n k)).filter
      (fun G => FormulaSat G)).card : ℝ) / ((properClauses n k).card : ℝ) ^ m

/-! ### Hitting time, its mean and variance, and the capped time

Since F_0 is true and the prefix coupling makes satisfiability monotone decreasing in m,
{H_n > m} = {F_{n,m} satisfiable}, so P(H_n > m) = P_n(m). The mean and second moment of the
nonnegative integer variable H_n are then given by tail sums, and Var is defined from them.
-/

/-- E H_n = sum over m >= 0 of P(H_n > m). -/
noncomputable def meanH (n k : ℕ) : ℝ :=
  ∑' m : ℕ, Pn n k m

/-- E H_n^2 = sum over m >= 0 of (2m+1) P(H_n > m). -/
noncomputable def secondMomentH (n k : ℕ) : ℝ :=
  ∑' m : ℕ, (2 * (m : ℝ) + 1) * Pn n k m

/-- Var(H_n) = E H_n^2 - (E H_n)^2, computed from the tail probabilities. -/
noncomputable def varH (n k : ℕ) : ℝ :=
  secondMomentH n k - (meanH n k) ^ 2

/-- Var(T_{n,B}) for T_{n,B} = min{H_n, floor(Bn)}: P(T > m) = P(H > m) for m < floor(Bn)
and 0 otherwise, so the moments are finite sums over m < floor(Bn). -/
noncomputable def varT (n k : ℕ) (B : ℝ) : ℝ :=
  (∑ m ∈ Finset.range ⌊B * (n : ℝ)⌋₊, (2 * (m : ℝ) + 1) * Pn n k m)
    - (∑ m ∈ Finset.range ⌊B * (n : ℝ)⌋₊, Pn n k m) ^ 2

/-- ell_k(n): log(e n) for k = 3 and 1 for k >= 4. -/
noncomputable def ell (k n : ℕ) : ℝ :=
  if k = 3 then Real.log (Real.exp 1 * (n : ℝ)) else 1

/-- U_k = log 2 / (-log(1 - 2^{-k})). -/
noncomputable def U (k : ℕ) : ℝ :=
  Real.log 2 / (-Real.log (1 - (1 / 2 : ℝ) ^ k))

/-! ### Reading theorems -/

/-- Threshold paper, Theorem (thm:main): for each fixed k >= 3 there is alpha in (0, infinity)
with P_n(floor(cn)) -> 1 for 0 <= c < alpha and -> 0 for c > alpha. Nothing is claimed at
c = alpha. -/
theorem reading_threshold_theorem (k : ℕ) (hk : 3 ≤ k) :
    ∃ α : ℝ, 0 < α ∧
      (∀ c : ℝ, 0 ≤ c → c < α → Tendsto (fun n : ℕ => Pn n k ⌊c * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
      (∀ c : ℝ, α < c → Tendsto (fun n : ℕ => Pn n k ⌊c * (n : ℝ)⌋₊) atTop (𝓝 0)) := by
  sorry

/-- Threshold paper, abstract, first sentence: for every fixed k >= 3 random k-SAT has a finite
positive limiting satisfiability threshold (the same shape as the theorem). -/
theorem reading_threshold_abstract :
    ∀ k : ℕ, 3 ≤ k →
      ∃ α : ℝ, 0 < α ∧
        (∀ c : ℝ, 0 ≤ c → c < α → Tendsto (fun n : ℕ => Pn n k ⌊c * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
        (∀ c : ℝ, α < c → Tendsto (fun n : ℕ => Pn n k ⌊c * (n : ℝ)⌋₊) atTop (𝓝 0)) := by
  sorry

/-- Variance paper, Theorem (thm:variance), uncapped and the lower-bound part for the capped
time. There are constants C, c > 0 (depending on k) such that
Var(H_n) <= C n ell_k(n) for n >= k; Var(H_n) >= c n for all sufficiently large n; and for every
B > U_k, Var(T_{n,B}) >= c n for all sufficiently large n (same c). -/
theorem reading_variance_theorem (k : ℕ) (hk : 3 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ n : ℕ, k ≤ n → varH n k ≤ C * (n : ℝ) * ell k n) ∧
      (∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ varH n k) ∧
      (∀ B : ℝ, U k < B → ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ varT n k B) := by
  sorry

/-- Variance paper, Theorem (thm:variance), capped upper bound: for every fixed B > 0 there is
C_{k,B} < infinity with Var(T_{n,B}) <= C_{k,B} n ell_k(n) for n >= k. -/
theorem reading_variance_capped_upper (k : ℕ) (hk : 3 ≤ k) :
    ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
      ∀ n : ℕ, k ≤ n → varT n k B ≤ C * (n : ℝ) * ell k n := by
  sorry

/-- Variance paper, abstract, sentence for k >= 4: Var(H_n) = Theta_k(n), i.e. two-sided
linear bounds for all sufficiently large n. -/
theorem reading_variance_abstract_k4 :
    ∀ k : ℕ, 4 ≤ k →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ≤ varH n k ∧ varH n k ≤ C * (n : ℝ) := by
  sorry

/-- Variance paper, abstract, sentence for k = 3: Var(H_n) is bounded below by a positive
multiple of n and above by a constant multiple of n log n (for large n). -/
theorem reading_variance_abstract_k3 :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ≤ varH n 3 ∧ varH n 3 ≤ C * (n : ℝ) * Real.log (n : ℝ) := by
  sorry

/-- Variance paper, abstract, clipping sentence: the same upper bounds hold for the capped time
after clipping at any fixed positive multiple of n. -/
theorem reading_variance_abstract_clipping :
    ∀ k : ℕ, 3 ≤ k →
      ∀ B : ℝ, 0 < B → ∃ C : ℝ, 0 < C ∧
        ∀ n : ℕ, k ≤ n → varT n k B ≤ C * (n : ℝ) * ell k n := by
  sorry

/-- Computing paper, Theorem (thm:main): there is alpha_3 in (0, infinity) with the strict-side
limits for p(n, floor(an)) (real a >= 0), and there is a computable f : N -> Q with
|f r - alpha_3| <= 2^{-r} for every r >= 1. The same alpha appears in both parts; it is unique
because the strict-side limits determine it. -/
theorem reading_computing_theorem :
    ∃ α : ℝ, 0 < α ∧
      (∀ a : ℝ, 0 ≤ a → a < α → Tendsto (fun n : ℕ => Pn n 3 ⌊a * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
      (∀ a : ℝ, α < a → Tendsto (fun n : ℕ => Pn n 3 ⌊a * (n : ℝ)⌋₊) atTop (𝓝 0)) ∧
      ∃ f : ℕ → ℚ, Computable f ∧
        ∀ r : ℕ, 1 ≤ r → |(f r : ℝ) - α| ≤ (1 / 2 : ℝ) ^ r := by
  sorry

/-- Computing paper, abstract, first sentence: the limiting satisfiability threshold of random
3-SAT is a computable real. Written as: the same threshold property plus a computable
approximation with error 2^{-r} for every r : N. -/
theorem reading_computing_abstract :
    ∃ α : ℝ, 0 < α ∧
      (∀ a : ℝ, 0 ≤ a → a < α → Tendsto (fun n : ℕ => Pn n 3 ⌊a * (n : ℝ)⌋₊) atTop (𝓝 1)) ∧
      (∀ a : ℝ, α < a → Tendsto (fun n : ℕ => Pn n 3 ⌊a * (n : ℝ)⌋₊) atTop (𝓝 0)) ∧
      ∃ f : ℕ → ℚ, Computable f ∧
        ∀ r : ℕ, |(f r : ℝ) - α| ≤ (1 / 2 : ℝ) ^ r := by
  sorry

end ReaderC

/-
AMBIGUITIES AND CHOICES

Model (same in all three excerpts; I see no difference among them).
- Variables are x_1..x_n, indexed by Fin n (x_1 is index 0). Literals are pairs (index, sign),
  sign true = positive literal. Assignments are Fin n -> Bool.
- A proper k-clause is a function Fin k -> Lit n whose k variable indices are pairwise distinct.
  Signs are unrestricted, so each proper clause is one of the 2^k C(n,k) tuples. The uniform law
  is written as the uniform distribution over the finite set properClauses n k (counting
  measure), with cardinality 2^k C(n,k). I did not prove that cardinality in Lean; no theorem
  depends on it.
- Clauses are sampled with replacement: an m-tuple of clauses is a function Fin m -> clause.
  Independence of clauses is encoded by the product law: each m-tuple has probability N^{-m}
  where N = card (properClauses n k).
- P_n(m) is the exact count (filter of Fintype.piFinset over satisfiable tuples) divided by N^m.
  This equals P(F_{n,m} satisfiable) under the i.i.d. product law. I did not build an infinite
  product probability space (MeasureTheory.Measure.infinitePi) because the statements only need
  the tail probabilities.
- Empty formula (m = 0) is satisfiable (the empty tuple has a witness assignment), so P_n(0) = 1
  for n >= k, matching P_n(0) = 1 in the text.
- Satisfiability of F_m as a function of the infinite sequence: the text's H_n = min{m >= 1 :
  F_m unsatisfiable} is not formalized as a Nat.find. The identity P(H_n > m) = P_n(m) is used as
  the definition of the tail function (justified: F_m satisfiable iff every prefix of length
  at most m is satisfiable, by monotonicity of the conjunction).

Junk values and guards.
- n < k: properClauses n k is empty, so N = 0 and Pn n k m divides by 0 for m >= 1 (Lean gives
  0 there). Every statement uses n >= k, or atTop, so none depends on these values.
- Tail sums: meanH and secondMomentH use tsum. They equal the true sums because
  P_n(m) <= 2^n (1 - 2^{-k})^m is summable (the first-moment bound), so tsum is not junk for n >= k.
- Var(H_n) is defined as E H^2 - (E H)^2 from tail sums, not via Mathlib's ProbabilityTheory.variance
  (which is junk for non-integrable variables). Finiteness is again from the first-moment bound.
- The capped time T_{n,B} = min{H, floor(Bn)} has P(T > m) = P(H > m) * 1[m < floor(Bn)], so its
  moments are finite sums over Finset.range floor(Bn). Here floor is Nat.floor, which equals the
  mathematical floor for the nonnegative quantity Bn (B > 0, n >= 0). For B <= 0 the range is empty
  and varT is 0; the statements assume B > 0 or B > U_k.
- Real.log is used only at positive arguments: log(e n) with n >= k >= 3, log n with n >= 1 (in the
  eventually statements; log 0 = 0 in Lean, but only finitely many n are affected and the claims are
  eventually), log 2 and log(1 - 2^{-k}) with 0 < 1 - 2^{-k} < 1 so U_k is a positive quotient.
- ell_k(n) is log(e n) for k = 3 (Real.log (exp 1 * n)) and 1 for k >= 4. The text's log is the natural log.
- floor(cn) with real c: Nat.floor (c * n), valid since c >= 0 in the strict side (c > alpha > 0 in
  the second limit; c >= 0 in the first).

Quantifiers.
- "for every fixed k >= 3": k is a universally quantified hypothesis, the constants come after it.
- "there are constants C_k, c_k > 0": the existential over C, c comes after k. I kept one C and one c
  for H (upper and lower) and the lower bound for T with B > U_k, as in the text ("c_k" reused).
  The text's C_{k,B} is a separate theorem (reading_variance_capped_upper) with its own existential
  after B.
- "for all sufficiently large n": Filter.Eventually (∀ᶠ n in atTop).
- "for n >= k": explicit hypothesis k <= n.
- "for every fixed B > 0": ∀ B, 0 < B -> ∃ C.
- "B > U_k": ∀ B, U k < B -> eventually.
- "Theta_k(n)" (abstract): both bounds with constants c, C > 0 eventually (same as the variance theorem,
  but stated for every fixed k >= 4 with eventual two-sided bounds).
- Abstract k = 3 sentence: "above by a constant multiple of n log n" is formalized as n * Real.log n, not
  n * ell_3(n). These agree up to constants for large n.
- Abstract clipping sentence: same statement as the capped upper bound, restated for the abstract.

Threshold.
- P_n(floor(cn)) -> 1 for 0 <= c < alpha, -> 0 for c > alpha. The c = alpha case is absent, as in the text.
  The real-valued P_n is the count divided by N^m, so Tendsto to (𝓝 1) and (𝓝 0) in ℝ.
- alpha in (0, infinity): alpha is a real with 0 < alpha (reals are finite).
- The abstract threshold sentence has the same content as the theorem; I wrote it separately.

Computing.
- p(n,m) with real density a: the computing paper uses p(n, floor(an)) with real a >= 0. I used
  Pn n 3 (Nat.floor (a * n)) with the same clause model (k = 3). For a >= 0 Nat.floor is the floor.
- "one finite deterministic Turing machine ... on input 1^r halts with q_r with |q_r - alpha_3| <= 2^{-r}":
  written as a total computable function f : N -> Q (Mathlib's Computable, for Primcodable domain and
  codomain; ℕ and ℚ have Primcodable instances via Denumerable/Encodable), with the approximation
  property for r >= 1. Mathlib's Computable is equivalent to a total partial-recursive function, i.e. a
  Turing machine that halts on every input. Unary versus binary encoding of r changes only running time, not
  computability; the text states no efficiency bound, so none is needed. The text's "rational q_r" is
  the value f r in ℚ.
- "one machine" versus "one function": the function f is a single total computable function, which
  is the content of "one finite machine" (the machine does not get any advice or oracle).
- The machine sentence and the first sentence share the same alpha. The existential over alpha is
  harmless because the strict-side limits determine alpha uniquely (two different constants would
  give opposite limits at a density between them).
- Abstract's "computable real" is written with ∀ r : ℕ (including r = 0, where the bound is at most 1).
  This is equivalent to the r >= 1 form: from f with the r >= 1 bound, g r := f (r + 1) satisfies
  |g r - alpha| <= 2^{-(r+1)} <= 2^{-r}, and g is computable.
- The abstract's "limiting satisfiability threshold ... computable real" is formalized as the
  same threshold property plus the computable approximation.

Sources and dependencies.
- Only the three excerpts and the brief were read; nothing else in the repository was used.
- Macros \PP, \Prob (probability), \EE, \E (expectation), \Var (variance), \sat (satisfiable),
  \binom were interpreted as stated in the brief; \sat is the set of satisfiable formulas, which is
  encoded by FormulaSat (and Pn counts its tuples).
-/
