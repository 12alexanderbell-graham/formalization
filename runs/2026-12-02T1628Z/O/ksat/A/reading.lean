import Mathlib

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
