import Mathlib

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
