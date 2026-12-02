import Mathlib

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
