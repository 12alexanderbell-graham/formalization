import Mathlib

/-! Target O, run 2026-12-02T0628Z: readers A, B, C of triremoval, concatenated verbatim (only the repeated `import Mathlib` removed). -/

-- ===== reader A: runs/2026-12-02T0628Z/O/triremoval/A/reading.lean

/-!
# Blind reading (reader A): the sharp terminal leave in random triangle removal

The uniform triangle-removal process from `K_n` as a Markov chain on edge sets, its law on
trajectories, the terminal leave `F_n`, and Theorem 1.1 (the `L²` convergence and the two
"in particular" statements).
-/

namespace ReaderA

open Finset Filter Topology

/-- Edge sets of simple graphs on the vertex set `Fin n`. -/
abbrev EdgeSet (n : ℕ) := Finset (Sym2 (Fin n))

/-- The edge set of the complete graph `K_n`: all non-diagonal unordered pairs. -/
def completeEdges (n : ℕ) : EdgeSet n := univ.filter (fun e => ¬ e.IsDiag)

/-- The three edges of a triangle `t` (a 3-element vertex set). -/
def triEdges {n : ℕ} (t : Finset (Fin n)) : EdgeSet n := t.sym2.filter (fun e => ¬ e.IsDiag)

/-- The triangles whose three edges are all present in `E`. -/
def triangles {n : ℕ} (E : EdgeSet n) : Finset (Finset (Fin n)) :=
  (univ.powersetCard 3).filter (fun t => triEdges t ⊆ E)

/-- The uniform distribution on a nonempty finite set `s`: mass `1 / #s` on each element of `s`. -/
noncomputable def uniformOn {α : Type*} (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  exact PMF.ofFinset (fun a => if a ∈ s then ((s.card : ENNReal))⁻¹ else 0) s
    (by
      rw [Finset.sum_congr rfl (fun a ha => ite_eq_left ha), Finset.sum_const, nsmul_eq_mul]
      exact ENNReal.mul_inv_cancel (by simpa using hs.ne_empty) (ENNReal.natCast_ne_top _))
    (fun a ha => ite_eq_right ha)

/-- One step of the process: if a triangle remains, choose one uniformly among the triangles
whose three edges are present and delete its three edges; otherwise stay put (stopped). -/
noncomputable def step {n : ℕ} (E : EdgeSet n) : PMF (EdgeSet n) :=
  if h : (triangles E).Nonempty then
    (uniformOn (triangles E) h).map (fun t => E \ triEdges t)
  else PMF.pure E

/-- Law of the first `k` steps of the chain started at `E`: a trajectory
`(X₀, X₁, …, X_k)` with `X₀ = E`. -/
noncomputable def trajectory {n : ℕ} : (k : ℕ) → EdgeSet n → PMF (Fin (k + 1) → EdgeSet n)
  | 0, E => PMF.pure (fun _ => E)
  | k + 1, E => (step E).bind (fun E' =>
      (trajectory k E').map (fun ω => (Fin.cons E ω : Fin (k + 2) → EdgeSet n)))

/-- Number of steps observed: `C(n,2)` bounds the number of edges, and each effective step
removes three edges, so the process has stopped by this time. -/
def horizon (n : ℕ) : ℕ := n.choose 2

/-- Sample space of the process from `K_n` (trajectories up to the horizon). -/
abbrev Traj (n : ℕ) := Fin (horizon n + 1) → EdgeSet n

/-- The law of the uniform triangle-removal process started from `K_n`. -/
noncomputable def removalProcess (n : ℕ) : PMF (Traj n) :=
  trajectory (horizon n) (completeEdges n)

/-- The terminal leave `F_n`: the number of edges of the terminal graph. -/
def F (n : ℕ) (ω : Traj n) : ℕ := (ω (Fin.last _)).card

/-- Expectation of a real random variable on a finite sample space under a PMF
(a finite sum; no integrability issue). -/
noncomputable def expect {Ω : Type*} [Fintype Ω] (P : PMF Ω) (g : Ω → ℝ) : ℝ :=
  ∑ ω, (P ω).toReal * g ω

/-- Probability of an event on a finite sample space under a PMF. -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (P : PMF Ω) (S : Ω → Prop) : ℝ := by
  classical exact ∑ ω ∈ univ.filter S, (P ω).toReal

/-- The normalised leave `F_n / n^{3/2}`. -/
noncomputable def normLeave (n : ℕ) (ω : Traj n) : ℝ :=
  (F n ω : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2)

/-- The limiting constant `1 / (2 √2)`. -/
noncomputable def c₀ : ℝ := 1 / (2 * Real.sqrt 2)

/-- Theorem 1.1: `E[(F_n / n^{3/2} - 1/(2√2))²] → 0`. -/
theorem reading_L2 :
    Tendsto (fun n : ℕ => expect (removalProcess n) (fun ω => (normLeave n ω - c₀) ^ 2))
      atTop (𝓝 0) := sorry

/-- Theorem 1.1, in particular: `F_n / n^{3/2} → 1/(2√2)` in probability. -/
theorem reading_in_probability :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ => prob (removalProcess n) (fun ω => ε < |normLeave n ω - c₀|))
        atTop (𝓝 0) := sorry

/-- Theorem 1.1, in particular: `E F_n / n^{3/2} → 1/(2√2)`. -/
theorem reading_expectation :
    Tendsto (fun n : ℕ => expect (removalProcess n) (fun ω => (F n ω : ℝ)) /
      (n : ℝ) ^ ((3 : ℝ) / 2)) atTop (𝓝 c₀) := sorry

end ReaderA

/-
Ambiguities and choices (reader A):

1. The process. "Begin with K_n. At each step, choose uniformly from the triangles whose three
   edges are still present, and delete those edges. Stop when no triangle remains." I model the
   state as the current edge set (`Finset (Sym2 (Fin n))`), a triangle as a 3-element vertex
   set, and one step as: uniform choice (`uniformOn`, my own uniform PMF on a nonempty finset,
   since this Mathlib has no PMF version) among the triangles all of whose
   three edges are present, followed by deleting those three edges. When no triangle remains
   the chain is absorbed (stays put), which encodes "stop". Steps are chosen independently given
   the past (Markov chain), the natural reading of "at each step, choose uniformly".

2. The law of the process. The law on trajectories `(X₀, …, X_N)` is built by structural
   recursion (`trajectory`), with `X₀ = E(K_n)`. I observe it up to `N = C(n,2)` steps. Each
   effective step removes exactly three edges, so the chain is absorbed after at most
   `C(n,2) / 3` steps; hence `X_N` is the terminal graph and the trajectory up to `N` determines
   the whole process. This avoids well-founded recursion and any stopping-time machinery.

3. The terminal leave `F_n` is the number of edges of `X_N`, a random variable on the finite
   sample space `Traj n`. Its law is the pushforward; I do not need it separately.

4. Expectation and probability. The sample space is finite (`Fintype`), so expectations are
   finite sums `∑ ω, P(ω) g(ω)` and probabilities are finite sums over an event. This avoids
   `tsum`/Bochner-integral junk for non-summable or non-integrable functions. `ENNReal.toReal`
   is applied to PMF masses, which are at most 1, never `⊤`.

5. `n^{3/2}` is `Real.rpow` with base `n ≥ 0` (no negative base). For `n = 0` the division by
   `0` gives `0` by Lean's convention; the statements are limits as `n → ∞`, so this junk value
   at `n = 0` is irrelevant. `1/(2√2)` is `1 / (2 * Real.sqrt 2)`, with positive denominator.

6. Convergence in probability is the usual: for every `ε > 0`,
   `P(|F_n / n^{3/2} - 1/(2√2)| > ε) → 0`. Since the probability spaces depend on `n`, I state
   it elementarily rather than through Mathlib's `TendstoInMeasure` (which needs one space).

7. The normalised expectation is `(E F_n) / n^{3/2}`, as displayed. All three statements are
   separate theorems; `n` ranges over all naturals with the `atTop` filter (small `n`,
   including those with no triangles, are irrelevant to the limits).

8. Not formalised: the general hypergraph setting and the Joos–Kühn conjecture; the text
   explicitly says the theorem concerns removal from `K_n` only.
-/

-- ===== reader B: runs/2026-12-02T0628Z/O/triremoval/B/reading.lean

namespace ReaderB

open Filter Topology MeasureTheory

/-- Edge set of the complete graph `K_n` on `Fin n`. -/
def completeEdges (n : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 ≠ p.2) |>.image (fun p => s(p.1, p.2))

/-- The triangles (3-element vertex sets) all of whose three edges are present in `E`. -/
def triangles {n : ℕ} (E : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard 3).filter
    (fun t => ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ E)

/-- The three edges of a vertex set `t`. -/
def edgesOf {n : ℕ} (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  t.offDiag.image (fun p => s(p.1, p.2))

open Classical in
/-- One step of the process on the current edge set: if some triangle remains, delete the three edges
of a uniformly chosen one; otherwise stay put (absorbing state). -/
noncomputable def step {n : ℕ} (E : Finset (Sym2 (Fin n))) : PMF (Finset (Sym2 (Fin n))) :=
  if h : (triangles E).Nonempty then
    (PMF.ofFinset (fun t => if t ∈ triangles E then ((triangles E).card : ENNReal)⁻¹ else 0) (triangles E)
      (by
        have hc : ((triangles E).card : ENNReal) ≠ 0 := by
          simpa using h.card_pos.ne'
        rw [Finset.sum_ite_of_true (fun _ hx => hx), Finset.sum_const, nsmul_eq_mul]
        exact ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _))
      (by intro a ha; simp [ha])).map (fun t => E \ edgesOf t)
  else PMF.pure E

/-- Law of the edge set after `k` steps, starting from `K_n`. -/
noncomputable def lawAfter (n : ℕ) : ℕ → PMF (Finset (Sym2 (Fin n)))
  | 0 => PMF.pure (completeEdges n)
  | k + 1 => (lawAfter n k).bind step

/-- Law of the terminal leave edge-set: the process is run for `n.choose 2` steps, which is at least
the number of edges of `K_n`, and each active step removes 3 ≥ 1 edges, so the chain is absorbed by then. -/
noncomputable def terminalLaw (n : ℕ) : PMF (Finset (Sym2 (Fin n))) := lawAfter n (n.choose 2)

/-- Law of `F_n`, the number of edges in the terminal leave. -/
noncomputable def leaveLaw (n : ℕ) : PMF ℕ := (terminalLaw n).map Finset.card

/-- The constant `1/(2√2)`. -/
noncomputable def leaveConst : ℝ := 1 / (2 * Real.sqrt 2)

/-- Theorem 1.1: `L²` convergence of `F_n / n^{3/2}`. -/
theorem reading_L2_convergence :
    Tendsto (fun n : ℕ =>
      ∫ k, (((k : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) - leaveConst) ^ 2) ∂((leaveLaw n).toMeasure))
      atTop (𝓝 0) := sorry

/-- "In particular": convergence in probability. -/
theorem reading_in_probability (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ =>
      (leaveLaw n).toMeasure {k : ℕ | ε < |(k : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) - leaveConst|})
      atTop (𝓝 0) := sorry

/-- "In particular": convergence of the normalized expectation. -/
theorem reading_expectation :
    Tendsto (fun n : ℕ =>
      (∫ k, (k : ℝ) ∂((leaveLaw n).toMeasure)) / (n : ℝ) ^ (3 / 2 : ℝ))
      atTop (𝓝 leaveConst) := sorry

/-
AMBIGUITIES AND CHOICES
* Random process: a Markov chain on edge sets (Finset (Sym2 (Fin n))), as Mathlib PMFs.  A triangle is
  an unordered triple of distinct vertices with all three edges present; the uniform choice is over
  these (each triangle gets probability 1/#triangles via PMF.ofFinset), which is the same as uniform over triangles of the graph.  The
  stop rule "stop when no triangle remains" is modelled as an absorbing state (step = pure E when there
  is no triangle), and the terminal leave is read off after n.choose 2 steps.  Since every active step
  removes exactly 3 edges and K_n has n.choose 2 edges, absorption happens in at most n.choose 2 / 3
  steps, so n.choose 2 steps suffice (for all n, including n < 3 where nothing happens).  No ℕ
  subtraction is used (the step count is a binomial coefficient, edge removal is Finset sdiff).
* Sym2 edges: s(x,y) with x ≠ y are genuine edges (no loops, since offDiag / x≠y are required);
  completeEdges filters the diagonal.
* F_n is the card of the terminal edge set; its law is the pushforward `leaveLaw`.  The theorem only
  concerns each n's own law, so no coupling of different n is needed.
* L² statement: integral against (leaveLaw n).toMeasure on ℕ (discrete measurable space).  The measure
  has finite support (≤ n.choose 2 + 1 values), so the integrand is integrable and the Bochner integral
  is not the junk 0.  Same for the expectation.
* Convergence in probability: for every ε > 0 the probability that the deviation exceeds ε tends to 0,
  stated in ENNReal (values are in [0,1], so no ⊤ issue).  "Strict" vs "non-strict" ε is immaterial.
* Division by n^{3/2}: Real.rpow with nonneg base; at n = 0 the division is junk but irrelevant
  for atTop.
* The text's conclusion "in L²" is stated as the Tendsto of the mean square to 0 (that is the text's
  displayed formula).
* leaveConst = 1/(2*sqrt 2); sqrt of a positive number, no junk.
-/

end ReaderB

-- ===== reader C: runs/2026-12-02T0628Z/O/triremoval/C/reading.lean

/-!
Blind reading of the sharp terminal leave in random triangle removal.
The process is encoded by its law on finite histories of removed triangles.
Definitions are written from the excerpt; the claims are stated with sorry.
-/

open Filter Topology Finset

namespace ReaderC

/-- The edges of the complete graph on the vertex set t (pairs with first entry below second). -/
def pairEdges (n : ℕ) (t : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  ((t ×ˢ t).filter (fun p => p.1 < p.2)).image (fun p => Sym2.mk p.1 p.2)

/-- The triangles (3-element vertex sets) whose three edges are all still present. -/
def available (n : ℕ) (E : Finset (Sym2 (Fin n))) : Finset (Finset (Fin n)) :=
  (powersetCard 3 (univ : Finset (Fin n))).filter (fun t => pairEdges n t ⊆ E)

/-- The edge set remaining after removing the triangles in the history hs, starting from K_n. -/
def state (n : ℕ) (hs : List (Finset (Fin n))) : Finset (Sym2 (Fin n)) :=
  hs.foldl (fun E t => E \ pairEdges n t) (pairEdges n univ)

/-- Probability that the next removal is the triangle t, uniform over available triangles. -/
noncomputable def stepProb (n : ℕ) (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : ℝ :=
  if t ∈ available n E then ((available n E).card : ℝ)⁻¹ else 0

/-- Probability of a full sequence of removals hs: the product of the uniform
step probabilities along it (zero if some step removes an unavailable triangle). -/
noncomputable def pathProb (n : ℕ) (hs : List (Finset (Fin n))) : ℝ :=
  ∏ i : Fin hs.length, stepProb n (state n (hs.take (i : ℕ))) (hs[i])

/-- The law of the process: the history hs has positive probability exactly when
it is a complete run, i.e. no triangle remains at its end; otherwise the mass is zero. -/
noncomputable def law (n : ℕ) (hs : List (Finset (Fin n))) : ℝ :=
  if available n (state n hs) = ∅ then pathProb n hs else 0

/-- The terminal leave F_n of a history: the number of edges left at termination. -/
def leave (n : ℕ) (hs : List (Finset (Fin n))) : ℕ :=
  (state n hs).card

/-- Theorem 1.1, L^2 convergence: E[(F_n / n^(3/2) - 1/(2 sqrt 2))^2] tends to 0. -/
theorem reading_triremoval_thm_1_1_L2 :
    Tendsto
      (fun n : ℕ =>
        ∑' hs : List (Finset (Fin n)),
          law n hs *
            (((leave n hs : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) - 1 / (2 * Real.sqrt 2)) ^ 2))
      atTop (𝓝 0) := sorry

/-- Theorem 1.1, in probability: for every eps > 0, P(|F_n / n^(3/2) - 1/(2 sqrt 2)| > eps)
tends to 0. -/
theorem reading_triremoval_thm_1_1_inprob :
    ∀ ε : ℝ, 0 < ε →
      Tendsto
        (fun n : ℕ =>
          ∑' hs : List (Finset (Fin n)),
            law n hs *
              (if ε < |(leave n hs : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) - 1 / (2 * Real.sqrt 2)|
               then 1 else 0))
        atTop (𝓝 0) := sorry

/-- Theorem 1.1, normalized expectation: E[F_n] / n^(3/2) tends to 1/(2 sqrt 2). -/
theorem reading_triremoval_thm_1_1_expect :
    Tendsto
      (fun n : ℕ =>
        (∑' hs : List (Finset (Fin n)), law n hs * (leave n hs : ℝ)) /
          (n : ℝ) ^ ((3 : ℝ) / 2))
      atTop (𝓝 (1 / (2 * Real.sqrt 2))) := sorry

end ReaderC

/-
Ambiguities and choices.

1. The random process is encoded by its law on finite histories. A history is
   the list of removed triangles, in order. The probability of a history is
   the product, over its steps, of 1 divided by the number of available
   triangles at that step (the uniform choice), and zero if any step removes a
   triangle that is not available. A history carries positive mass only when it
   is complete: no triangle remains at its end. The process stops at that
   point, so no further steps occur. Total mass one is not asserted here.

2. Triangles of K_n are 3-element vertex sets. A triangle is available when all
   three of its edges are still present. Removing a triangle deletes its three
   edges, as the text says.

3. Expectations are tsums over histories. The history set is countable and the
   random variables are bounded, so the tsum is the expectation whenever the
   law is summable. Summability is not separately proved; if it failed, tsum
   would be 0 by convention. The intended total mass of the law is one, but
   this is not checked in the reading.

4. n = 0 and n = 1 and n = 2 give no triangles; the leave is then the whole
   edge set (empty for n < 2). These cases are outside the limit, so they do
   not affect the statements. Division by n^(3/2) is by a positive number
   for n >= 1; at n = 0 the division is by zero (junk 0) but that only
   affects finitely many terms of a sequence limit.

5. n^(3/2) is written as (n : ℝ) ^ ((3 : ℝ) / 2), with a real exponent, and
   the base n is positive for n >= 1.

6. The constant 1 / (2 sqrt 2) is 1 / (2 * Real.sqrt 2).

7. L^2 convergence is the expectation of the square of the centered normalized
   leave, tending to zero.

8. "In probability" is P(|F_n/n^(3/2) - c| > eps) -> 0 for every eps > 0, with
   strict inequality. The text does not specify strict or non-strict; the
   choice does not change the limit statement.

9. "Normalized expectation" is E F_n divided by n^(3/2), tending to c. The
   text says the expectation of the normalized leave, which is the same
   quantity since n^(3/2) is a deterministic scale.

10. The theorem concerns the uniform process from K_n only; the text says it
    does not assert a sharp constant for arbitrary starting graphs or for
    hypergraph removal, so none is formalized here.
-/
