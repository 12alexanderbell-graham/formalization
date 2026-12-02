import Mathlib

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
