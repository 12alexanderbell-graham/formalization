import Mathlib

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
