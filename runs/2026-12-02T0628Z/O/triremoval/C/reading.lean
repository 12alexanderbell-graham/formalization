import Mathlib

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
