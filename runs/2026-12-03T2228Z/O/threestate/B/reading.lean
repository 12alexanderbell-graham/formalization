import Mathlib

open Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace ReaderB

/-! # Three-state symmetric channel: reconstruction threshold (reader B) -/

/-- Spins `{1,2,3}` are `Fin 3`; only the symmetry of the channel matters, so the
relabelling `0,1,2` is harmless. -/
abbrev Spin := Fin 3

/-- The channel `K_λ` of `eq:channel`. -/
noncomputable def K (lam : ℝ) (i j : Spin) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

/-- The admissible range `-1/2 ≤ λ ≤ 1`. -/
def Admissible (lam : ℝ) : Prop := -1 / 2 ≤ lam ∧ lam ≤ 1

/-- Entries are nonnegative on the admissible range (`1+2λ ≥ 0`, `1-λ ≥ 0`). -/
theorem K_nonneg {lam : ℝ} (h : Admissible lam) (i j : Spin) : 0 ≤ K lam i j := by
  unfold K
  split_ifs <;> [linarith [h.1]; linarith [h.2]]

/-- Rows sum to one: `(1+2λ)/3 + 2 (1-λ)/3 = 1`. -/
theorem K_row_sum (lam : ℝ) (i : Spin) : ∑ j, K lam i j = 1 := by
  unfold K
  fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Depth-`ℓ` ordered observation space. A vertex at depth `ℓ` is observed through its spin
(`ℓ = 0`); a vertex at depth `ℓ+1` is observed through the ordered list of the observations of
its children's subtrees. So an element of `Obs ℓ` is exactly an ordered tree through depth `ℓ`
together with the spins at depth exactly `ℓ`; interior spins and the root spin (for `ℓ ≥ 1`)
are absent. Children are ordered by list position (their index among siblings), so vertices
are implicitly the words over `ℕ` recording child indices. -/
def Obs : ℕ → Type
  | 0 => Spin
  | ℓ + 1 => List (Obs ℓ)

/-- Likelihood `P(O_ℓ = o | spin of the observed vertex = s)`, for an offspring law `π`.
At depth `0` the observation is the spin itself. Otherwise: the offspring count `k` has mass
`π k`, and every child's spin is drawn independently through `K` from `s`, with the sum over
the unobserved child spin giving the factor `∑ t, K s t * lik ℓ c t`. This is the product, over
the vertices of depth below `ℓ`, of the offspring masses, times the transmitted spin
probabilities, with the interior spins summed out. -/
noncomputable def lik (π : ℕ → ℝ) (lam : ℝ) : (ℓ : ℕ) → Obs ℓ → Spin → ℝ
  | 0, o, s => if (show Spin from o) = s then 1 else 0
  | ℓ + 1, o, s =>
      π (show List (Obs ℓ) from o).length *
        ((show List (Obs ℓ) from o).map
          (fun c => ∑ t, K lam s t * lik π lam ℓ c t)).prod

/-- Joint mass of (root spin `s`, observation `o`): the root spin is uniform and independent
of the tree. -/
noncomputable def joint (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ) (s : Spin) : ℝ :=
  (1 / 3) * lik π lam ℓ o s

/-- Marginal mass of the observation. -/
noncomputable def marg (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ) : ℝ :=
  ∑ s, joint π lam ℓ o s

/-- Posterior `P(σ_ρ = · | O_ℓ = o)`, defined on atoms of positive probability; on an atom
of probability zero it is set to the uniform vector, which is immaterial because such atoms
get weight `marg = 0` in `advE`. -/
noncomputable def post (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ) : Spin → ℝ :=
  fun s => if marg π lam ℓ o = 0 then 1 / 3 else joint π lam ℓ o s / marg π lam ℓ o

/-- Total variation distance between two vectors on `Spin`: half the `ℓ¹` distance
(the supremum over events convention). -/
noncomputable def tv (p q : Spin → ℝ) : ℝ := (1 / 2) * ∑ s, |p s - q s|

/-- `a_ℓ` as an extended-nonnegative number: `E ‖post - Unif‖_TV` is the sum over observations
`o` of `marg o * tv (post o) Unif`; extinct trees count as the observations with empty
child list. Summing in `ℝ≥0∞` avoids any non-summable `tsum`; the sum is at most `1`
(mass total one, TV at most one), so `adv` below is not a junk `toReal ⊤`. -/
noncomputable def advE (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  ∑' o : Obs ℓ, ENNReal.ofReal (marg π lam ℓ o * tv (post π lam ℓ o) (fun _ => 1 / 3))

/-- The advantage `a_ℓ` as a real number. -/
noncomputable def adv (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) : ℝ := (advE π lam ℓ).toReal

/-- Regular model: offspring count is `b` with probability one. -/
noncomputable def regPMF (b : ℕ) : ℕ → ℝ := fun k => if k = b then 1 else 0

/-- Poisson model: offspring law `Pois(d)`, using Mathlib's `poissonMeasure` (parameter in
`ℝ≥0`; for `d > 1` real, `d.toNNReal = d`). -/
noncomputable def poiPMF (d : ℝ) : ℕ → ℝ := fun k => (poissonMeasure d.toNNReal).real {k}

/-- Reconstruction: `a_ℓ` converges to a positive real. -/
def Recon (a : ℕ → ℝ) : Prop := ∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 L)

/-- Non-reconstruction: `a_ℓ` converges to zero. -/
def NonRecon (a : ℕ → ℝ) : Prop := Tendsto a atTop (𝓝 0)

/-- Existence of the limit: the `a_ℓ` are finite, nonincreasing, and converge to a real. -/
def LimitExists (a : ℕ → ℝ) : Prop := Antitone a ∧ ∃ L : ℝ, Tendsto a atTop (𝓝 L)

/-! ## Regular model, integer `b ≥ 2`, `d = b` -/

theorem readingRegLimitFinite (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (hl : Admissible lam) :
    (∀ ℓ, advE (regPMF b) lam ℓ ≠ ⊤) ∧ LimitExists (adv (regPMF b) lam) := sorry

theorem readingRegThreshold (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (hl : Admissible lam) :
    ((b : ℝ) * lam ^ 2 > 1 → Recon (adv (regPMF b) lam)) ∧
    ((b : ℝ) * lam ^ 2 ≤ 1 → NonRecon (adv (regPMF b) lam)) ∧
    (Recon (adv (regPMF b) lam) ↔ (b : ℝ) * lam ^ 2 > 1) := sorry

theorem readingRegNegative (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (hl : Admissible lam) (hneg : lam < 0) :
    Recon (adv (regPMF b) lam) ↔ (4 : ℝ) < b ∧ lam < -(Real.sqrt b)⁻¹ := sorry

theorem readingRegThreeColoring :
    NonRecon (adv (regPMF 4) (-1 / 2)) := sorry

/-! ## Poisson Galton-Watson model, real `d > 1` -/

theorem readingPoiLimitFinite (d : ℝ) (hd : 1 < d) (lam : ℝ) (hl : Admissible lam) :
    (∀ ℓ, advE (poiPMF d) lam ℓ ≠ ⊤) ∧ LimitExists (adv (poiPMF d) lam) := sorry

theorem readingPoiThreshold (d : ℝ) (hd : 1 < d) (lam : ℝ) (hl : Admissible lam) :
    (d * lam ^ 2 > 1 → Recon (adv (poiPMF d) lam)) ∧
    (d * lam ^ 2 ≤ 1 → NonRecon (adv (poiPMF d) lam)) ∧
    (Recon (adv (poiPMF d) lam) ↔ d * lam ^ 2 > 1) := sorry

theorem readingPoiNegative (d : ℝ) (hd : 1 < d) (lam : ℝ) (hl : Admissible lam) (hneg : lam < 0) :
    Recon (adv (poiPMF d) lam) ↔ (4 : ℝ) < d ∧ lam < -(Real.sqrt d)⁻¹ := sorry

theorem readingPoiThreeColoring :
    NonRecon (adv (poiPMF 4) (-1 / 2)) := sorry

/- ## Comments: ambiguities and choices

* Spins: `Fin 3` (labels `0,1,2` stand for `1,2,3`).
* Channel: entries are `(1+2λ)/3` on the diagonal and `(1-λ)/3` off it; both are nonnegative
  exactly because `-1/2 ≤ λ ≤ 1` (`K_nonneg`) and rows sum to one (`K_row_sum`, proved).
* Trees: I model the ORDERED observation (the text's observation is unlabelled).
  Lemma fnd:ordered (ordered and unlabelled observations give the same advantage and
  posterior law) is cited here, not stated. Vertices are not indexed by words explicitly:
  `Obs (ℓ+1) = List (Obs ℓ)` records, for each child in order, its subtree observation,
  so the child index is the list position. The probability of a finite ordered tree of depth
  at most `ℓ` with boundary spins is the product over vertices of depth below `ℓ` of the
  offspring mass of the vertex times the channel probabilities, which is what `lik` computes
  recursively, with the interior spins summed out (this is the likelihood of the observation,
  and no interior spins are observed).
* Offspring laws: regular is the point mass at `b` (parameter `b : ℕ`, `2 ≤ b`); Poisson uses
  `poissonMeasure d.toNNReal` (parameter `d : ℝ`, `1 < d`, so `toNNReal` is faithful). The two
  models keep their parameter types and hypotheses in separate theorems.
* The root spin is uniform and independent of the tree (factor `1/3` in `joint`).
  The observation contains no root spin for `ℓ ≥ 1`; for `ℓ = 0` the depth-exact
  vertex is the root, so the root spin is observed (a_0 is then `2/3`).
* Posterior: ratio of joint to marginal on atoms with positive marginal; uniform on atoms of
  marginal zero, which carry weight `marg = 0` in `a_ℓ`, so the choice is immaterial.
* TV: half the `ℓ¹` distance (equals the supremum over events); consistent with
  fnd:norms where TV equals max of the entries of the zero-sum vector over three.
* `a_ℓ` is the expectation over tree and spins together with no conditioning on survival;
  the extinct tree is the empty child list at the first step, contributing like any atom.
  The sum over the countable `Obs ℓ` is done in `ℝ≥0∞` (`advE`) and converted by `toReal`;
  the first conjunct of each limit-existence theorem asserts `advE ≠ ⊤` so that conversion
  is not junk (the sum is in fact at most one).
* Reconstruction: `∃ L > 0, Tendsto a atTop (𝓝 L)`; non-reconstruction: `Tendsto a atTop (𝓝 0)`.
  No `lim` or `limUnder`.
* The existence-of-limit theorems state Proposition fnd:limit's monotonicity (`Antitone`)
  and the printed existence of the limit, for every admissible `λ`.
* Threshold: three conjuncts so each direction is visible; `dλ² = 1` is inside the
  non-reconstruction conjunct (`≤`). The iff is over the same admissible model and `λ`.
  In the regular model `d = b` cast to `ℝ`.
* Negative side: for `-1/2 ≤ λ < 0`, reconstruction iff `4 < d` and `λ < -d^{-1/2}`, with
  `d^{-1/2}` as `(√d)⁻¹` of a positive number. `d > 4` is redundant given `-1/2 ≤ λ`, but
  kept as printed. The `λ = -1/2` at branching parameter four statements are separate theorems.
* The a.s. finiteness of the Poisson tree is not needed: the observation space sums
  over finite trees only, and `∑ marg = 1` is a fact about the model, not used in the definitions.
-/

end ReaderB
