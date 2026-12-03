import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading A of O152: exact reconstruction threshold, three-state symmetric channel

Two tree models (the rooted regular tree with branching number `b`, and the Galton-Watson
tree with Poisson offspring of mean `d`), the symmetric three-state channel `K_λ`, the
depth-`ℓ` observation, the reconstruction advantage `a_ℓ`, and the claims: existence of the
limit of `a_ℓ` (with monotonicity), the threshold theorem, and the negative-side sentence.
-/

namespace ReaderA

open Filter Topology

/-! ## The channel -/

/-- The channel `K_λ` of `eq:channel` on the spins `{1,2,3}`, encoded as `Fin 3`. -/
noncomputable def K (lam : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

/-! ## Posterior and total variation (common to both models) -/

/-- Total variation distance, half the `ℓ¹` distance. -/
noncomputable def tv (p q : Fin 3 → ℝ) : ℝ := (1 / 2) * ∑ i, |p i - q i|

/-- The uniform law on the three spins. -/
noncomputable def unif : Fin 3 → ℝ := fun _ => 1 / 3

/-- Given the likelihood vector `L i = P(O_ℓ = t | σ_ρ = i)` of an observation atom `t`,
the probability of the atom, `P(O_ℓ = t) = ∑_i (1/3) L i` (root spin uniform). -/
noncomputable def atomProb (L : Fin 3 → ℝ) : ℝ := ∑ i, (1 / 3) * L i

/-- The posterior `P(σ_ρ = i | O_ℓ = t)`, defined by Bayes on atoms of positive probability;
on atoms of probability zero it is set to the uniform law (these atoms carry weight zero in
`a_ℓ`). -/
noncomputable def posterior (L : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => if 0 < atomProb L then (1 / 3) * L i / atomProb L else 1 / 3

/-- The contribution of one observation atom to `a_ℓ`:
`P(O_ℓ = t) · ‖P(σ_ρ = · | O_ℓ = t) - Unif‖_TV`. -/
noncomputable def advTerm (L : Fin 3 → ℝ) : ℝ := atomProb L * tv (posterior L) unif

/-- Reconstruction: `a_ℓ` converges to a positive real limit. -/
def Reconstructs (a : ℕ → ℝ) : Prop := ∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 L)

/-- Non-reconstruction: `a_ℓ → 0`. -/
def NonReconstructs (a : ℕ → ℝ) : Prop := Tendsto a atTop (𝓝 0)

/-! ## The regular model -/

/-- Ordered depth observations in the regular `b`-ary tree. `ObsReg b k` is the observation of
a subtree of height `k`: for `k = 0` the spin of the vertex (which is at depth `ℓ`), for
`k + 1` the ordered tuple of the `b` children's height-`k` observations. Interior spins are not
recorded. The observation `O_ℓ` of the whole tree is `ObsReg b ℓ`. -/
def ObsReg (b : ℕ) : ℕ → Type
  | 0 => Fin 3
  | k + 1 => Fin b → ObsReg b k

instance ObsReg.instFintype (b : ℕ) : (k : ℕ) → Fintype (ObsReg b k)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | k + 1 => letI := ObsReg.instFintype b k; inferInstanceAs (Fintype (Fin b → ObsReg b k))

/-- `likReg b λ k t s`: the probability that a vertex with spin `s` produces the height-`k`
observation `t` (boundary spins via `K_λ`, interior spins summed out). -/
noncomputable def likReg (b : ℕ) (lam : ℝ) : (k : ℕ) → ObsReg b k → Fin 3 → ℝ
  | 0, t, s => if (show Fin 3 from t) = s then 1 else 0
  | k + 1, t, s => ∏ c : Fin b, ∑ j, K lam s j * likReg b lam k (t c) j

/-- The advantage `a_ℓ` of `eq:advantage` in the regular model: a finite sum over observations. -/
noncomputable def advReg (b : ℕ) (lam : ℝ) (ℓ : ℕ) : ℝ :=
  ∑ t : ObsReg b ℓ, advTerm (likReg b lam ℓ t)

/-! ## The Poisson Galton-Watson model -/

/-- Ordered depth observations of a Galton-Watson tree: for `k = 0` the spin of the vertex
(at depth `ℓ`), for `k + 1` the ordered list of the children's height-`k` observations (any
length, including the empty list, so extinct trees are included). -/
def ObsGW : ℕ → Type
  | 0 => Fin 3
  | k + 1 => List (ObsGW k)

/-- Poisson mass `P(Pois(d) = n)`, from Mathlib's `poissonMeasure`. -/
noncomputable def poisMass (d : ℝ) (n : ℕ) : ℝ :=
  (ProbabilityTheory.poissonMeasure d.toNNReal).real {n}

/-- `likGW d λ k t s`: the probability that a vertex with spin `s` produces the height-`k`
observation `t`; each vertex at height `k + 1` contributes the Poisson mass of its number of
children. -/
noncomputable def likGW (d lam : ℝ) : (k : ℕ) → ObsGW k → Fin 3 → ℝ
  | 0, t, s => if (show Fin 3 from t) = s then 1 else 0
  | k + 1, t, s =>
      poisMass d (t : List (ObsGW k)).length *
        ((t : List (ObsGW k)).map (fun c => ∑ j, K lam s j * likGW d lam k c j)).prod

/-- The advantage `a_ℓ` of `eq:advantage` in the Poisson model: a countable sum over all
observations, extinct trees included, without conditioning on survival. -/
noncomputable def advGW (d lam : ℝ) (ℓ : ℕ) : ℝ :=
  ∑' t : ObsGW ℓ, advTerm (likGW d lam ℓ t)

/-! ## Claims: existence of the limit (information degradation, `fnd:limit`) -/

theorem reading_limit_regular (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) :
    Antitone (advReg b lam) ∧ ∃ L : ℝ, Tendsto (advReg b lam) atTop (𝓝 L) := sorry

theorem reading_limit_poisson (d : ℝ) (hd : 1 < d) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) :
    Antitone (advGW d lam) ∧ ∃ L : ℝ, Tendsto (advGW d lam) atTop (𝓝 L) := sorry

/-! ## Claims: Theorem `thm:threshold` -/

theorem reading_threshold_regular (b : ℕ) (hb : 2 ≤ b) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) :
    (1 < (b : ℝ) * lam ^ 2 → Reconstructs (advReg b lam)) ∧
    ((b : ℝ) * lam ^ 2 ≤ 1 → NonReconstructs (advReg b lam)) ∧
    ((b : ℝ) * lam ^ 2 = 1 → NonReconstructs (advReg b lam)) ∧
    (Reconstructs (advReg b lam) ↔ 1 < (b : ℝ) * lam ^ 2) := sorry

theorem reading_threshold_poisson (d : ℝ) (hd : 1 < d) (lam : ℝ) (h1 : -1 / 2 ≤ lam)
    (h2 : lam ≤ 1) :
    (1 < d * lam ^ 2 → Reconstructs (advGW d lam)) ∧
    (d * lam ^ 2 ≤ 1 → NonReconstructs (advGW d lam)) ∧
    (d * lam ^ 2 = 1 → NonReconstructs (advGW d lam)) ∧
    (Reconstructs (advGW d lam) ↔ 1 < d * lam ^ 2) := sorry

/-! ## Claims: the negative side -/

theorem reading_negative_regular (b : ℕ) (hb : 2 ≤ b) :
    (∀ lam : ℝ, -1 / 2 ≤ lam → lam < 0 →
      (Reconstructs (advReg b lam) ↔ (4 < b ∧ lam < -((b : ℝ) ^ (-(1 / 2 : ℝ)))))) ∧
    (b = 4 → NonReconstructs (advReg b (-1 / 2))) := sorry

theorem reading_negative_poisson (d : ℝ) (hd : 1 < d) :
    (∀ lam : ℝ, -1 / 2 ≤ lam → lam < 0 →
      (Reconstructs (advGW d lam) ↔ (4 < d ∧ lam < -(d ^ (-(1 / 2 : ℝ)))))) ∧
    (d = 4 → NonReconstructs (advGW d (-1 / 2))) := sorry

end ReaderA

/-
Ambiguities and choices (reader A).

* Spins. `{1,2,3}` is `Fin 3` (`0,1,2`); the channel is symmetric, so the relabelling is
  immaterial. `λ` is `lam`.
* Channel. For `-1/2 ≤ λ ≤ 1`: `(1+2λ)/3 ≥ 0` (as `λ ≥ -1/2`) and `(1-λ)/3 ≥ 0` (as `λ ≤ 1`);
  each row sums to `(1+2λ)/3 + 2(1-λ)/3 = 1`. `K` is defined for every real `λ`, but every claim
  carries `-1/2 ≤ λ ≤ 1` (the negative-side claims carry `-1/2 ≤ λ < 0`, and the special
  case `λ = -1/2` is in range).
* Models. Regular: `b : ℕ` with `2 ≤ b`, `d = b` (cast to `ℝ` in `dλ²` and `d^{-1/2}`). Poisson:
  `d : ℝ` with `1 < d`; offspring masses are Mathlib's `poissonMeasure` with rate
  `d.toNNReal`, which equals `d` because `d > 1 > 0`, so `poisMass d n = e^{-d} d^n / n!`
  (`poissonMeasure_real_singleton`).
* Tree with ordered children (02-foundations lines 21-31). A vertex is a word over the child
  indices (`Fin b` in the regular model, `ℕ` in the Poisson model); rather than store vertex
  names, a depth-`ℓ` ordered observation is encoded recursively: `ObsReg b ℓ` (a `b`-ary
  ordered tuple at each level) and `ObsGW ℓ` (an ordered list at each level, list length =
  offspring count). Leaves of `ObsReg b 0`/`ObsGW 0` carry the spins at depth exactly `ℓ`; no
  interior spin is stored. For `ℓ = 0` the depth-`ℓ` boundary is the root itself, so `O_0` is
  the root spin (as the formula reads literally); this does not affect the limit.
* Joint law. The root spin is uniform and independent of the tree; each child's spin is drawn
  from `K_λ(parent, ·)` independently given the parent. The probability of an ordered tree of
  depth at most `ℓ` with given boundary spins, given root spin `s`, is computed recursively:
  `likGW` multiplies the Poisson mass of the number of children of every vertex at depth below
  `ℓ` (the product of Poisson masses over these vertices) by, for each child, `∑_j K(s,j)·(child
  likelihood given j)`, which sums out the unobserved interior spins. In the regular model the
  offspring count is always `b`, with mass one. Then `P(O_ℓ = t, σ_ρ = i) = (1/3)·lik(t,i)`.
* Observation: we model the ordered observation. By Lemma `fnd:ordered` (02-foundations) the
  ordered and unlabelled observations have the same reconstruction advantage, so this is the
  text's `a_ℓ`; the lemma is cited here, not stated.
* Posterior. The observation space at fixed depth is countable (`ObsReg b ℓ` finite, `ObsGW ℓ`
  countable). On atoms of positive probability the posterior is Bayes' formula; on atoms of
  probability zero it is set to the uniform law, and such atoms are multiplied by their
  probability zero in `a_ℓ`, so the choice is invisible.
* TV. `‖p - q‖_TV = (1/2) ∑_i |p_i - q_i|`, half the `ℓ¹` distance, as in 02-foundations lines
  152-161 (there `‖p - Unif‖_TV = max_i |v_i| / 3`, which matches half the `ℓ¹` distance).
* `a_ℓ = ∑_t P(O_ℓ = t) ‖P(σ_ρ = · | O_ℓ = t) - Unif‖_TV`, the expectation over tree and spins
  together, without conditioning on survival (extinct trees are lists that end early, including
  the empty list at the root). Regular model: a finite `Finset.univ` sum. Poisson model: a real
  `tsum`. Summability for `-1/2 ≤ λ ≤ 1`, `d > 1`: every term is nonnegative (`K ≥ 0`, Poisson
  masses `≥ 0`) and at most `(2/3)·P(O_ℓ = t)`; and `∑_t P(O_ℓ = t) = 1`, because by induction
  on the height `∑_{t} lik_{k}(t, s) = 1` for every `s` (at height `k+1`, summing over lists of
  length `n` gives `Pois(n)·(∑_c ∑_j K(s,j) lik_k(c,j))^n = Pois(n)` since rows of `K` sum to
  one, then `∑_n Pois(n) = 1`). So the family is summable and the `tsum` is the true value;
  no `ENNReal` round trip is needed.
* Reconstruction is `∃ L > 0, a_ℓ → L` and non-reconstruction is `a_ℓ → 0`, as `Tendsto` with a
  real limit; no `lim`/`limUnder`. The existence of the limit ("by information degradation";
  Proposition `fnd:limit` says the `a_ℓ` are nonincreasing) is its own theorem in each model,
  for every admissible `λ`, as `Antitone a ∧ ∃ L, a → L`.
* Threshold theorem, per model: reconstruction when `dλ² > 1`, non-reconstruction when
  `dλ² ≤ 1`, the equality case `dλ² = 1` separately, and the printed iff. Proposition
  `fnd:supercritical` is the first clause.
* Negative side, per model: for `-1/2 ≤ λ < 0`, reconstruction iff `d > 4 ∧ λ < -d^{-1/2}`, with
  `d^{-1/2}` as `Real.rpow` of the positive base `d` (or `b ≥ 2`). "In particular": at branching
  parameter four (`b = 4`, resp. `d = 4`) and `λ = -1/2`, non-reconstruction (stated as `a_ℓ → 0`,
  which is stronger than "not reconstruction" and is what non-reconstructible means here).
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ReaderC

noncomputable section

/-! Reader C, family `threestate` (target O152): threestate.tex, the exact reconstruction
threshold for the three-state symmetric channel on the regular b-ary tree and on the
Galton-Watson tree with Poisson offspring. Both models share the observation, the posterior
and the advantage; only the offspring weight differs. -/

/-! ## The channel -/

/-- The channel K_λ on the spin set {1,2,3}, encoded as Fin 3 (index 0, 1, 2 for spin 1, 2, 3).
Entries: diagonal (1 + 2λ)/3, off-diagonal (1 − λ)/3. Nonnegative and rows summing to one for
−1/2 ≤ λ ≤ 1: the diagonal is nonnegative iff λ ≥ −1/2, the off-diagonal iff λ ≤ 1, and each
row has one diagonal and two off-diagonal entries, summing to (1 + 2λ + 2 − 2λ)/3 = 1. -/
def Kchan (lam : ℝ) (i j : Fin 3) : ℝ :=
  if i = j then (1 + 2 * lam) / 3 else (1 - lam) / 3

/-! ## Ordered labelled trees up to depth ℓ

Vertices are finite words over ℕ (the child index at each step: the j-th child is j).
The ordered observation O_ℓ is modelled: the observed tree with its sibling order, and the
spins at depth exactly ℓ. Lemma fnd:ordered (the ordered and unlabelled observations give the
same advantage) is cited in the comments, not stated here.

A labelled tree of depth at most ℓ is a finite set of pairs (word, spin) with one spin per
word, and with spins on all of its vertices. The probability of a labelled tree is the
joint probability of the truncated tree and all its spins: the root spin is uniform, each
non-root spin is drawn through K from its parent's spin, and each vertex at depth below ℓ
has its offspring count weighted by the offspring law.
-/

/-- A finite labelled ordered tree of depth at most ℓ: nonempty, the root is labelled; one
spin per vertex; parents present; depth at most ℓ; children of each vertex are consecutively
indexed 0, 1, …, k − 1 (ordered children). -/
def IsLabelled (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) : Prop :=
  (∃ s : Fin 3, ([], s) ∈ T) ∧
  (∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p.2 = q.2) ∧
  (∀ p ∈ T, p.1.length ≤ ℓ) ∧
  (∀ p ∈ T, p.1 ≠ [] → ∃ t : Fin 3, (p.1.dropLast, t) ∈ T) ∧
  (∀ v ∈ T.image Prod.fst, ∀ i j : ℕ, v ++ [j] ∈ T.image Prod.fst → i < j →
    v ++ [i] ∈ T.image Prod.fst)

/-- Number of children of the vertex v in the labelled tree T. -/
def kids (T : Finset (List ℕ × Fin 3)) (v : List ℕ) : ℕ :=
  ((T.image Prod.fst).filter fun u => u ≠ [] ∧ u.dropLast = v).card

/-- Probability of the labelled tree T (joint probability of the truncated ordered tree and
all its spins), for an offspring weight `off` (the probability of k children at a vertex of
depth below ℓ) and channel parameter lam:
(1/3) · ∏_{v of depth < ℓ} off(k_v) · ∏_{non-root v} K(parent spin, spin of v).
The parent spin factor is written as a sum over the labelled vertex that is the parent; it has
exactly one nonzero term for a labelled tree. -/
def weight (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) (T : Finset (List ℕ × Fin 3)) : ℝ :=
  (1 / 3 : ℝ) *
    (∏ p ∈ T.filter (fun p => p.1.length < ℓ), off (kids T p.1)) *
    (∏ p ∈ T.filter (fun p => p.1 ≠ []),
        ∑ q ∈ T, if q.1 = p.1.dropLast then Kchan lam q.2 p.2 else 0)

/-- The observation O_ℓ: the shape of the tree through depth ℓ together with the spins at
depth exactly ℓ (no interior spins, no root spin). -/
def obs (ℓ : ℕ) (T : Finset (List ℕ × Fin 3)) : Finset (List ℕ) × Finset (List ℕ × Fin 3) :=
  (T.image Prod.fst, T.filter fun p => p.1.length = ℓ)

/-- Posterior P(σ_ρ = s | O_ℓ) at the observation of T. Computed as the ratio of the
probability of {root spin s and observation} over the probability of the observation, both
summed over labelled trees with the same observation (ENNReal tsums). When the observation
has probability zero the posterior is uniform (1/3), a choice that affects nothing, since
such atoms carry no probability in the advantage. The denominators are at most one (they are
probabilities of disjoint events of total mass one), so toReal is applied to finite values. -/
def post (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) (T : Finset (List ℕ × Fin 3)) (s : Fin 3) : ℝ :=
  if (∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T},
        ENNReal.ofReal (weight ℓ off lam T'.1)) = 0 then 1 / 3 else
    ((∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T ∧ (([] : List ℕ), s) ∈ T'.1},
        ENNReal.ofReal (weight ℓ off lam T'.1)) /
      (∑' T' : {T' // IsLabelled ℓ T' ∧ obs ℓ T' = obs ℓ T},
        ENNReal.ofReal (weight ℓ off lam T'.1))).toReal

/-- The advantage a_ℓ: the expectation, over the tree and all spins together (no conditioning
on survival, so extinct trees count), of the total variation distance between the posterior
and the uniform law. Half the ℓ¹ distance is the convention. The sum is over all labelled
trees of depth at most ℓ, a countable set; it is an ENNReal tsum, so no summability is
assumed, and it is a real number in [0, 1] by the model. -/
def advantage (ℓ : ℕ) (off : ℕ → ℝ) (lam : ℝ) : ℝ≥0∞ :=
  ∑' T : {T : Finset (List ℕ × Fin 3) // IsLabelled ℓ T},
    ENNReal.ofReal (weight ℓ off lam T.1) *
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑ s : Fin 3, |post ℓ off lam T.1 s - 1 / 3|)

/-- Regular model: b-ary tree, offspring count exactly b, so the weight is the indicator of
k = b. The branching parameter is d = b. -/
def advRegular (b : ℕ) (lam : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  advantage ℓ (fun k => if k = b then (1 : ℝ) else 0) lam

/-- Poisson model: Galton-Watson tree with independent Pois(d) offspring counts, d real and
greater than one. The weight is the Poisson mass exp(−d) d^k / k!. -/
def advPoisson (d : ℝ) (lam : ℝ) (ℓ : ℕ) : ℝ≥0∞ :=
  advantage ℓ (fun k => Real.exp (-d) * d ^ k / (k.factorial : ℝ)) lam

/-! ## Reconstruction and non-reconstruction -/

/-- Reconstruction: the advantage converges to a positive real limit. -/
def Recon (a : ℕ → ℝ≥0∞) : Prop :=
  ∃ L : ℝ, 0 < L ∧ Tendsto a atTop (𝓝 (ENNReal.ofReal L))

/-- Non-reconstruction: the advantage converges to zero. -/
def NonRecon (a : ℕ → ℝ≥0∞) : Prop :=
  Tendsto a atTop (𝓝 0)

/-! ## Claims (threestate.tex) -/

/-- The printed existence of the limit and Proposition fnd:limit (monotonicity), regular
model, for every integer b ≥ 2 and every admissible λ. -/
theorem regular_limit_exists (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ∃ L : ℝ≥0∞, Tendsto (advRegular b lam) atTop (𝓝 L) ∧ Antitone (advRegular b lam) := by
  sorry

/-- The printed existence of the limit and Proposition fnd:limit, Poisson model, for every
real d > 1 and every admissible λ. -/
theorem poisson_limit_exists (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    ∃ L : ℝ≥0∞, Tendsto (advPoisson d lam) atTop (𝓝 L) ∧ Antitone (advPoisson d lam) := by
  sorry

/-- Theorem thm:threshold, regular model: for every integer b ≥ 2 and admissible λ,
reconstruction when b λ² > 1, non-reconstruction when b λ² ≤ 1 (equality included), and the
iff as printed. -/
theorem regular_threshold (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    (1 < (b : ℝ) * lam ^ 2 → Recon (advRegular b lam)) ∧
    ((b : ℝ) * lam ^ 2 ≤ 1 → NonRecon (advRegular b lam)) ∧
    (Recon (advRegular b lam) ↔ 1 < (b : ℝ) * lam ^ 2) := by
  sorry

/-- Theorem thm:threshold, Poisson model: for every real d > 1 and admissible λ,
reconstruction when d λ² > 1, non-reconstruction when d λ² ≤ 1 (equality included), and the
iff as printed. -/
theorem poisson_threshold (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam ≤ 1) :
    (1 < d * lam ^ 2 → Recon (advPoisson d lam)) ∧
    (d * lam ^ 2 ≤ 1 → NonRecon (advPoisson d lam)) ∧
    (Recon (advPoisson d lam) ↔ 1 < d * lam ^ 2) := by
  sorry

/-- The sentence after thm:threshold, regular model: for −1/2 ≤ λ < 0, reconstruction exactly
when d > 4 and λ < −d^{−1/2}, with d = b. In particular λ = −1/2 at branching parameter four
is non-reconstructible. The power d^{−1/2} is a real power of a positive base. -/
theorem regular_negative_side (b : ℕ) (hb : 2 ≤ b) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam < 0) :
    Recon (advRegular b lam) ↔
      (4 < (b : ℝ) ∧ lam < -((b : ℝ) ^ (-(1 / 2 : ℝ)))) := by
  sorry

theorem regular_four_nonrecon :
    NonRecon (advRegular 4 (-1 / 2)) := by
  sorry

/-- The sentence after thm:threshold, Poisson model: for −1/2 ≤ λ < 0 and real d > 1,
reconstruction exactly when d > 4 and λ < −d^{−1/2}. -/
theorem poisson_negative_side (d : ℝ) (hd : 1 < d) (lam : ℝ)
    (hlam : -1 / 2 ≤ lam ∧ lam < 0) :
    Recon (advPoisson d lam) ↔ (4 < d ∧ lam < -(d ^ (-(1 / 2 : ℝ)))) := by
  sorry

theorem poisson_four_nonrecon :
    NonRecon (advPoisson 4 (-1 / 2)) := by
  sorry

/-! ## Comment block: ambiguities and choices

Spins and channel.
1. Spin set {1,2,3} is Fin 3 (index 0, 1, 2 for spins 1, 2, 3).
2. K_λ (Kchan) for −1/2 ≤ λ ≤ 1: diagonal (1 + 2λ)/3 ≥ 0 iff λ ≥ −1/2; off-diagonal (1 − λ)/3
   ≥ 0 iff λ ≤ 1; row sums (1 + 2λ)/3 + 2(1 − λ)/3 = 1. Each claim carries the λ hypothesis.
3. The hypothesis −1/2 ≤ λ ≤ 1 is an explicit hypothesis of every claim.

Trees.
4. Regular model: b integer ≥ 2, offspring count exactly b, so d = b; the offspring weight is
   the indicator of k = b (the tree is deterministic, only spins are random).
5. Poisson model: real d > 1, offspring i.i.d. Pois(d) with mass exp(−d) d^k / k!. The
   extinction is not removed (all probabilities are unconditional).
6. Vertices are finite words over ℕ (the child index at each step); the j-th child of a vertex
   is the word extended by j. Ordered children are consecutive from 0, which is the
   construction of fnd lines 21-31 (ordered children, offspring drawn at each vertex and then
   the spins of children through K).
7. The labelled finite tree is a Finset of (word, spin) pairs, one spin per vertex, with IsLabelled
   for validity. The weight of a labelled tree is the probability of the truncated ordered tree
   together with all its spins: root uniform (1/3), offspring weight for each vertex of depth
   below ℓ, and K for each non-root spin. The probability of extinction and deeper vertices is not
   needed: vertices at depth ℓ contribute no offspring factor.
8. Summability. advantage is an ENNReal tsum over the countable set of labelled trees, so no
   summability is assumed. Products in weight are finite products over finite trees.

Observation and posterior.
9. The model is the ORDERED observation O_ℓ (observed tree with sibling order, spins at depth ℓ
   only, no interior and no root spin). Lemma fnd:ordered says the ordered and the unlabelled
   depth observations give the same advantage; that lemma is cited, not stated.
10. The posterior is the ratio of two ENNReal tsums over labelled trees with the same
    observation (obs equality), for root spin s and for all root spins. When the observation
    has probability zero (denominator zero), the posterior is the uniform 1/3, a convention that
    affects nothing since the expectation weights such atoms by zero.
11. The denominators are probabilities of disjoint events of total mass one, so they are finite;
    toReal is applied only to finite values (fact of the model, not restated).
12. The total variation convention is half the ℓ¹ distance (fnd lines 152-161).

Advantage and limits.
13. a_ℓ is an expectation over tree and spins together, without conditioning on survival, so
    extinct trees count: a sum over all labelled trees of depth at most ℓ, with weight and TV.
14. Reconstruction: Recon a means there is a real L > 0 with a → ofReal L in ENNReal, a limit
    that is positive and finite. Non-reconstruction: a → 0. Both are Tendsto (never limUnder or
    lim). The printed "the limit exists" is stated as a separate theorem, with the
    nonincreasing property of Proposition fnd:limit.
15. The threshold theorem is stated in three parts (reconstruction direction, non-reconstruction
    direction including the equality case, and the iff as printed), in each model separately.
    Proposition fnd:supercritical is not stated separately (it is the reconstruction direction).
16. The negative-side sentence: for −1/2 ≤ λ < 0 reconstruction iff d > 4 and λ < −d^{−1/2};
    d^{−1/2} is Real.rpow with exponent −(1/2) on a positive base. The λ = −1/2 at branching four
    statement is its own theorem in each model.
17. Not stated: the proofs, the companion-level facts (first-moment bounds, information degradation
    as a separate lemma), and the remark that the regular and Poisson models share the observation.
-/

end

end ReaderC

end WrapC
