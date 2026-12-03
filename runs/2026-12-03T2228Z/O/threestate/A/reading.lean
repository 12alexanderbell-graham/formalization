import Mathlib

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
