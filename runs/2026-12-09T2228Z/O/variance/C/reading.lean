import Mathlib

/-!
Blind reading, reader C, of `thm:variance` (sections/introduction.tex, lines 63-80).
Written from the brief and the TeX excerpt only, plus Mathlib names.
-/

namespace ReaderVC

/-- `E_n = binom [n] 2`: the 2-element subsets of `Fin n` (the vertices `[n]`), as a subtype
of `Finset (Fin n)`. -/
abbrev E (n : ℕ) := {e : Finset (Fin n) // e.card = 2}

/-- A configuration `x ∈ {0,1}^{E_n}`, with `x e = true` meaning the edge `e` is present
(Bool-valued; the brief allows Bool, and we use Bool for the coordinates). -/
abbrev Config (n : ℕ) := E n → Bool

/-- Action of a vertex permutation on edges: `σ · {a,b} = {σ a, σ b}`. The image has
card 2 because `σ` is injective, so `Finset.card_map` applies. -/
def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : E n) : E n :=
  ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩

/-- Action on configurations: `(σ·x)(e) = x(σ⁻¹ · e)`, so the graph `σ·x` has edge `e`
present iff `x` has edge `σ⁻¹ e`. This is a genuine (right) action of the permutation group. -/
def actConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (permEdge σ⁻¹ e)

/-- `f` is invariant under vertex permutations: `f (σ·x) = f x` for all `σ` and `x`. -/
def Invariant {n : ℕ} (f : Config n → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), f (actConfig σ x) = f x

/-- Product measure `μ_p` on `{0,1}^{E_n}` as a finite sum with explicit weights:
`μ_p({x}) = ∏_e (p if x e, else 1 - p)`. Weights are nonnegative for `0 ≤ p ≤ 1`
and sum to 1 over all configurations. -/
def weight {n : ℕ} (p : ℝ) (x : Config n) : ℝ :=
  ∏ e : E n, (if x e then p else 1 - p)

/-- Expectation `E_p[h] = ∑_x μ_p({x}) h(x)` under the product measure. -/
def expect {n : ℕ} (p : ℝ) (h : Config n → ℝ) : ℝ :=
  ∑ x : Config n, weight p x * h x

/-- Probability `Pr_p(A) = E_p[1_A]` of an event `A` on configurations. -/
def prob {n : ℕ} (p : ℝ) (A : Config n → Prop) [DecidablePred A] : ℝ :=
  expect p (fun x => if A x then 1 else 0)

/-- The 0/1-valued indicator of a Boolean function, as a real function. -/
def ind {n : ℕ} (f : Config n → Bool) (x : Config n) : ℝ :=
  if f x then 1 else 0

/-- Variance `Var_p(f) = E_p[(g - E_p g)^2]` with `g = ind f` 0/1-valued. -/
def variance {n : ℕ} (p : ℝ) (f : Config n → Bool) : ℝ :=
  expect p (fun x => (ind f x - expect p (ind f)) ^ 2)

/-- `x_{e←b}`: configuration `x` with coordinate `e` overwritten by `b`. -/
def setEdge {n : ℕ} (x : Config n) (e : E n) (b : Bool) : Config n :=
  Function.update x e b

/-- Pivotal influence `I_{e,p}(f) = Pr_p(f(x_{e←1}) ≠ f(x_{e←0}))`.

Choice: the probability is taken under the full product measure `μ_p` on all of
`{0,1}^{E_n}`, not under the measure on the coordinates other than `e` alone. The event
`f(x_{e←1}) ≠ f(x_{e←0})` does not depend on the value of `x e` (both terms overwrite
coordinate `e`), so the full-measure probability equals the probability over the other
coordinates (the factor for `e` sums to 1). -/
def pivotal {n : ℕ} (p : ℝ) (f : Config n → Bool) (e : E n) : ℝ :=
  prob p (fun x => f (setEdge x e true) ≠ f (setEdge x e false))

/-- Total influence `I_p(f) = ∑_{e ∈ E_n} I_{e,p}(f)`. -/
def totalInfluence {n : ℕ} (p : ℝ) (f : Config n → Bool) : ℝ :=
  ∑ e : E n, pivotal p f e

/-- Claim (Theorem 1.2 `thm:variance`): for every `n ≥ 2`, every vertex-permutation-invariant
Boolean `f` on `E_n`, and every `0 < p < 1`,
`Var_p(f) ≤ 2^17 / (log n)^2 · I_p(f)`, with natural log.
Since `n ≥ 2`, `Real.log n > 0`, so the constant is finite (no division by zero). -/
theorem reading_variance :
    ∀ (n : ℕ), 2 ≤ n → ∀ (f : Config n → Bool), Invariant f →
      ∀ (p : ℝ), 0 < p → p < 1 →
        variance p f ≤ ((2 : ℝ) ^ 17 / (Real.log (n : ℝ)) ^ 2) * totalInfluence p f := by
  sorry

/-!
## Ambiguities and choices (reader C)

1. `E_n` is the 2-element subsets of `Fin n` (vertices), via the subtype
   `{e : Finset (Fin n) // e.card = 2}`. Not `Sym2` (no diagonal to filter out).
2. Configurations are `E n → Bool`. `Bool` is used for coordinates and for `f`.
   The variance and influences are computed on the 0/1 indicator `ind f : Config n → ℝ`,
   whose values are exactly `{0,1} ⊆ ℝ`. So the claim is the same whether `f` is read as
   Bool-valued or as `{0,1}`-valued: the two are in bijection via `ind`.
3. Vertex-permutation action: `permEdge σ {a,b} = {σ a, σ b}` (via `Finset.map` of the
   embedding `σ.toEmbedding`); configurations act by `(σ·x)(e) = x(σ⁻¹ e)`. Invariance is
   `f (σ·x) = f x` for all `σ, x`. Using `σ` instead of `σ⁻¹` in the action gives the same
   set of invariant functions, because `σ ↦ σ⁻¹` is a bijection of the permutation group.
4. Product measure `μ_p`: the explicit weight `∏_e (if x e then p else 1-p)` on the finite
   set of configurations, rather than Mathlib's `Measure.pi` of Bernoulli measures. Both
   give the same law on the finite space; the finite sum keeps everything decidable and
   avoids measurability side conditions.
5. `Var_p(f)` is the centered second moment `E_p[(g - E_p g)^2]` (not `E[g^2] - E[g]^2`;
   these are equal for a probability measure, but the centered form is the literal reading).
6. `x_{e←b}` is `Function.update x e b`.
7. Pivotal influence: full-measure probability, as explained in the `pivotal` docstring.
   Under the alternative reading (probability over the other coordinates only), the value
   is identical because the event does not depend on `x e`.
8. `I_p(f)` is the sum over all `e ∈ E_n` of the pivotal influences. No normalisation.
9. Natural log: `Real.log` is the natural logarithm. For `n ≥ 2`, `(n : ℝ) ≥ 2 > 1`, so
   `Real.log (n : ℝ) > 0` and `(Real.log n)^2 > 0`: no division by zero. The
   hypothesis `2 ≤ n` in the claim keeps us out of the junk region (`n = 0, 1`, where
   `Real.log 1 = 0` would make the constant undefined in the mathematics).
   Natural-number subtraction does not occur anywhere; `1 - p` is real with `0 < p < 1`.
10. `p` range: `0 < p < 1` as stated. Nothing else is assumed, in particular no
    monotonicity. The weights are then in `[0,1]` and sum to 1.
11. `2^17` is `(2:ℝ)^17`, computed in ℝ.
-/

end ReaderVC
