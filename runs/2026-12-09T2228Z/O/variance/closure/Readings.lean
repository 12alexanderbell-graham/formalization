import Mathlib

/-!
# Blind reading A of `thm:variance` (Theorem 1.2, "Variance and influence")

Source: `sources/excerpts.tex` (introduction.tex lines 1-11 and 63-80, sha256 prefix cd3abc513a53ac5a).

  For every integer n ≥ 2, every Boolean function f on {0,1}^{E_n} invariant under vertex
  permutations, and every 0 < p < 1,   Var_p(f) ≤ 2^17 / (log n)^2 · I_p(f).
-/

namespace ReaderVA

open Finset

/-- `E_n = ([n] choose 2)`: the 2-element subsets of the vertex set. The vertex set `[n] = {1,…,n}`
is represented by `Fin n = {0,…,n-1}` (a relabelling by `i ↦ i+1`, which changes nothing since
every notion below is invariant under bijections of the vertex set). -/
def Edge (n : ℕ) : Type := {s : Finset (Fin n) // s.card = 2}

instance (n : ℕ) : Fintype (Edge n) := by unfold Edge; infer_instance
instance (n : ℕ) : DecidableEq (Edge n) := by unfold Edge; infer_instance

/-- A configuration (graph) `x ∈ {0,1}^{E_n}`; `x e = true` means edge `e` is present (coordinate 1). -/
abbrev Config (n : ℕ) : Type := Edge n → Bool

/-- A Boolean function `f : {0,1}^{E_n} → {0,1}`, valued in `Bool` (`true ↔ 1`). -/
abbrev BoolFun (n : ℕ) : Type := Config n → Bool

/-- The image of an edge `{i,j}` under a vertex permutation `σ`: the edge `{σ i, σ j}`. -/
def permEdge {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : Edge n) : Edge n :=
  ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map]; exact e.2⟩

/-- The action of a vertex permutation on configurations: `(σ · x)_e = x_{σ(e)}`, i.e. the graph
relabelled by `σ⁻¹`. Since invariance is required for every `σ`, the choice of `σ` vs `σ⁻¹` here
does not matter. -/
def permConfig {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (permEdge σ e)

/-- `f` is invariant under vertex permutations: `f (σ · x) = f x` for every `σ ∈ Sym([n])` and
every `x`. (Equivalently, `{x | f x = 1}` is a graph property in the sense of line 6.) -/
def VertexInvariant {n : ℕ} (f : BoolFun n) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), f (permConfig σ x) = f x

/-- The `{0,1} ⊆ ℝ` value of a Boolean. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

/-- Weight of a configuration under the product measure `μ_p` (edges present independently with
probability `p`): `μ_p({x}) = ∏_e p^{x_e} (1-p)^{1-x_e}`. Finite sum with explicit weights. -/
def weight {n : ℕ} (p : ℝ) (x : Config n) : ℝ :=
  ∏ e : Edge n, if x e then p else 1 - p

/-- Expectation under `μ_p` of a real function on configurations. -/
def expect {n : ℕ} (p : ℝ) (g : Config n → ℝ) : ℝ :=
  ∑ x : Config n, weight p x * g x

/-- `Var_p(f) = E_p[(f - E_p f)^2]` with `f` read as its 0/1 real value. -/
def variance {n : ℕ} (p : ℝ) (f : BoolFun n) : ℝ :=
  expect p (fun x => (ind (f x) - expect p (fun y => ind (f y))) ^ 2)

/-- `x_{e←b}`: `x` with coordinate `e` set to `b`. -/
def setCoord {n : ℕ} (x : Config n) (e : Edge n) (b : Bool) : Config n :=
  Function.update x e b

/-- Pivotal influence `I_{e,p}(f) = Pr_p(f(x_{e←1}) ≠ f(x_{e←0}))`. The probability is written over
the full configuration `x ~ μ_p`; the event does not depend on `x_e` (both `x_{e←1}` and `x_{e←0}`
overwrite it), and the weight factors as `(weight of x_e) · (weight of the other coordinates)` with
`p + (1-p) = 1`, so this equals the probability over the coordinates other than `e` alone. -/
def pivInfluence {n : ℕ} (p : ℝ) (f : BoolFun n) (e : Edge n) : ℝ :=
  expect p (fun x => if f (setCoord x e true) ≠ f (setCoord x e false) then 1 else 0)

/-- Total influence `I_p(f) = ∑_{e ∈ E_n} I_{e,p}(f)`. -/
def totalInfluence {n : ℕ} (p : ℝ) (f : BoolFun n) : ℝ :=
  ∑ e : Edge n, pivInfluence p f e

/-- Theorem 1.2 (`thm:variance`). `Real.log` is the natural logarithm; `n ≥ 2` gives
`log n ≥ log 2 > 0`, so the division is genuine. -/
theorem reading_variance (n : ℕ) (hn : 2 ≤ n) (f : BoolFun n) (hf : VertexInvariant f)
    (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    variance p f ≤ (2 : ℝ) ^ 17 / (Real.log (n : ℝ)) ^ 2 * totalInfluence p f := sorry

/- Sanity facts (proved, no `sorry`): the log in the denominator is positive on the claim's range. -/
theorem log_pos_of_two_le (n : ℕ) (hn : 2 ≤ n) : 0 < Real.log (n : ℝ) :=
  Real.log_pos (by exact_mod_cast hn)

end ReaderVA

/-!
## Ambiguities and choices

1. "Boolean function f on E_n" (theorem statement, line 24) is read as a function on
   `{0,1}^{E_n}` (line 16 says `f : {0,1}^{E_n} → {0,1}`); a function "on E_n" literally would have
   no meaningful variance under μ_p. Choice: `f : (Edge n → Bool) → Bool`.
2. Codomain: `Bool` with `true ↔ 1`. Var and influence use the real value `ind (f x) ∈ {0,1}`;
   `f(x_{e←1}) ≠ f(x_{e←0})` is the same in Bool as in {0,1} since `ind` is injective. A set-valued
   reading (`P = {x | f x}`) is equivalent by the same bijection.
3. Coordinates `{0,1}` represented by `Bool` (`true ↔ 1`, edge present). Bijective; μ_p gives
   weight p to `true`.
4. `[n]` represented as `Fin n` (0-based). The claim is invariant under relabelling of vertices.
5. E_n as `{s : Finset (Fin n) // s.card = 2}` (2-element subsets, i.e. edges of K_n, no loops).
6. Vertex action: σ acts on edges by `{i,j} ↦ {σ i, σ j}` and on configurations by precomposition.
   Invariance is demanded for all σ, so left/right action and σ vs σ⁻¹ make no difference.
7. μ_p: finite sum with explicit product weights `∏_e (p if x_e else 1-p)` rather than a Mathlib
   `Measure`: the space is finite, so this is exactly the product Bernoulli(p) measure, and it keeps
   every quantity a concrete real number with no measurability or integrability side conditions.
8. Var_p(f) = E[(f - E f)^2] (literal definition; equals E f - (E f)^2 for 0/1-valued f, as weights
   sum to 1 for any p).
9. "Probability over all coordinates other than e" (line 16): implemented as the full expectation
   over x ~ μ_p of the indicator of the event; the event ignores x_e, and summing out x_e gives a
   factor p + (1-p) = 1, so the value equals the marginal probability over the other coordinates.
10. Logarithm: natural (line 12), `Real.log`. For n ≥ 2, `(n : ℝ) ≥ 2 > 1`, so `Real.log n > 0`
    (lemma `log_pos_of_two_le`); no division by zero (Lean's `x / 0 = 0` never triggers) and no log
    of a nonpositive number. `2^17 / (log n)^2 * I_p(f)` parses as `(2^17/(log n)^2) · I_p(f)`,
    matching the display.
11. No ℕ subtraction appears: `1 - p` is real subtraction. p is a real in the open interval (0,1)
    as stated; weights are then strictly positive. The theorem says no monotonicity is assumed, so
    none is added.
12. The "n" in the bound counts vertices, not edges (line 12 makes this explicit), so the log is of
    `n`, not of `|E_n| = n(n-1)/2`.
-/

namespace ReaderVB

/-- Vertices `[n]`, modelled as `Fin n` (0-indexed; bijective to {1..n}). -/
abbrev V (n : ℕ) := Fin n

/-- `E_n`: the 2-element subsets of the vertex set. -/
abbrev E (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

/-- A graph / configuration: `x e = true` means edge `e` present. -/
abbrev Config (n : ℕ) := E n → Bool

/-- Image of an edge under a vertex permutation. -/
def edgeMap {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : E n) : E n :=
  ⟨e.1.map σ.toEmbedding, by simpa using e.2⟩

/-- Action on configurations: edge `e` of `σ • x` is present iff `σ⁻¹ e` is present in `x`. -/
def act {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Config n) : Config n :=
  fun e => x (edgeMap σ⁻¹ e)

/-- Invariance under vertex permutations (Boolean-valued `f`). -/
def VertexInvariant {n : ℕ} (f : Config n → Bool) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (x : Config n), f (act σ x) = f x

/-- Product-measure weight of a configuration, edges independent with probability `p`. -/
noncomputable def weight {n : ℕ} (p : ℝ) (x : Config n) : ℝ :=
  ∏ e : E n, if x e then p else 1 - p

/-- 0/1 real value of a Boolean function. -/
def val (b : Bool) : ℝ := if b then 1 else 0

/-- Expectation under `μ_p` of a real function. -/
noncomputable def expect {n : ℕ} (p : ℝ) (g : Config n → ℝ) : ℝ :=
  ∑ x : Config n, weight p x * g x

/-- Variance under `μ_p` of the 0/1-valued function `f`. -/
noncomputable def Var {n : ℕ} (p : ℝ) (f : Config n → Bool) : ℝ :=
  expect p (fun x => (val (f x) - expect p (fun y => val (f y))) ^ 2)

/-- `x_{e←b}`. -/
def setEdge {n : ℕ} (x : Config n) (e : E n) (b : Bool) : Config n :=
  Function.update x e b

/-- Pivotal influence `I_{e,p}(f) = Pr_p(f(x_{e←1}) ≠ f(x_{e←0}))`. -/
noncomputable def infl {n : ℕ} (p : ℝ) (f : Config n → Bool) (e : E n) : ℝ :=
  expect p (fun x => if f (setEdge x e true) ≠ f (setEdge x e false) then 1 else 0)

/-- Total influence. -/
noncomputable def totalInfl {n : ℕ} (p : ℝ) (f : Config n → Bool) : ℝ :=
  ∑ e : E n, infl p f e

theorem reading_variance :
    ∀ n : ℕ, 2 ≤ n → ∀ f : Config n → Bool, VertexInvariant f →
      ∀ p : ℝ, 0 < p → p < 1 →
        Var p f ≤ (2 : ℝ) ^ 17 / (Real.log n) ^ 2 * totalInfl p f := sorry

/-!
Choices and ambiguities.

* Vertices `Fin n` (0-indexed) instead of `{1..n}`: isomorphic, invariance notion unchanged.
* `E n` = subtype of `Finset (Fin n)` of card 2 (literal "2-element subsets"); Fintype/DecidableEq come
  from Mathlib instances, so sums over `E n` and `E n → Bool` are finite sums.
* Configurations `E n → Bool`; `true` = edge present = 1.
* Action: `(σ•x)(e) = x(σ⁻¹ e)`, `σ e = image of e`. Invariance quantifies over all σ, so using σ or σ⁻¹
  gives the same condition (group closed under inverses).
* Measure: finite sum with explicit product weights `∏ e, (p or 1-p)`; no Mathlib measures, since the
  space is finite and this is literally the independent-edge probability. For 0<p<1 weights are positive
  and sum to 1.
* Boolean function: valued in `Bool`; `val` embeds to {0,1} ⊆ ℝ. A set `P` corresponds to its indicator;
  the claim only uses f ≠ comparisons and the 0/1 value in the variance, so choices are equivalent.
* Var_p(f) = E[(f - E f)^2] computed with 0/1 values (equals μ(1-μ)).
* `x_{e←b}` = `Function.update x e b`.
* Influence: sum over ALL configurations including coordinate e, with the full weight. The indicator does not
  depend on x e, and the weights of the two values of x e sum to p + (1-p) = 1, so this equals the
  probability over the other coordinates only.
* `I_p = ∑ e, I_{e,p}`.
* Log: `Real.log (n:ℝ)`, natural. For n ≥ 2, log n > 0 so no division by zero; the junk value (x/0 = 0)
  is avoided. No ℕ subtraction is used; `2^17` is in ℝ.
* p is real with 0<p<1 as hypotheses; outside that range weights may be negative, which is excluded.
* Monotonicity is not assumed (as in the source).
-/

end ReaderVB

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
