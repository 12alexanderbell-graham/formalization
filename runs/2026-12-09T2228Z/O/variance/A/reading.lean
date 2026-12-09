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
