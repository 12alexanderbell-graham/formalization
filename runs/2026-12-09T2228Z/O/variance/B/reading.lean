import Mathlib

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
