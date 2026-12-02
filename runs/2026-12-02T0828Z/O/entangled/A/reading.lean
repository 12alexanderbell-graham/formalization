import Mathlib

/-!
# Blind reading A of O103: threshold parallel repetition for finite-dimensional entangled games

Source: `entangled/sources/excerpts.tex` (abstract and Theorem 1.1 of the introduction).

Conventions.
* A finite-dimensional complex Hilbert space of dimension `n` is modelled as `Fin n → ℂ` with the
  standard inner product; every finite-dimensional complex Hilbert space is isometric to one of
  these, so nothing is lost.
* The tensor product `H_A ⊗ H_B` is modelled as `Fin dA × Fin dB → ℂ`, and the operator `M ⊗ N`
  is the Kronecker product `M ⊗ₖ N` of matrices, indexed by `Fin dA × Fin dB`.
* `⟨ψ, (M ⊗ N) ψ⟩` is `star ψ ⬝ᵥ ((M ⊗ₖ N) *ᵥ ψ)` (conjugate-linear in the first slot); we take
  its real part, which is the whole value because the operator is positive semidefinite.
* The entangled value is a predicate `IsEntangledValue G v` meaning `IsLUB` of the set of success
  probabilities, so no junk value of `sSup` is used.
-/

open scoped Kronecker BigOperators ComplexOrder
open Matrix Real

namespace ReaderA

/-- A finite two-player one-round game with question sets `X, Y`, answer sets `A, B`
(nonemptiness and finiteness are imposed as instance arguments where used), a probability
distribution `μ` on `X × Y` and a Boolean acceptance predicate `V`. -/
structure Game (X Y A B : Type) [Fintype X] [Fintype Y] where
  μ : X × Y → ℝ
  μ_nonneg : ∀ q, 0 ≤ μ q
  μ_sum : ∑ q, μ q = 1
  V : X → Y → A → B → Bool

/-- A POVM on `ℂ^n` for each question `q : Q` with outcomes in `Ans`: positive (semidefinite)
operators summing to the identity. -/
structure POVM (Q Ans : Type) [Fintype Ans] (n : ℕ) where
  op : Q → Ans → Matrix (Fin n) (Fin n) ℂ
  pos : ∀ q a, (op q a).PosSemidef
  sum_eq_one : ∀ q, ∑ a, op q a = 1

/-- A finite-dimensional entangled strategy with local dimensions `dA, dB`: a unit vector
`ψ ∈ ℂ^dA ⊗ ℂ^dB` and POVMs `M_x^a` for Alice, `N_y^b` for Bob. -/
structure Strategy (X Y A B : Type) [Fintype A] [Fintype B] (dA dB : ℕ) where
  ψ : Fin dA × Fin dB → ℂ
  unit : star ψ ⬝ᵥ ψ = 1
  M : POVM X A dA
  N : POVM Y B dB

/-- `⟨ψ, T ψ⟩`, as a real number (real part). -/
noncomputable def expect {ι : Type} [Fintype ι] (ψ : ι → ℂ) (T : Matrix ι ι ℂ) : ℝ :=
  (star ψ ⬝ᵥ (T *ᵥ ψ)).re

/-- `⟨ψ, (M_x^a ⊗ N_y^b) ψ⟩`. -/
noncomputable def Strategy.corr {X Y A B : Type} [Fintype A] [Fintype B] {dA dB : ℕ}
    (s : Strategy X Y A B dA dB) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  expect s.ψ (s.M.op x a ⊗ₖ s.N.op y b)

/-- Success probability `∑_{x,y,a,b} μ(x,y) V(x,y,a,b) ⟨ψ, M_x^a ⊗ N_y^b ψ⟩`. -/
noncomputable def successProb {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {dA dB : ℕ} (s : Strategy X Y A B dA dB) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ (x, y) * (if G.V x y a b then 1 else 0) * s.corr x y a b

/-- The set of success probabilities of all finite-dimensional entangled strategies. -/
def successSet {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) : Set ℝ :=
  {p | ∃ (dA dB : ℕ) (s : Strategy X Y A B dA dB), successProb G s = p}

/-- `v = ω*(G)`: `v` is the supremum (least upper bound) of the success probabilities over all
finite dimensions and all strategies. -/
def IsEntangledValue {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (v : ℝ) : Prop :=
  IsLUB (successSet G) v

/-- A finite-dimensional joint strategy for `k` repetitions: a strategy whose questions are
strings in `X^k`, `Y^k` and whose answers are strings in `A^k`, `B^k` (arbitrary joint POVMs). -/
abbrev RepStrategy (X Y A B : Type) [Fintype A] [Fintype B] (k dA dB : ℕ) :=
  Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) dA dB

/-- `W_k = ∑_i I_i`, `I_i = V(X_i, Y_i, A_i, B_i)`, as a function of the question and answer
strings. -/
def W {X Y A B : Type} [Fintype X] [Fintype Y] (G : Game X Y A B) (k : ℕ)
    (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A) (b : Fin k → B) : ℕ :=
  ∑ i, if G.V (x i) (y i) (a i) (b i) then 1 else 0

/-- `Pr[W_k ≥ t]` for a `k`-fold joint strategy, where the `k` question pairs are drawn
independently from `μ` and answers are produced by measuring `M_𝐱 ⊗ N_𝐲` on `ψ`. -/
noncomputable def probWinsAtLeast {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (k : ℕ) {dA dB : ℕ} (s : RepStrategy X Y A B k dA dB) (t : ℤ) : ℝ :=
  ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ a : Fin k → A, ∑ b : Fin k → B,
    (∏ i, G.μ (x i, y i)) * (if t ≤ (W G k x y a b : ℤ) then 1 else 0) * s.corr x y a b

/-- `d = |A| |B|`. -/
def ansCard (A B : Type) [Fintype A] [Fintype B] : ℕ := Fintype.card A * Fintype.card B

/-- The inequality (eq:main) with constant `κ0`, for every game, every `0 < δ < 1 - v`, every
`k ≥ 1` and every finite-dimensional joint strategy for `k` repetitions. -/
def MainBound (κ0 : ℝ) : Prop :=
  ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
    ∀ δ : ℝ, 0 < δ → δ < 1 - v →
    ∀ k : ℕ, 1 ≤ k →
    ∀ (dA dB : ℕ) (s : RepStrategy X Y A B k dA dB),
      probWinsAtLeast G k s ⌈(v + δ) * k⌉ ≤
        Real.exp (-(κ0 * δ ^ 5 / (1 + Real.log (ansCard A B))) * k)

/-- The same inequality for the supremum over all finite-dimensional joint strategies for `k`
repetitions (the supremum is again rendered with `IsLUB`). -/
def SupBound (κ0 : ℝ) : Prop :=
  ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
    ∀ δ : ℝ, 0 < δ → δ < 1 - v →
    ∀ k : ℕ, 1 ≤ k →
    ∀ P : ℝ, IsLUB {q | ∃ (dA dB : ℕ) (s : RepStrategy X Y A B k dA dB),
        probWinsAtLeast G k s ⌈(v + δ) * k⌉ = q} P →
      P ≤ Real.exp (-(κ0 * δ ^ 5 / (1 + Real.log (ansCard A B))) * k)

/-- Theorem 1.1 (Threshold parallel repetition), eq:main: there is a universal constant
`κ0 > 0` such that (eq:main) holds. -/
theorem reading_thm_main : ∃ κ0 : ℝ, 0 < κ0 ∧ MainBound κ0 := sorry

/-- Theorem 1.1, last sentence: the same inequality, with the same universal constant `κ0`,
holds for the supremum over those strategies. -/
theorem reading_thm_sup : ∃ κ0 : ℝ, 0 < κ0 ∧ MainBound κ0 ∧ SupBound κ0 := sorry

/-- Abstract, last sentence: for each fixed question distribution there is a rate cubic in
`δ`. Rendered (weakest reading) as: for each fixed game `G` there is `κ > 0` (depending on `G`
only, in particular on the fixed question distribution `μ`) such that for every `0 < δ < 1 - v`,
every `k ≥ 1` and every finite-dimensional joint strategy,
`Pr[W_k ≥ ⌈(v + δ) k⌉] ≤ exp(-κ δ^3 k)`. -/
theorem reading_abstract_cubic :
    ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
      [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
      (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 - v →
        ∀ k : ℕ, 1 ≤ k →
        ∀ (dA dB : ℕ) (s : RepStrategy X Y A B k dA dB),
          probWinsAtLeast G k s ⌈(v + δ) * k⌉ ≤ Real.exp (-(κ * δ ^ 3) * k) := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

1. Hilbert spaces and tensor product. Finite-dimensional complex Hilbert spaces are `Fin n → ℂ`;
   `H_A ⊗ H_B` is `Fin dA × Fin dB → ℂ`; `M ⊗ N` is the Kronecker product `M ⊗ₖ N`
   (`Matrix.kroneckerMap (· * ·)`), whose index type is `Fin dA × Fin dB`, matching the vector.
   Dimensions `dA = 0` or `dB = 0` are allowed syntactically but admit no unit vector, so they
   contribute no strategy.
2. "Positive operators" is read as positive semidefinite (`Matrix.PosSemidef`, which includes
   Hermitian), the standard operator-theoretic meaning; POVM elements must sum to the identity
   `1` for each question.
3. Unit vector: `star ψ ⬝ᵥ ψ = 1` (i.e. squared norm one).
4. `⟨ψ, T ψ⟩` is taken as the real part of `star ψ ⬝ᵥ (T *ᵥ ψ)`. For positive semidefinite `T`
   (and Kronecker products of such are positive semidefinite) the imaginary part is zero, so
   nothing is discarded.
5. `μ` is a real-valued probability vector on `X × Y` (nonnegative, summing to one); arbitrary
   correlation is allowed, as the abstract stresses. `V` takes values in `Bool` (the Boolean
   predicate into `{0,1}`), turned into `0/1` by `if`.
6. Nonemptiness: the text requires nonempty question and answer sets; these are instance
   hypotheses `[Nonempty _]` in the statements. Finiteness is `Fintype`.
7. Entangled value: `ω*(G)` is not defined with `sSup` but as the predicate
   `IsEntangledValue G v := IsLUB (successSet G) v`. The success set is nonempty (dimension one,
   deterministic answers) and bounded above by one, so such `v` exists and is unique; the
   theorem hypotheses are therefore not vacuous. Supremum over "all finite dimensions" is the
   existential over `dA dB : ℕ` in `successSet`.
8. k-fold repetition: question strings `Fin k → X`, `Fin k → Y`, answer strings `Fin k → A`,
   `Fin k → B`; a joint strategy is a `Strategy` for these string types, so the POVMs are
   arbitrary joint POVMs (the shared state may have any finite dimension). The product
   distribution is `∏ i, μ (x i, y i)`.
9. `W_k` is a natural number; the threshold `⌈(v + δ) k⌉` is the integer ceiling `Int.ceil`,
   compared with `W_k` cast to `ℤ`, so there is no ℕ-subtraction or `Nat.ceil` truncation issue.
   `Pr[W_k ≥ t]` is the explicit sum over all question and answer strings of
   `μ^k(x, y) · 1[W_k ≥ t] · ⟨ψ, M_x^a ⊗ N_y^b ψ⟩`.
10. `d = |A| |B|` is cast to `ℝ`; since `A`, `B` are nonempty, `d ≥ 1` and `Real.log d ≥ 0`, so
   no junk logarithm and `1 + log d ≥ 1` (no division by zero). Logarithm is natural (`Real.log`).
11. The bound is `exp(-(κ0 δ^5 / (1 + log d)) k)` with the exponent of `δ` exactly 5 as printed.
12. Universality of `κ0`: the existential over `κ0` is placed outside the quantification over
   all games (all finite types `X Y A B` in `Type`), all `δ`, `k` and all strategies.
13. "The same inequality holds for the supremum over those strategies": rendered as `SupBound κ0`,
   asserting that any least upper bound `P` of the set of probabilities over all
   finite-dimensional joint strategies (for fixed `G, δ, k`) satisfies the same bound; the
   theorem `reading_thm_sup` asserts that one `κ0 > 0` works for both the per-strategy and the
   supremum form ("the same inequality" read as "with the same constant"). The supremum exists
   (the set is nonempty and bounded by one), so this is not vacuous.
14. Abstract sentences. "Exponential decay ... uniformly over all finite-dimensional joint
   strategies", "arbitrary correlated question distributions", "every `0 < δ < 1 - v` and
   `k ≥ 1`", and "universal rate proportional to `δ^5 / (1 + log(|A||B|))`" are all contained in
   Theorem 1.1. "Winning at least a `v + δ` fraction" is `W_k ≥ ⌈(v + δ) k⌉`, equivalent to
   `W_k ≥ (v + δ) k` for integer `W_k`.
   The only additional statement is the cubic rate for each fixed question distribution. Its
   exact form is not printed in the excerpt (dependence of the constant on `μ` only or also on
   the answer alphabets, presence of a `1 + log d` factor, and what "explicit" means). I chose
   the weakest reading that any such result implies: for each fixed game the decay rate is
   `κ δ^3 k` with `κ > 0` depending on the game but not on `δ`, `k` or the strategy.
   "Explicit" cannot be expressed by an existential and is dropped. A stronger alternative
   reading would let `κ` depend only on `(X, Y, μ)` and possibly add the factor
   `1 / (1 + log d)`.
15. Mixed states and purification (a remark in the text) are not formalized: only pure states
   are used, as the text says causes no loss.
-/
