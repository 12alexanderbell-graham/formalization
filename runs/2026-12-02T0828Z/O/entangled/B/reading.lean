import Mathlib

/-! Blind reading B of O103 (threshold parallel repetition for finite-dimensional entangled games). -/

open Matrix Kronecker ComplexOrder

namespace ReaderB

/-- A finite two-player one-round game: question sets `X`, `Y`, answer sets `A`, `B`
(finite, nonempty: see the hypotheses on the theorems), a probability distribution `μ` on `X × Y`
(real-valued, nonnegative, summing to 1) and a Boolean predicate `V`. -/
structure Game (X Y A B : Type) [Fintype X] [Fintype Y] where
  μ : X × Y → ℝ
  μ_nonneg : ∀ q, 0 ≤ μ q
  μ_sum : ∑ q, μ q = 1
  V : X → Y → A → B → Bool

/-- A finite-dimensional entangled strategy for question sets `X`,`Y` and answer sets `A`,`B`.
Alice's Hilbert space is `ℂ^dA` (indices `Fin dA`), Bob's is `ℂ^dB`; the tensor product
`ℂ^dA ⊗ ℂ^dB` is `ℂ^(dA*dB)` with basis indexed by `Fin dA × Fin dB`, and `M ⊗ N` is the
Kronecker product of matrices. `ψ` is a unit vector (`star ψ ⬝ᵥ ψ = 1`); `M x a`, `N y b` are
positive semidefinite with `∑ a, M x a = 1`, `∑ b, N y b = 1`. -/
structure Strategy (X Y A B : Type) [Fintype A] [Fintype B] where
  dA : ℕ
  dB : ℕ
  ψ : Fin dA × Fin dB → ℂ
  ψ_unit : star ψ ⬝ᵥ ψ = 1
  M : X → A → Matrix (Fin dA) (Fin dA) ℂ
  N : Y → B → Matrix (Fin dB) (Fin dB) ℂ
  M_psd : ∀ x a, (M x a).PosSemidef
  N_psd : ∀ y b, (N y b).PosSemidef
  M_sum : ∀ x, ∑ a, M x a = 1
  N_sum : ∀ y, ∑ b, N y b = 1

namespace Strategy

variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- `⟨ψ, (M_x^a ⊗ N_y^b) ψ⟩` (inner product conjugate-linear in the first slot), real part
(the imaginary part is zero since `M ⊗ N` is Hermitian). -/
noncomputable def corr (S : Strategy X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℝ :=
  (star S.ψ ⬝ᵥ ((S.M x a ⊗ₖ S.N y b) *ᵥ S.ψ)).re

end Strategy

namespace Game

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

/-- Success probability `∑ μ(x,y) V(x,y,a,b) ⟨ψ, M_x^a ⊗ N_y^b ψ⟩`. -/
noncomputable def success (G : Game X Y A B) (S : Strategy X Y A B) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.μ (x, y) * (if G.V x y a b then 1 else 0) * S.corr x y a b

/-- The set of success probabilities of all finite-dimensional entangled strategies
(dimensions range over all naturals, so no universe issue). -/
def successSet (G : Game X Y A B) : Set ℝ := Set.range (fun S : Strategy X Y A B => G.success S)

/-- `v = ω*(G)`, stated as a predicate (least upper bound) to avoid the junk value of `sSup`. -/
def IsEntangledValue (G : Game X Y A B) (v : ℝ) : Prop := IsLUB G.successSet v

/-- k-fold product distribution on `(Fin k → X) × (Fin k → Y)`: `μ^k(x,y) = ∏ μ(x_i,y_i)`. -/
def muPow (G : Game X Y A B) (k : ℕ) (q : (Fin k → X) × (Fin k → Y)) : ℝ :=
  ∏ i, G.μ (q.1 i, q.2 i)

/-- `W_k = ∑ I_i` for question strings and answer strings. -/
def W (G : Game X Y A B) (k : ℕ) (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A)
    (b : Fin k → B) : ℕ :=
  ∑ i, if G.V (x i) (y i) (a i) (b i) then 1 else 0

/-- `Pr[W_k ≥ t]` for a joint strategy (a strategy for the string game with joint POVMs). -/
noncomputable def probWin (G : Game X Y A B) (k : ℕ)
    (S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B)) (t : ℕ) : ℝ :=
  ∑ x, ∑ y, ∑ a, ∑ b, G.muPow k (x, y) * (if t ≤ G.W k x y a b then 1 else 0) * S.corr x y a b

end Game

/-- Theorem 1.1, first sentence: universal `κ₀ > 0`; for every game (nonempty finite sets) with
entangled value `v < 1`, every `0 < δ < 1 - v`, every `k ≥ 1`, every finite-dimensional joint
strategy, `Pr[W_k ≥ ⌈(v+δ)k⌉] ≤ exp(-(κ₀ δ^5 / (1 + log d)) k)`, `d = |A||B|`. -/
theorem reading_main :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        (G : Game X Y A B) (v : ℝ), G.IsEntangledValue v → v < 1 →
        ∀ δ : ℝ, 0 < δ → δ < 1 - v → ∀ k : ℕ, 1 ≤ k →
        ∀ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
          G.probWin k S ⌈(v + δ) * k⌉₊ ≤
            Real.exp (-(κ₀ * δ ^ 5 / (1 + Real.log ((Fintype.card A : ℝ) * Fintype.card B))) * k) :=
  sorry

/-- Theorem 1.1, last sentence: the same bound holds for the supremum over the strategies. -/
theorem reading_main_sup :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
        [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
        (G : Game X Y A B) (v : ℝ), G.IsEntangledValue v → v < 1 →
        ∀ δ : ℝ, 0 < δ → δ < 1 - v → ∀ k : ℕ, 1 ≤ k →
        ∀ s : ℝ,
          IsLUB (Set.range (fun S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B) =>
            G.probWin k S ⌈(v + δ) * k⌉₊)) s →
          s ≤ Real.exp (-(κ₀ * δ ^ 5 / (1 + Real.log ((Fintype.card A : ℝ) * Fintype.card B))) * k) :=
  sorry

/-- Abstract, last sentence (weak reading): for each fixed game (so fixed question distribution),
there is a rate `c > 0`, depending on the game, with cubic dependence on `δ`. -/
theorem reading_abstract_cubic_fixed_game
    (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
    (G : Game X Y A B) (v : ℝ) (hv : G.IsEntangledValue v) (hv1 : v < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ : ℝ, 0 < δ → δ < 1 - v → ∀ k : ℕ, 1 ≤ k →
      ∀ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
        G.probWin k S ⌈(v + δ) * k⌉₊ ≤ Real.exp (-(c * δ ^ 3) * k) :=
  sorry

/-- Abstract, last sentence (strong reading): the constant `c` depends only on the question
sets and the distribution `μ`, uniformly over answer sets and predicates. -/
theorem reading_abstract_cubic_fixed_distribution
    (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (μ : X × Y → ℝ) (hμ : ∀ q, 0 ≤ μ q) (hμ1 : ∑ q, μ q = 1) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (A B : Type) [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
        (V : X → Y → A → B → Bool) (v : ℝ),
        Game.IsEntangledValue (⟨μ, hμ, hμ1, V⟩ : Game X Y A B) v → v < 1 →
        ∀ δ : ℝ, 0 < δ → δ < 1 - v → ∀ k : ℕ, 1 ≤ k →
        ∀ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
          Game.probWin (⟨μ, hμ, hμ1, V⟩ : Game X Y A B) k S ⌈(v + δ) * k⌉₊
            ≤ Real.exp (-(c * δ ^ 3) * k) :=
  sorry

/-
AMBIGUITIES AND CHOICES.
* Tensor product: ℂ^dA ⊗ ℂ^dB is modelled as vectors indexed by Fin dA × Fin dB, operators are
  matrices, M ⊗ N is `Matrix.kroneckerMap` (`⊗ₖ`), and ⟨ψ, Tψ⟩ is `star ψ ⬝ᵥ (T *ᵥ ψ)`, real part
  taken (it is real for Hermitian T). "All finite dimensions": every dA, dB : ℕ; ψ unit forces
  dA, dB ≥ 1. Hilbert spaces are WLOG coordinate spaces.
* Mathlib's `Matrix.PosSemidef` for "positive operator".
* ω*(G): a predicate `IsLUB` of the set of success probabilities. A value exists (set nonempty
  since A,B nonempty - a 1-dimensional strategy; bounded by 1) but that is not stated; the
  theorems quantify over v with IsLUB, so there are no junk sSup values and no vacuity beyond
  that. Stated hypotheses `v < 1`, `δ < 1 - v`.
* μ is real-valued, nonnegative, sum 1 (not PMF/ENNReal). V is Bool.
* Repetition: the k-fold game is a Strategy on question types `Fin k → X` etc. with answer types
  `Fin k → A`, so joint POVMs M_x^a for strings are exactly Strategy.M. Pr[W_k ≥ t] =
  ∑_{x,y} μ^k(x,y) ∑_{a,b} 1[W ≥ t] ⟨ψ, M_x^a ⊗ N_y^b ψ⟩ (so a, b are drawn from the Born
  distribution, which is a probability distribution since the POVMs sum to 1).
* Threshold ⌈(v+δ)k⌉ is `Nat.ceil`; v ≥ 0 (as an upper bound of nonnegative probabilities), so the
  argument is positive and no negative-argument junk arises.
* d = |A||B| as real `Fintype.card A * Fintype.card B ≥ 1`, so `Real.log` argument is positive
  (A, B nonempty); denominator 1 + log d ≥ 1 > 0.
* κ₀ is a single real before all the games (universal) - its universe is also fixed by taking
  all types in `Type` (Type 0).
* "k ≥ 1" given as `1 ≤ k`. The natural exponent is `-(κ₀ δ^5 / (1 + log d)) * k`, as printed.
* Last sentence of Theorem 1.1: "the supremum over those strategies" is taken as IsLUB of the
  set of probabilities for the given k, v, δ (supremum exists since the set is nonempty, bounded).
* Abstract: "uniformly over all finite-dimensional joint strategies" and "arbitrary correlated
  question distributions" and "every 0<δ<1-v, k≥1" are already in the statement of Theorem 1.1;
  "universal rate proportional to δ^5/(1+log(|A||B|))" is the κ₀. "explicit cubic rate" is
  not formalizable as explicit (the excerpt gives no formula); I state existence of c > 0
  with δ^3, c depending on the game (reading_abstract_cubic_fixed_game) or only on
  (X, Y, μ) (reading_abstract_cubic_fixed_distribution, strong reading; the weaker may be
  what is intended). In neither is a dependence on log d included.
* The first theorem is in the form "∃ κ₀, ∀ games" with the games in `Type` (universe 0).
* The mixed-state remark and "pure states cause no loss" are explanatory, not stated.
-/

end ReaderB
