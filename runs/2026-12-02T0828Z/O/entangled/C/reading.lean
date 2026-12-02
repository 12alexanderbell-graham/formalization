import Mathlib

-- Reading C, target O, family `entangled` (O103). Written from the excerpt only.
-- Choices and ambiguities are listed in the comment block at the end of the file.

open scoped ComplexOrder

namespace ReaderC

/-- A finite two-player one-round game: finite question sets X, Y, finite answer sets A, B,
a probability distribution mu on X times Y, and a Boolean acceptance predicate V.
Nonemptiness of X, Y, A, B is assumed as a separate hypothesis in the statements. -/
structure Game (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  mu : X × Y → ℝ
  mu_nonneg : ∀ p, 0 ≤ mu p
  mu_sum : ∑ p, mu p = 1
  V : X → Y → A → B → Bool

/-- A finite-dimensional entangled strategy. The Hilbert spaces are C^n and C^m, and
H_A tensor H_B is identified with C^(n*m) indexed by `Fin n × Fin m`.
psi is a unit vector there. M x a and N y b are POVMs: positive semidefinite
matrices summing to the identity. -/
structure Strategy (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B] where
  n : ℕ
  m : ℕ
  psi : Fin n × Fin m → ℂ
  psi_unit : ∑ p, Complex.normSq (psi p) = 1
  M : X → A → Matrix (Fin n) (Fin n) ℂ
  M_psd : ∀ x a, (M x a).PosSemidef
  M_sum : ∀ x, ∑ a, M x a = 1
  N : Y → B → Matrix (Fin m) (Fin m) ℂ
  N_psd : ∀ y b, (N y b).PosSemidef
  N_sum : ∀ y, ∑ b, N y b = 1

/-- The quadratic form <v, T v> = sum_i conj(v_i) (T v)_i, with the inner product
linear in the second slot. -/
def quad {ι : Type} [Fintype ι] (T : Matrix ι ι ℂ) (v : ι → ℂ) : ℂ :=
  ∑ i, star (v i) * (T.mulVec v) i

/-- The complex number <psi, (M_x^a tensor N_y^b) psi>, with the tensor product of
matrices given by `Matrix.kronecker`. -/
noncomputable def Strategy.corr {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (S : Strategy X Y A B) (x : X) (y : Y) (a : A) (b : B) : ℂ :=
  quad (Matrix.kronecker (S.M x a) (S.N y b)) S.psi

/-- Success probability: sum over x, y, a, b of mu(x,y) V(x,y,a,b) <psi, (M tensor N) psi>.
The complex value is real for positive operators; we take its real part. -/
noncomputable def successProb {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (S : Strategy X Y A B) : ℝ :=
  ∑ x : X, ∑ y : Y, ∑ a : A, ∑ b : B,
    G.mu (x, y) * (if G.V x y a b then (1 : ℝ) else 0) * (S.corr x y a b).re

/-- v is the entangled value omega-star(G): the least upper bound of the success
probabilities over all finite-dimensional strategies. Stated as IsLUB, so no junk value
of sSup appears. The set is nonempty (dimension one strategies) and bounded by one. -/
def IsEntangledValue {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) (v : ℝ) : Prop :=
  IsLUB {r : ℝ | ∃ S : Strategy X Y A B, r = successProb G S} v

/-- W_k: number of wins sum_i V(x_i, y_i, a_i, b_i) over k repetitions, in ℕ. -/
def winCount {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {k : ℕ} (x : Fin k → X) (y : Fin k → Y) (a : Fin k → A) (b : Fin k → B) : ℕ :=
  ∑ i, if G.V (x i) (y i) (a i) (b i) then 1 else 0

/-- Product distribution of k independent question pairs: prod_i mu(x_i, y_i). -/
noncomputable def repMu {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {k : ℕ} (x : Fin k → X) (y : Fin k → Y) : ℝ :=
  ∏ i, G.mu (x i, y i)

/-- Pr[W_k >= t] for a joint finite-dimensional strategy S for k repetitions. The strategy S
is a Strategy whose question sets are the k-fold strings and whose answer sets are the k-fold
answer strings, so its POVMs are joint POVMs. The probability is the sum over joint question
and answer strings of prod mu times <psi, (M tensor N) psi> times the indicator of
W_k >= t. The threshold t is an integer, so no rounding junk appears. -/
noncomputable def repProb {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
    (G : Game X Y A B) {k : ℕ}
    (S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B)) (t : ℤ) : ℝ :=
  ∑ x : Fin k → X, ∑ y : Fin k → Y, ∑ a : Fin k → A, ∑ b : Fin k → B,
    repMu G x y * (S.corr x y a b).re *
      (if t ≤ (winCount G x y a b : ℤ) then (1 : ℝ) else 0)

-- Theorem 1.1 (eq:main). The universal constant kappa_0 is quantified before the game,
-- so it does not depend on G, v, delta, k or the strategy. The threshold is the integer
-- Int.ceil of (v + delta) * k. The exponent is -(kappa_0 * delta^5 / (1 + log d)) * k
-- with d = |A| * |B|, written exactly as in the excerpt.
theorem reading_main_bound :
    ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty X → Nonempty Y → Nonempty A → Nonempty B →
        ∀ (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
        ∀ δ : ℝ, 0 < δ → δ < 1 - v →
        ∀ k : ℕ, 1 ≤ k →
        ∀ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
          repProb G S ⌈(v + δ) * (k : ℝ)⌉ ≤
            Real.exp (-(κ0 * δ ^ 5 / (1 + Real.log ((Fintype.card A * Fintype.card B : ℕ) : ℝ))
              * (k : ℝ))) := sorry

-- Last sentence of Theorem 1.1: the same inequality for the supremum over strategies.
-- The supremum is written as IsLUB of the set of probabilities, so no sSup junk value appears.
-- The set is nonempty and bounded, so the IsLUB predicate pins down the supremum.
theorem reading_sup_bound :
    ∃ κ0 : ℝ, 0 < κ0 ∧
      ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
        Nonempty X → Nonempty Y → Nonempty A → Nonempty B →
        ∀ (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
        ∀ δ : ℝ, 0 < δ → δ < 1 - v →
        ∀ k : ℕ, 1 ≤ k →
        ∀ r : ℝ,
          IsLUB {p : ℝ | ∃ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
              p = repProb G S ⌈(v + δ) * (k : ℝ)⌉} r →
          r ≤ Real.exp (-(κ0 * δ ^ 5 / (1 + Real.log ((Fintype.card A * Fintype.card B : ℕ) : ℝ))
              * (k : ℝ))) := sorry

-- Abstract sentence not contained in Theorem 1.1: for each fixed question distribution
-- (here fixed G, which includes mu and V) there is an explicit cubic rate in delta.
-- The excerpt does not give the constant, so this formalizes only the existence of a
-- positive constant kappa (depending on G) with a cubic exponent in delta.
theorem reading_abstract_cubic_rate :
    ∀ (X Y A B : Type) [Fintype X] [Fintype Y] [Fintype A] [Fintype B],
      Nonempty X → Nonempty Y → Nonempty A → Nonempty B →
      ∀ (G : Game X Y A B) (v : ℝ), IsEntangledValue G v → v < 1 →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ δ : ℝ, 0 < δ → δ < 1 - v →
        ∀ k : ℕ, 1 ≤ k →
        ∀ S : Strategy (Fin k → X) (Fin k → Y) (Fin k → A) (Fin k → B),
          repProb G S ⌈(v + δ) * (k : ℝ)⌉ ≤ Real.exp (-(κ * δ ^ 3 * (k : ℝ))) := sorry

/-
Ambiguities and choices (reading C, O103):
1. Games: sets are Fintype with nonemptiness as hypotheses; mu is a real function with
   nonnegativity and sum one; V is Bool-valued, as "Boolean acceptance".
2. Hilbert spaces: C^n and C^m, with H_A tensor H_B identified with C^(n*m) indexed by
   Fin n times Fin m. The tensor product of operators is Matrix.kronecker. Unit vector:
   sum of normSq of coordinates equals one.
3. POVMs: PosSemidef matrices with sum equal to the identity, indexed by local question
   and answer. Pure states are used, as the excerpt says purification loses nothing.
4. <psi, T psi> is computed as sum conj(psi_i) (T psi)_i. The result is complex; the success
   probability takes its real part (it is real because each T is positive). This is a choice.
5. Entangled value: IsLUB over all strategies (any dimensions), avoiding sSup junk.
   Note: the excerpt says the supremum need not be attained; IsLUB does not require that.
6. Repetition: the k-fold game uses question strings Fin k -> X and answer strings
   Fin k -> A. The strategy is a Strategy over those types, so its POVMs are joint.
   The sampled pair distribution is prod_i mu(x_i, y_i), per the excerpt.
7. W_k is in ℕ; the threshold is Int.ceil((v+delta)*k) and the comparison is in ℤ.
   Pr[W_k >= t] is the sum of joint probabilities with the indicator.
8. Exponent: as printed, exp(-(kappa_0 delta^5/(1+log d)) k) with d = |A| |B| as a real.
   Since |A|, |B| are at least 1 (nonempty), the log argument is positive: no junk.
9. The abstract's explicit cubic rate: the excerpt gives no constant, so only an existence
   statement with exponent delta^3 is formalized (constant depends on G).
10. Abstract sentence "allows arbitrary correlated question distributions" is covered by
    the general mu in Game.
11. Not formalized: the purification remark, and "the supremum need not be attained".
-/

end ReaderC
