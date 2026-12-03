import Mathlib

/-!
# Blind reading A of O141: the entropy photon-number inequality

Fock space of `n` bosonic modes is `lp` over multi-indices `Fin n → ℕ` with exponent two, with
the number basis given by `lp.single`. States are bounded operators admitting a spectral
decomposition with nonnegative summable eigenvalues of total mass one. Entropy is the Shannon
entropy of those eigenvalues, valued in extended nonnegative reals. The beam splitter is encoded
through the expansion of the rotated creation operators on the joint vacuum, and the output state
through its number-basis matrix elements (partial trace over the complementary rotated modes).
Ambiguities and choices are listed in the comment block at the end of the file.
-/

open scoped ENNReal NNReal BigOperators

namespace ReaderA
namespace EPNI

/-! ## Fock space, number basis, annihilation operators -/

/-- Multi-indices `k = (k_1, …, k_n) ∈ ℕⁿ` labelling the number basis. -/
abbrev Idx (n : ℕ) := Fin n → ℕ

/-- The `n`-mode Fock space `ℓ²(ℕⁿ)`. -/
noncomputable abbrev Fock (n : ℕ) := lp (fun _ : Idx n => ℂ) 2

/-- Bounded operators on the `n`-mode Fock space. -/
noncomputable abbrev Op (n : ℕ) := Fock n →L[ℂ] Fock n

/-- Number-basis vector `|k⟩`. -/
noncomputable def ket {n : ℕ} (k : Idx n) : Fock n := lp.single 2 k (1 : ℂ)

/-- Matrix element `⟨k|ρ|k'⟩` (Mathlib's inner product is conjugate-linear on the left). -/
noncomputable def mel {n : ℕ} (ρ : Op n) (k k' : Idx n) : ℂ := inner ℂ (ket k) (ρ (ket k'))

/-- The multi-index `m + e_j`. -/
def raise {n : ℕ} (j : Fin n) (m : Idx n) : Idx n := Function.update m j (m j + 1)

/-- Annihilation operator `a_j` acting on coefficient sequences:
`(a_j ψ)(m) = √(m_j + 1) ψ(m + e_j)`, equivalently `a_j |k⟩ = √k_j |k - e_j⟩`
(written without natural-number subtraction). It is defined on every sequence; its
operator domain is `annihilationDomain j` below. -/
noncomputable def annihilate {n : ℕ} (j : Fin n) (ψ : Idx n → ℂ) : Idx n → ℂ :=
  fun m => (Real.sqrt ((m j : ℝ) + 1) : ℂ) * ψ (raise j m)

/-- Domain of the (unbounded, closed) annihilation operator `a_j` in `ℓ²(ℕⁿ)`. -/
def annihilationDomain {n : ℕ} (j : Fin n) : Set (Fock n) :=
  {ψ | Memℓp (annihilate j (⇑ψ)) 2}

/-- Eigenvalue of the total number operator `N = ∑ⱼ a_j† a_j` on `|k⟩`: `∑ⱼ k_j`
(indeed `‖a_j |k⟩‖² = k_j`). -/
def totalNumber {n : ℕ} (k : Idx n) : ℕ := ∑ j, k j

/-! ## States, energy, entropy -/

/-- A spectral decomposition `ρ = ∑ᵢ pᵢ |ψᵢ⟩⟨ψᵢ|` with `pᵢ ≥ 0`, `∑ pᵢ = 1`, the `ψᵢ` with
`pᵢ ≠ 0` orthonormal, converging strongly. The existence of such a decomposition is exactly
"positive trace-class of trace one". -/
structure EigenDecomp {n : ℕ} (ρ : Op n) where
  p : ℕ → ℝ
  ψ : ℕ → Fock n
  p_nonneg : ∀ i, 0 ≤ p i
  sum_one : HasSum p 1
  orthonormal : ∀ i j, p i ≠ 0 → p j ≠ 0 → inner ℂ (ψ i) (ψ j) = if i = j then 1 else 0
  repr : ∀ x : Fock n, HasSum (fun i => ((p i : ℂ) * inner ℂ (ψ i) x) • ψ i) (ρ x)

/-- A density operator (state) on `n` modes: positive, trace class, trace one. -/
def IsState {n : ℕ} (ρ : Op n) : Prop := Nonempty (EigenDecomp ρ)

/-- Mean total photon number `Tr ρ ∑ⱼ a_j† a_j = ∑_k (∑ⱼ k_j) ⟨k|ρ|k⟩`, valued in `[0, ∞]`
(monotone limit of the bounded truncations `N 1_{N ≤ K}`). -/
noncomputable def energy {n : ℕ} (ρ : Op n) : ℝ≥0∞ :=
  ∑' k : Idx n, ENNReal.ofReal ((totalNumber k : ℝ) * (mel ρ k k).re)

/-- Von Neumann entropy `S(ρ) = -Tr ρ log ρ = ∑ᵢ -pᵢ log pᵢ` through the eigenvalues, valued in
`[0, ∞]` (with `0 log 0 = 0`, built into `Real.negMulLog`). All decompositions of a state give
the same value, so the infimum is that common value. -/
noncomputable def entropy {n : ℕ} (ρ : Op n) : ℝ≥0∞ :=
  ⨅ D : EigenDecomp ρ, ∑' i, ENNReal.ofReal (Real.negMulLog (D.p i))

/-- `g(t) = (t+1) log(t+1) - t log t` for `t ≥ 0`, with `0 log 0 = 0`. -/
noncomputable def g (t : ℝ) : ℝ := Real.negMulLog t - Real.negMulLog (t + 1)

/-! ## Thermal states and beam-splitter mixing -/

/-- `τ` is the `n`-mode product thermal state with mean photon number `r ≥ 0` per mode:
`⟨k|τ|k'⟩ = δ_{kk'} ∏ⱼ r^{k_j} / (r+1)^{k_j+1}`; at `r = 0` this is the vacuum
(`0 ^ 0 = 1`). -/
def IsThermal {n : ℕ} (r : ℝ) (τ : Op n) : Prop :=
  ∀ k k' : Idx n, mel τ k k' =
    if k = k' then ((∏ j, r ^ (k j) / (r + 1) ^ (k j + 1) : ℝ) : ℂ) else 0

/-- One-mode amplitude `⟨m, m'|_{ab} (c†)^k (d†)^l |0⟩ / √(k! l!)` where
`c† = √η a† + √(1-η) b†` and `d† = -√(1-η) a† + √η b†` (the real orthogonal rotation
`(c, d) = R (a, b)`), using `(a†)^p (b†)^q |0⟩ = √(p! q!) |p, q⟩`. -/
noncomputable def bsAmp (η : ℝ) (k l m m' : ℕ) : ℝ :=
  (∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal l,
      if x.1 + y.1 = m ∧ x.2 + y.2 = m' then
        (k.choose x.1 : ℝ) * (l.choose y.1 : ℝ) *
          Real.sqrt η ^ x.1 * Real.sqrt (1 - η) ^ x.2 *
          (-Real.sqrt (1 - η)) ^ y.1 * Real.sqrt η ^ y.2 *
          Real.sqrt ((m.factorial : ℝ) * (m'.factorial : ℝ))
      else 0) /
    Real.sqrt ((k.factorial : ℝ) * (l.factorial : ℝ))

/-- Pairs `(m, m')` of `a`/`b` occupation numbers with `m_j + m'_j = k_j + l_j` for all `j`:
the only ones on which `|k, l⟩_{cd}` has nonzero `ab`-number-basis coefficients (passive mixing
preserves the number in each mode pair). -/
def pairs {n : ℕ} (k l : Idx n) : Finset (Fin n → ℕ × ℕ) :=
  Fintype.piFinset fun j => Finset.HasAntidiagonal.antidiagonal (k j + l j)

/-- `n`-mode amplitude `⟨m, m'|_{ab} |k, l⟩_{cd}` (product over modes). -/
noncomputable def bsAmpN {n : ℕ} (η : ℝ) (k l : Idx n) (p : Fin n → ℕ × ℕ) : ℝ :=
  ∏ j, bsAmp η (k j) (l j) (p j).1 (p j).2

/-- `ρC` is the reduced state of the modes `c_j = √η a_j + √(1-η) b_j` of the joint input
`ρA ⊗ ρB`, i.e. the partial trace over the complementary modes `d_j` in the rotated number basis:
`⟨k|ρC|k'⟩ = ∑_l ⟨k,l|_{cd} (ρA ⊗ ρB) |k',l⟩_{cd}`, with
`⟨m,m'|ρA ⊗ ρB|μ,μ'⟩ = ⟨m|ρA|μ⟩⟨m'|ρB|μ'⟩`. -/
def IsBSOutput {n : ℕ} (η : ℝ) (ρA ρB ρC : Op n) : Prop :=
  ∀ k k' : Idx n,
    HasSum
      (fun l : Idx n =>
        ∑ p ∈ pairs k l, ∑ p' ∈ pairs k' l,
          ((bsAmpN η k l p * bsAmpN η k' l p' : ℝ) : ℂ) *
            mel ρA (fun j => (p j).1) (fun j => (p' j).1) *
            mel ρB (fun j => (p j).2) (fun j => (p' j).2))
      (mel ρC k k')

/-! ## Reading theorems -/

/-- Well-definedness of `g⁻¹` (text after eq. g-definition): `g` increases from zero to
infinity on `[0, ∞)`, so every `s ≥ 0` has a unique preimage `r ≥ 0`. -/
theorem reading_g_inverse (s : ℝ) (hs : 0 ≤ s) : ∃! r : ℝ, 0 ≤ r ∧ g r = s := sorry

/-- Well-definedness of `ρ_C`: for states `ρA, ρB` the reduced output exists, is unique among
bounded operators, and is a state. -/
theorem reading_output_wellDefined (n : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρA ρB : Op n) (hA : IsState ρA) (hB : IsState ρB) :
    ∃ ρC : Op n, IsBSOutput η ρA ρB ρC ∧ IsState ρC ∧
      ∀ ρC' : Op n, IsBSOutput η ρA ρB ρC' → ρC' = ρC := sorry

/-- Existence and uniqueness of the product thermal state `τ_r`, and `S(τ_r) = n g(r)`
(eq. thermal-moments), with finite mean energy `n r`. -/
theorem reading_thermal_wellDefined (n : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    ∃ τ : Op n, IsThermal r τ ∧ IsState τ ∧
      energy τ = ENNReal.ofReal (n * r) ∧ entropy τ = ENNReal.ofReal (n * g r) ∧
      ∀ τ' : Op n, IsThermal r τ' → τ' = τ := sorry

/-- Theorem thm:epni (entropy photon-number inequality). The entropies are finite (part of the
meaning of the printed inequality), and with `r_X = g⁻¹(S(ρ_X)/n)` (unique by
`reading_g_inverse`), `r_C ≥ η r_A + (1-η) r_B`. -/
theorem reading_thm_epni (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρA ρB ρC : Op n) (hA : IsState ρA) (hB : IsState ρB)
    (hEA : energy ρA < ∞) (hEB : energy ρB < ∞) (hC : IsBSOutput η ρA ρB ρC) :
    entropy ρA < ∞ ∧ entropy ρB < ∞ ∧ entropy ρC < ∞ ∧
      ∀ rA rB rC : ℝ,
        0 ≤ rA → g rA = (entropy ρA).toReal / n →
        0 ≤ rB → g rB = (entropy ρB).toReal / n →
        0 ≤ rC → g rC = (entropy ρC).toReal / n →
        η * rA + (1 - η) * rB ≤ rC := sorry

/-- Sentence after Theorem thm:epni: thermal inputs with a common mean photon number within each
port give equality (also when `r_A ≠ r_B`): `S(ρ_C) = n g(η r_A + (1-η) r_B)`, while
`S(τ_{r_A}) = n g(r_A)`, `S(τ_{r_B}) = n g(r_B)`. -/
theorem reading_epni_thermal_equality (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (rA rB : ℝ) (hrA : 0 ≤ rA) (hrB : 0 ≤ rB) (τA τB ρC : Op n)
    (hτA : IsThermal rA τA) (hτB : IsThermal rB τB) (hC : IsBSOutput η τA τB ρC) :
    entropy ρC = ENNReal.ofReal (n * g (η * rA + (1 - η) * rB)) ∧
      entropy τA = ENNReal.ofReal (n * g rA) ∧ entropy τB = ENNReal.ofReal (n * g rB) := sorry

/-- Corollary cor:thermal-attenuator, bound eq. thermal-attenuator-bound. The attenuator output
`E_{η,N_B}^{⊗n}(ρ)` is the reduced state `ρC` of the `c` modes for the input `ρ ⊗ τ_{N_B}`. -/
theorem reading_cor_thermal_attenuator_bound (n : ℕ) (hn : 1 ≤ n) (NB : ℝ) (hNB : 0 ≤ NB)
    (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ρ τ ρC : Op n) (hρ : IsState ρ) (hE : energy ρ < ∞)
    (hτ : IsThermal NB τ) (hC : IsBSOutput η ρ τ ρC) :
    entropy ρ < ∞ ∧ entropy ρC < ∞ ∧
      ∀ r : ℝ, 0 ≤ r → g r = (entropy ρ).toReal / n →
        g (η * r + (1 - η) * NB) ≤ (entropy ρC).toReal / n := sorry

/-- Corollary cor:thermal-attenuator, exact constrained minimum eq. thermal-attenuator-minimum:
the least value of `S(E^{⊗n}(ρ))/n` over finite-energy states with `S(ρ) = n s` is
`g(η g⁻¹(s) + (1-η) N_B)`; here `r = g⁻¹(s)`. -/
theorem reading_cor_thermal_attenuator_minimum (n : ℕ) (hn : 1 ≤ n) (s NB : ℝ) (hs : 0 ≤ s)
    (hNB : 0 ≤ NB) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (r : ℝ) (hr : 0 ≤ r) (hgr : g r = s) :
    IsLeast
      {x : ℝ≥0∞ | ∃ ρ τ ρC : Op n, IsState ρ ∧ energy ρ < ∞ ∧
          entropy ρ = ENNReal.ofReal (n * s) ∧ IsThermal NB τ ∧ IsBSOutput η ρ τ ρC ∧
          x = entropy ρC / (n : ℝ≥0∞)}
      (ENNReal.ofReal (g (η * r + (1 - η) * NB))) := sorry

/-- Corollary cor:thermal-attenuator, attainment: the product thermal input `τ_{g⁻¹(s)}` is
admissible (finite energy, entropy `n s`) and attains the minimum. -/
theorem reading_cor_thermal_attenuator_attained (n : ℕ) (hn : 1 ≤ n) (s NB : ℝ) (hs : 0 ≤ s)
    (hNB : 0 ≤ NB) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (r : ℝ) (hr : 0 ≤ r) (hgr : g r = s)
    (τr τ ρC : Op n) (hτr : IsThermal r τr) (hτ : IsThermal NB τ) (hC : IsBSOutput η τr τ ρC) :
    IsState τr ∧ energy τr < ∞ ∧ entropy τr = ENNReal.ofReal (n * s) ∧
      entropy ρC / (n : ℝ≥0∞) = ENNReal.ofReal (g (η * r + (1 - η) * NB)) := sorry

/-- Abstract, first sentence: the EPnI for two independent finite-energy bosonic inputs, for every
finite number of modes (same content as `reading_thm_epni`, quantified over `n`). -/
theorem reading_abstract_epni :
    ∀ n : ℕ, 1 ≤ n → ∀ η : ℝ, 0 ≤ η → η ≤ 1 → ∀ ρA ρB ρC : Op n,
      IsState ρA → IsState ρB → energy ρA < ∞ → energy ρB < ∞ → IsBSOutput η ρA ρB ρC →
      entropy ρA < ∞ ∧ entropy ρB < ∞ ∧ entropy ρC < ∞ ∧
        ∀ rA rB rC : ℝ,
          0 ≤ rA → g rA = (entropy ρA).toReal / n →
          0 ≤ rB → g rB = (entropy ρB).toReal / n →
          0 ≤ rC → g rC = (entropy ρC).toReal / n →
          η * rA + (1 - η) * rB ≤ rC := sorry

/-- Abstract, third sentence: exact minimum output entropy at fixed input entropy for every finite
tensor power of an identical thermal attenuator, over finite-energy (possibly entangled) inputs;
the minimum value is attained (by the thermal input). -/
theorem reading_abstract_attenuator :
    ∀ n : ℕ, 1 ≤ n → ∀ s NB η : ℝ, 0 ≤ s → 0 ≤ NB → 0 ≤ η → η ≤ 1 →
      ∀ r : ℝ, 0 ≤ r → g r = s →
        IsLeast
          {x : ℝ≥0∞ | ∃ ρ τ ρC : Op n, IsState ρ ∧ energy ρ < ∞ ∧
              entropy ρ = ENNReal.ofReal (n * s) ∧ IsThermal NB τ ∧ IsBSOutput η ρ τ ρC ∧
              x = entropy ρC / (n : ℝ≥0∞)}
          (ENNReal.ofReal (g (η * r + (1 - η) * NB))) := sorry

end EPNI
end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A).

Hilbert space. `ℓ²(ℕⁿ)` (`lp` over `Fin n → ℕ`, exponent two) with number basis `lp.single`,
as in the excerpt's preliminaries (`H_n = ℓ²(N_0^n)`). The joint space of the two ports is never
built as an operator space; only its number basis `|m, m'⟩` (pairs of multi-indices) is used.

Annihilation operators. `annihilate j` acts on all coefficient sequences by
`(a_j ψ)(m) = √(m_j+1) ψ(m + e_j)`; this avoids natural-number subtraction (`k - e_j`) and gives
no junk value: the operator domain is `annihilationDomain j` (result square-summable). The
statements use the annihilation operators only through (i) the number operator, whose eigenvalue
on `|k⟩` is `∑ k_j`, and (ii) the creation-operator expansion of the rotated modes in `bsAmp`.

States / trace class. A state is a bounded operator admitting a decomposition
`ρ = ∑ pᵢ |ψᵢ⟩⟨ψᵢ|` (strong convergence) with `pᵢ ≥ 0`, `∑ pᵢ = 1`, `ψᵢ` orthonormal on the
support of `p`. By the spectral theorem for compact self-adjoint operators this is exactly
"positive trace-class operator of trace one"; trace class is thus encoded by summability of the
eigenvalues, not by a general trace-norm definition. Indexing by `ℕ` with zero padding covers
finite rank.

Energy. `Tr ρ ∑ a_j† a_j` is read as `∑_k (∑_j k_j) ⟨k|ρ|k⟩` in `[0, ∞]`; for a positive operator
this equals the excerpt's "increasing limit of bounded spectral truncations" (monotone
convergence over `1_{N ≤ K}`), and also `∑ᵢ pᵢ ∑ⱼ ‖a_j ψᵢ‖²` (form sense). `ENNReal.ofReal`
only clamps when `⟨k|ρ|k⟩` has negative real part, impossible for a state. Finite energy is
`energy ρ < ∞`.

Entropy. `S(ρ) = ∑ᵢ -pᵢ log pᵢ` in `[0, ∞]` using `Real.negMulLog` (so `0 log 0 = 0` is the
printed convention, not a junk value, and `negMulLog p ≥ 0` for `p ∈ [0,1]`, so `ofReal` does
not clamp). It is defined as the infimum over all eigen-decompositions; all decompositions of a
state share the nonzero eigenvalues with multiplicity, so this is the common value. For a
non-state the infimum is over the empty type (= ∞), never used. Infinite entropy is ∞. The
theorem statements assert finiteness of every entropy first and only then use `toReal`, so
`ENNReal.toReal ∞ = 0` is never relied upon.

g and g⁻¹. `g(t) = negMulLog t - negMulLog (t+1)`, i.e. `(t+1)log(t+1) - t log t`, used only at
`t ≥ 0`. `g⁻¹` is not defined as a function (that would need `Classical.choose` of an unproved
existence or an `sInf` over a set whose boundedness is unproved). Instead each `g⁻¹(x)` is
replaced by a universally quantified `r ≥ 0` with `g r = x`; `reading_g_inverse` states the
existence and uniqueness asserted in the text ("increases from zero to infinity"), so the
universal form is not vacuous and equals the printed one. Division by `n` is by a nonzero
natural (`1 ≤ n`).

Beam splitter. "Passive beam-splitter mixing" with `c_j = √η a_j + √(1-η) b_j`: completed to the
real rotation with `d_j = -√(1-η) a_j + √η b_j` (the excerpt: a real orthogonal rotation,
performed identically for each mode, implemented by rotating creation operators on the joint
vacuum). The `cd` number vectors are written in the `ab` number basis by `bsAmp` (binomial
expansion over `Finset.HasAntidiagonal.antidiagonal`, no subtraction), and `ρ_C` is the partial trace over the
`d` modes. The choice of the complementary mode `d` (sign/phase) does not affect the partial
trace. Here `√(1-η)` is the real square root of a nonnegative number because `η ≤ 1` is assumed
everywhere it is used; `√(k! l!) > 0`, so the division is genuine.

Product state. `ρ_A ⊗ ρ_B` enters only through its matrix elements
`⟨m|ρ_A|μ⟩⟨m'|ρ_B|μ'⟩`; the inner sums are finite (number conservation), the outer sum over
`l` is a `HasSum` requirement (no `tsum` of a possibly non-summable family).

ρ_C as a hypothesis. The output `ρC` is a bounded operator characterized by its matrix elements
(`IsBSOutput`); the theorems take it as a hypothesis ("let ρ_C be ..."), and
`reading_output_wellDefined` asserts its existence, uniqueness and state property so the
hypothesis is never vacuous. Same for thermal states (`reading_thermal_wellDefined`).

Thermal state. `τ_r = (r+1)^{-n} e^{-h(r) N}` is written by its diagonal matrix elements
`∏ r^{k_j}/(r+1)^{k_j+1}`; at `r = 0` this is the vacuum via `0 ^ 0 = 1` (the paper's limiting
state), matching "including the vacuum at r = 0".

Corollary. "Exact constrained minimum" is read as `IsLeast` of the set of values
`S(output)/n` (in `[0, ∞]`, division by the nonzero `n`) over finite-energy states with
`S(ρ) = n s`; the value `g(η r + (1-η) N_B)` is nonnegative so `ENNReal.ofReal` does not clamp.
The environment is the thermal state `τ_{N_B}` and the joint input is `ρ ⊗ τ_{N_B}` (independence
of the environment). Attainment by `τ_{g⁻¹(s)}` is a separate theorem.

Abstract. Sentence one is `reading_abstract_epni`. Sentence two ("resolves the conjecture ...
allowing arbitrary entanglement") adds no mathematical content beyond the theorem: no product
structure is imposed within either input. Sentence three is `reading_abstract_attenuator`.
Sentence four (exact classical capacity region of the degraded two-receiver pure-loss bosonic
broadcast channel under a mean photon constraint) is NOT stated: the excerpt does not print the
region (it is in Section sec:broadcast, not excerpted), and it does not define the operational
notions needed (codes over many uses, quantum decoding measurements, error probabilities,
achievable rate pairs, the codebook-averaged photon constraint, closure of the region). Writing
a formula for the region from outside knowledge would not be a reading of this excerpt.
-/
