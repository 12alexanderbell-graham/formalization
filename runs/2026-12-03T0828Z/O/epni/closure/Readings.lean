import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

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

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

/-!
Blind reading B of O141, the entropy photon-number inequality.
Fock space, states, entropy, beam splitter and the claims are written from the source text only.
-/

open scoped ENNReal

namespace ReaderB
namespace Epni

/-- Number-basis labels of `n` bosonic modes: occupation numbers `k : Fin n → ℕ`. -/
abbrev Idx (n : ℕ) := Fin n → ℕ

/-- The `n`-mode Fock space `ℓ²(ℕ₀ⁿ)`. -/
noncomputable abbrev Fock (n : ℕ) := lp (fun _ : Idx n => ℂ) 2

/-- The number basis vector `|k⟩`. -/
noncomputable def e {n : ℕ} (k : Idx n) : Fock n := lp.single 2 k (1 : ℂ)

/-- Matrix entry `⟨k|ρ|k'⟩` of a bounded operator in the number basis. -/
noncomputable def ent {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) (k k' : Idx n) : ℂ :=
  inner ℂ (e k) (ρ (e k'))

/-- A state: a bounded positive operator whose number-basis diagonal sums to one.
For a positive operator the sum of the diagonal in any orthonormal basis is its trace
(in `[0,∞]`), so this is "positive, trace class, trace one". -/
def IsState {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) : Prop :=
  ρ.IsPositive ∧ HasSum (fun k : Idx n => (ent ρ k k).re) 1

/-- Total number of quanta `∑ⱼ kⱼ`, as a real number. -/
def tot {n : ℕ} (k : Idx n) : ℝ := ∑ j, (k j : ℝ)

/-- Finite mean energy `Tr ρ ∑ a_j† a_j < ∞`: since `N` is diagonal in the number basis,
`Tr ρ N = ∑_k (∑ⱼ kⱼ) ⟨k|ρ|k⟩`, a sum of nonnegative terms; finiteness is `Summable`. -/
def FiniteEnergy {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) : Prop :=
  Summable (fun k : Idx n => tot k * (ent ρ k k).re)

/-- `s` is the von Neumann entropy of `ρ`, as an extended nonnegative number: there is a
countable orthonormal family of eigenvectors of `ρ` with eigenvalues `p i ≥ 0` summing to one
(so it exhausts the support), and `s = ∑ᵢ -pᵢ log pᵢ`, summed in `[0,∞]`
(`Real.negMulLog 0 = 0` is the convention `0 log 0 = 0`; every `pᵢ ≤ 1` so terms are `≥ 0`;
the value `⊤` records infinite entropy). -/
def IsEntropy {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) (s : ℝ≥0∞) : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (ψ : ι → Fock n) (p : ι → ℝ),
    Orthonormal ℂ ψ ∧ (∀ i, ρ (ψ i) = (p i : ℂ) • ψ i) ∧ (∀ i, 0 ≤ p i) ∧ HasSum p 1 ∧
    ∑' i, ENNReal.ofReal (Real.negMulLog (p i)) = s

/-- The entropy of `ρ` is the finite real number `s` (`0 ≤ s` guards `ENNReal.ofReal`). -/
def Ent {n : ℕ} (ρ : Fock n →L[ℂ] Fock n) (s : ℝ) : Prop :=
  0 ≤ s ∧ IsEntropy ρ (ENNReal.ofReal s)

/-- `g t = (t+1) log (t+1) - t log t`; `Real.log 0 = 0` makes `0 log 0 = 0` and `t ≥ 0` is
the only domain used (never evaluated at negative arguments). -/
noncomputable def g (t : ℝ) : ℝ := (t + 1) * Real.log (t + 1) - t * Real.log t

/-- `t = g⁻¹(s)`: `g` is a continuous increasing bijection `[0,∞) → [0,∞)`, so this relation
on `0 ≤ t` is the graph of `g⁻¹` without choosing a junk value outside the range. -/
def IsGinv (s t : ℝ) : Prop := 0 ≤ t ∧ g t = s

/-- The polynomial `(√η X + √(1-η))^k (-√(1-η) X + √η)^l`; its `X^p` coefficient is the
coefficient of `a†^p b†^(k+l-p)` in `(√η a† + √(1-η) b†)^k (-√(1-η) a† + √η b†)^l`. -/
noncomputable def mixPoly (η : ℝ) (k l : ℕ) : Polynomial ℝ :=
  (Polynomial.C (Real.sqrt η) * Polynomial.X + Polynomial.C (Real.sqrt (1 - η))) ^ k *
  (Polynomial.C (-Real.sqrt (1 - η)) * Polynomial.X + Polynomial.C (Real.sqrt η)) ^ l

/-- One-mode, two-port passive unitary `V` (real orthogonal matrix, defined by the rotation
`V a† V⁻¹ = √η a† + √(1-η) b†`, `V b† V⁻¹ = -√(1-η) a† + √η b†`, `V|0,0⟩=|0,0⟩`):
the matrix element `⟨p,q|V|k,l⟩`, using `a†^p b†^q |0,0⟩ = √(p! q!) |p,q⟩`.
Total number is conserved: zero unless `p+q = k+l`. -/
noncomputable def v1 (η : ℝ) (p q k l : ℕ) : ℝ :=
  if p + q = k + l then
    (mixPoly η k l).coeff p * Real.sqrt ((p.factorial : ℝ) * q.factorial) /
      Real.sqrt ((k.factorial : ℝ) * l.factorial)
  else 0

/-- Multimode `V` (the same rotation for every mode index): `⟨k,l|V|m,r⟩`. -/
noncomputable def vm {n : ℕ} (η : ℝ) (k l m r : Idx n) : ℝ :=
  ∏ j, v1 η (k j) (l j) (m j) (r j)

/-- `ρC` is the reduced state on port C of the beam-splitter output of `ρA ⊗ ρB`:
output `U (ρA⊗ρB) U†` with `U = V†`, partial trace over the other output port `r`:
`⟨m|ρC|m'⟩ = ∑_r ⟨m,r| V† (ρA⊗ρB) V |m',r⟩`, with
`⟨k,l|ρA⊗ρB|k',l'⟩ = ⟨k|ρA|k'⟩⟨l|ρB|l'⟩`. The inner sum over `(k,l,k',l')` has finite support
(total number conservation), so its `tsum` has no junk; the sum over `r` is a `HasSum`
assertion, so nothing is asserted unless it converges to the entry. -/
def IsBSOutput {n : ℕ} (η : ℝ) (ρA ρB ρC : Fock n →L[ℂ] Fock n) : Prop :=
  ∀ m m' : Idx n,
    HasSum (fun r : Idx n =>
      ∑' x : Idx n × Idx n × Idx n × Idx n,
        (vm η x.1 x.2.1 m r : ℂ) * (ent ρA x.1 x.2.2.1 * ent ρB x.2.1 x.2.2.2) *
          (vm η x.2.2.1 x.2.2.2 m' r : ℂ))
      (ent ρC m m')

/-- `τ` is the `n`-mode thermal state with mean photon number `r ≥ 0` per mode:
`⟨k|τ|k'⟩ = δ_{kk'} ∏ⱼ (r+1)⁻¹ (r/(r+1))^{kⱼ}` (for `r=0` this is the vacuum, `0^0 = 1`). -/
def IsThermal {n : ℕ} (r : ℝ) (τ : Fock n →L[ℂ] Fock n) : Prop :=
  ∀ k k' : Idx n, ent τ k k' =
    if k = k' then (((∏ j, (1 / (r + 1)) * (r / (r + 1)) ^ (k j) : ℝ)) : ℂ) else 0

/-- Theorem `thm:epni`. -/
theorem reading_thm_epni (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (ρA ρB ρC : Fock n →L[ℂ] Fock n)
    (hA : IsState ρA) (hB : IsState ρB) (eA : FiniteEnergy ρA) (eB : FiniteEnergy ρB)
    (hC : IsBSOutput η ρA ρB ρC)
    (sA sB sC : ℝ) (SA : Ent ρA sA) (SB : Ent ρB sB) (SC : Ent ρC sC)
    (tA tB tC : ℝ) (gA : IsGinv (sA / n) tA) (gB : IsGinv (sB / n) tB)
    (gC : IsGinv (sC / n) tC) :
    η * tA + (1 - η) * tB ≤ tC := sorry

/-- Corollary `cor:thermal-attenuator`, the bound (eq:thermal-attenuator-bound). Here
`E^{⊗n}(ρ) = ρC` for input `ρ` on port A and thermal environment `τ_{N_B}` on port B. -/
theorem reading_cor_bound (n : ℕ) (hn : 1 ≤ n) (η N_B : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hN : 0 ≤ N_B) (ρ τ ρC : Fock n →L[ℂ] Fock n)
    (hρ : IsState ρ) (eρ : FiniteEnergy ρ) (hτ : IsThermal N_B τ)
    (hC : IsBSOutput η ρ τ ρC) (s sC : ℝ) (S : Ent ρ s) (SC : Ent ρC sC)
    (t : ℝ) (gt : IsGinv (s / n) t) :
    g (η * t + (1 - η) * N_B) ≤ sC / n := sorry

/-- The set of attainable normalized output entropies in (eq:thermal-attenuator-minimum):
`x = S(E^{⊗n}(ρ))/n` over states `ρ` with finite energy and `S(ρ) = n s`. -/
def feasible (n : ℕ) (η N_B s : ℝ) : Set ℝ :=
  {x | ∃ ρ τ ρC : Fock n →L[ℂ] Fock n, IsState ρ ∧ FiniteEnergy ρ ∧ IsThermal N_B τ ∧
      IsBSOutput η ρ τ ρC ∧ Ent ρ (n * s) ∧ Ent ρC (n * x)}

/-- Corollary `cor:thermal-attenuator`, the exact minimum (eq:thermal-attenuator-minimum). -/
theorem reading_cor_minimum (n : ℕ) (hn : 1 ≤ n) (η N_B s : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hN : 0 ≤ N_B) (hs : 0 ≤ s) (t : ℝ) (gt : IsGinv s t) :
    IsLeast (feasible n η N_B s) (g (η * t + (1 - η) * N_B)) := sorry

/-- Corollary `cor:thermal-attenuator`: the minimum is attained by the product thermal input
`τ_{g⁻¹(s)}`. -/
theorem reading_cor_attained (n : ℕ) (hn : 1 ≤ n) (η N_B s : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hN : 0 ≤ N_B) (hs : 0 ≤ s) (t : ℝ) (gt : IsGinv s t)
    (ρ τ ρC : Fock n →L[ℂ] Fock n) (hρ : IsThermal t ρ) (hτ : IsThermal N_B τ)
    (hC : IsBSOutput η ρ τ ρC) :
    IsState ρ ∧ FiniteEnergy ρ ∧ Ent ρ (n * s) ∧ Ent ρC (n * g (η * t + (1 - η) * N_B)) := sorry

/-- The sentence after the theorem: thermal inputs give equality, even with different means. -/
theorem reading_thermal_equality (n : ℕ) (hn : 1 ≤ n) (η rA rB : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1)
    (hrA : 0 ≤ rA) (hrB : 0 ≤ rB) (ρA ρB ρC : Fock n →L[ℂ] Fock n)
    (hA : IsThermal rA ρA) (hB : IsThermal rB ρB) (hC : IsBSOutput η ρA ρB ρC)
    (sC tC : ℝ) (SC : Ent ρC sC) (gC : IsGinv (sC / n) tC) :
    tC = η * rA + (1 - η) * rB := sorry

/-- Abstract, first sentence (EPnI for two independent finite-energy bosonic inputs, finite
number of modes, arbitrary entanglement within either input): this is Theorem `thm:epni`;
no product structure is assumed on `ρA`, `ρB` (arbitrary operators `ρA`, `ρB`). -/
theorem reading_abstract_epni : ∀ (n : ℕ), 1 ≤ n → ∀ (η : ℝ), 0 ≤ η → η ≤ 1 →
    ∀ (ρA ρB ρC : Fock n →L[ℂ] Fock n), IsState ρA → IsState ρB → FiniteEnergy ρA →
    FiniteEnergy ρB → IsBSOutput η ρA ρB ρC →
    ∀ (sA sB sC : ℝ), Ent ρA sA → Ent ρB sB → Ent ρC sC →
    ∀ (tA tB tC : ℝ), IsGinv (sA / n) tA → IsGinv (sB / n) tB → IsGinv (sC / n) tC →
    η * tA + (1 - η) * tB ≤ tC := sorry

/-- Abstract, second sentence: exact minimum output entropy at fixed input entropy for every
finite tensor power of an identical thermal attenuator, over finite-energy, possibly entangled
inputs. Same content as `reading_cor_minimum`, quantified over all parameters. -/
theorem reading_abstract_minimum : ∀ (n : ℕ), 1 ≤ n → ∀ (η N_B s : ℝ), 0 ≤ η → η ≤ 1 →
    0 ≤ N_B → 0 ≤ s → ∀ t : ℝ, IsGinv s t →
    IsLeast (feasible n η N_B s) (g (η * t + (1 - η) * N_B)) := sorry

end Epni
end ReaderB

/-
AMBIGUITIES AND CHOICES

1. Hilbert space: `lp (fun _ : Fin n → ℕ => ℂ) 2`, with the number basis `lp.single 2 k 1`.
   Operators are bounded (`→L`). The unbounded annihilation operators are never constructed:
   (a) energy is expressed through the number-basis diagonal, `Tr ρ N = ∑_k (∑ k_j) ρ_kk`, valid
   since `N` is diagonal there (mean energy `< ∞` is `Summable` of nonnegative reals, no tsum);
   (b) the output modes `c_j` enter through the explicit number-basis matrix elements of the
   passive unitary (`v1`, `vm`), defined from `a_j† -> √η a_j† + √(1-η) b_j†` on the vacuum.
   This is the construction the source describes ("rotate the creation operators acting on the
   joint vacuum"). That `V` is unitary is NOT asserted in the code; it is used only as the
   definition of the matrix elements. Convention: Heisenberg picture `c_j = U† a_j U`, output
   state `U ρ U†`, `U = V†`; checked on one photon (port A photon reaches C with prob η).
2. State: bounded positive operator (`ContinuousLinearMap.IsPositive`) with number-basis
   diagonal summing to 1. For positive operators the diagonal sum is the trace in any basis, so
   this is "positive trace-class of trace one".
3. Entropy: relation `IsEntropy ρ s` through an orthonormal eigenfamily with eigenvalues summing
   to 1 (spectral theorem for positive trace-class operators gives existence); `s : ℝ≥0∞`
   so infinite entropy is `⊤` and `0 log 0 = 0` is `negMulLog 0 = 0`. The value is independent of
   the eigenfamily (zero eigenvalues contribute 0). Theorems quantify over real `s` with
   `Ent ρ s` (so `0 ≤ s`): this silently assumes the entropies of ρA, ρB, ρC are finite; for ρA,
   ρB this follows from finite energy (Lemma energy-compactness), and for ρC the source proves
   finite energy, hence finite entropy, but I do not assert that finiteness as part of the claim.
   If some entropy were infinite the theorem would be vacuous for it; none is.
4. g: written literally, `Real.log 0 = 0` gives `0 log 0 = 0` (here a convention, not junk).
   `g⁻¹` is the relation `IsGinv s t` (`0 ≤ t ∧ g t = s`), since `g` is a bijection `[0,∞)→[0,∞)`
   the statement with `t` universally quantified equals the statement with the inverse function;
   no inverse value is ever taken outside the range (entropies are `≥ 0`).
5. Partial trace and beam splitter output: `IsBSOutput` is a relation, existence of `ρC` is a
   mathematical fact (partial trace of a trace-class operator); `ρC` is assumed to be a bounded
   operator whose entries are these sums. Finite support of the inner tsum is by number
   conservation `|k|+|l| = |m|+|r|`. The `r`-sum is `HasSum`, no junk.
6. Thermal state: given entrywise (geometric law). `r = 0` is the vacuum (`0^0 = 1`), matching the
   limit mentioned in the text. `(r+1)⁻¹` has `r + 1 ≥ 1`, no division by zero.
7. Corollary: `E^{⊗n}(ρ)` is `ρC` with port B in `τ_{N_B}` (as in the text, joint input `ρ ⊗ τ_{N_B}`).
   `min` is `IsLeast` of the set of attained values. The fixed entropy `S(ρ) = n s` is `Ent ρ (n*s)`.
   Since the set quantifies over ρC with `IsBSOutput`, a ρC not equal to the true partial trace
   cannot satisfy the matrix relation (entries determine a bounded operator).
8. Abstract's third sentence (exact classical capacity region of the degraded two-receiver
   pure-loss bosonic broadcast channel under a mean photon constraint) is NOT stated: the
   excerpt gives neither the region's formula, nor the formal definition of codes, rates, the
   mean-photon constraint averaged over codebook and uses, separate collective decoding, nor
   the achievability/converse. Stating it would require inventing these definitions (and
   formalizing coding theory over infinite-dimensional channels); the formula of the region is
   in section `sec:broadcast`, which was not provided.
9. `reading_abstract_epni`, `reading_abstract_minimum` repeat the theorem and the corollary
   (the abstract's first two sentences have the same content as them); the abstract's phrase
   "finite number of modes" is `n : ℕ`, `1 ≤ n`.
10. `n ≥ 1`, `0 ≤ η ≤ 1` are hypotheses, so `√η`, `√(1-η)` are never taken of negatives.
    `sA / n` is a real division by `n ≥ 1`, never by zero.
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
# Reader C, O141: the entropy photon-number inequality

Modelling: n bosonic modes are modelled on the number basis labelled by
`Idx n = Fin n → ℕ`. A state is a Hermitian matrix in that basis, positive on
finitely supported vectors, with real diagonal summing to one. Entropy is
defined through spectral decompositions, mean energy through the number
diagonal. The passive beam-splitter output is left as the predicate `BSOut`
(see the comment block below for what it must satisfy and why it is not built).
-/

open scoped NNReal ENNReal

namespace ReaderC

/-- Number-basis labels of `n` modes. -/
abbrev Idx (n : ℕ) := Fin n → ℕ

/-- Matrix entry `⟨k'| a_j |k⟩` of the annihilation operator in the number basis:
`a_j |k⟩ = √(k_j) |k - e_j⟩` if `k_j ≥ 1`, and `a_j |k⟩ = 0` if `k_j = 0`.
The subtraction `k j - 1` only occurs under the guard `0 < k j`. -/
noncomputable def annMat {n : ℕ} (j : Fin n) (k' k : Idx n) : ℂ :=
  if 0 < k j ∧ k' = Function.update k j (k j - 1) then
    ((Real.sqrt (k j : ℝ) : ℝ) : ℂ)
  else 0

/-- A state: a density operator on the `n`-mode Fock space, written as a matrix in
the number basis. `psd` asserts positivity on finitely supported vectors (finite
sums only); `trace_one` asserts that the diagonal is summable with sum one. For a
positive operator, summability of the diagonal is exactly trace class. -/
structure State (n : ℕ) where
  mat : Idx n → Idx n → ℂ
  herm : ∀ k k', mat k' k = starRingEnd ℂ (mat k k')
  psd : ∀ (s : Finset (Idx n)) (c : Idx n → ℂ),
    0 ≤ (∑ k ∈ s, ∑ k' ∈ s, starRingEnd ℂ (c k) * mat k k' * c k').re
  trace_one : HasSum (fun k => (mat k k).re) 1

/-- The number `Σ_j k_j`, the diagonal of `N = Σ_j a_j† a_j` in the number basis. -/
noncomputable def numberOf {n : ℕ} (k : Idx n) : ℝ := ∑ j, (k j : ℝ)

/-- Mean energy `Tr ρ N`, written as `Σ_k ⟨k| ρ N |k⟩ = Σ_k ρ_kk N_kk` (valid because
`N` is diagonal in the number basis). Values lie in `[0, ∞]`; finite energy means
`energy ρ < ⊤`. -/
noncomputable def energy {n : ℕ} (ρ : State n) : ℝ≥0∞ :=
  ∑' k, ENNReal.ofReal (ρ.mat k k).re * ENNReal.ofReal (numberOf k)

/-- `x log x` with the convention `0 log 0 = 0`. -/
noncomputable def xlogx (x : ℝ) : ℝ := if x = 0 then 0 else x * Real.log x

/-- `g(t) = (t+1) log(t+1) - t log t` for `t ≥ 0`. -/
noncomputable def gfun (t : ℝ) : ℝ := xlogx (t + 1) - xlogx t

/-- `x = g⁻¹(y)` as a relation: `x ≥ 0`, `y ≥ 0`, `g x = y`. Since `g` is a
continuous increasing bijection of `[0, ∞)` onto itself, this determines `x`
uniquely, and it avoids choosing an inverse function. -/
def IsGinv (y x : ℝ) : Prop := 0 ≤ x ∧ 0 ≤ y ∧ gfun x = y

/-- `(e, v)` is a spectral decomposition of `ρ`: eigenvalues `e i ≥ 0`, orthonormal
vectors `v i` in `ℓ²(ℕⁿ)`, each an eigenvector `ρ v_i = e_i v_i` (with convergent
sums), and `ρ = Σ_i e_i |v_i⟩⟨v_i|` entrywise. -/
def IsSpectralDecomp {n : ℕ} (ρ : State n) (e : ℕ → ℝ) (v : ℕ → Idx n → ℂ) : Prop :=
  (∀ i, 0 ≤ e i) ∧
  (∀ i, Summable (fun k => ‖v i k‖ ^ 2)) ∧
  (∀ i j, HasSum (fun k => starRingEnd ℂ (v i k) * v j k) (if i = j then 1 else 0)) ∧
  (∀ i k, HasSum (fun k' => ρ.mat k k' * v i k') (e i * v i k)) ∧
  (∀ k k', HasSum (fun i => e i * (v i k * starRingEnd ℂ (v i k'))) (ρ.mat k k'))

/-- `HasEntropy ρ s`: `s = -Σ_i e_i log e_i` (with `0 log 0 = 0`, and the sum taken
in `ℝ≥0∞`, so divergence gives `⊤`) for some spectral decomposition of `ρ`. -/
def HasEntropy {n : ℕ} (ρ : State n) (s : ℝ≥0∞) : Prop :=
  ∃ (e : ℕ → ℝ) (v : ℕ → Idx n → ℂ), IsSpectralDecomp ρ e v ∧
    s = ∑' i, ENNReal.ofReal (-(xlogx (e i)))

/-- The one-mode-per-factor thermal state of mean photon number `r` in each of the
`n` modes, `τ_r = (r+1)^{-n} (r/(r+1))^N` in the number basis, as a diagonal
predicate. At `r = 0` it is the vacuum, since `0^0 = 1` in Lean. -/
def IsThermal {n : ℕ} (r : ℝ) (ρ : State n) : Prop :=
  ∀ k k', ρ.mat k k' =
    if k = k' then
      (((∏ j, ((r / (r + 1)) ^ (k j) * (1 / (r + 1)))) : ℝ) : ℂ)
    else 0

/-! ### Reading theorems

`BSOut η n ρA ρB ρC` is read as: `ρC` is the reduced state on the `n` retained modes
`c_j = √η a_j + √(1-η) b_j` after the passive beam-splitter unitary acts on
`ρA ⊗ ρB`. It is left as a parameter (see comments). -/

/-- Theorem thm:epni (entropy photon-number inequality), finite-energy form. -/
theorem reading_thm_epni
    (BSOut : ℝ → (n : ℕ) → State n → State n → State n → Prop)
    (n : ℕ) (hn : 1 ≤ n) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (ρA ρB ρC : State n)
    (hA : energy ρA < ⊤) (hB : energy ρB < ⊤)
    (hC : BSOut η n ρA ρB ρC)
    (sA sB sC : ℝ)
    (hSA : HasEntropy ρA (ENNReal.ofReal sA))
    (hSB : HasEntropy ρB (ENNReal.ofReal sB))
    (hSC : HasEntropy ρC (ENNReal.ofReal sC))
    (xA xB xC : ℝ)
    (hxA : IsGinv (sA / (n : ℝ)) xA)
    (hxB : IsGinv (sB / (n : ℝ)) xB)
    (hxC : IsGinv (sC / (n : ℝ)) xC) :
    η * xA + (1 - η) * xB ≤ xC := by
  sorry

/-- Corollary cor:thermal-attenuator, bound part: for every finite-energy input
`ρ` on `n` modes, `(1/n) S(E(ρ)) ≥ g(η g⁻¹(S(ρ)/n) + (1-η) N_B)`, where the
environment is the thermal state `τ` of mean photon number `N_B` and `out` is the
retained output. -/
theorem reading_cor_thermal_attenuator_bound
    (BSOut : ℝ → (n : ℕ) → State n → State n → State n → Prop)
    (n : ℕ) (hn : 1 ≤ n) (η NB : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hNB : 0 ≤ NB)
    (τ : State n) (hτ : IsThermal NB τ)
    (ρ out : State n) (hρ : energy ρ < ⊤) (hout : BSOut η n ρ τ out)
    (S_ρ S_out : ℝ)
    (hSρ : HasEntropy ρ (ENNReal.ofReal S_ρ))
    (hSout : HasEntropy out (ENNReal.ofReal S_out))
    (x : ℝ) (hx : IsGinv (S_ρ / (n : ℝ)) x) :
    gfun (η * x + (1 - η) * NB) ≤ S_out / (n : ℝ) := by
  sorry

/-- Corollary cor:thermal-attenuator, exact-minimum part: for `s ≥ 0` and
`x = g⁻¹(s)`, the thermal input `τ_x` (on `n` modes) has entropy `n s`, finite
energy, and its output through the attenuator has `(1/n) S = g(η x + (1-η) N_B)`.
The lower bound over all inputs with `S(ρ) = n s` is the bound theorem above. -/
theorem reading_cor_thermal_attenuator_min
    (BSOut : ℝ → (n : ℕ) → State n → State n → State n → Prop)
    (n : ℕ) (hn : 1 ≤ n) (s η NB : ℝ) (hs : 0 ≤ s) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hNB : 0 ≤ NB) (τ : State n) (hτ : IsThermal NB τ)
    (x : ℝ) (hx : IsGinv s x) :
    ∃ (ρ out : State n) (S_out : ℝ),
      IsThermal x ρ ∧ energy ρ < ⊤ ∧
      HasEntropy ρ (ENNReal.ofReal ((n : ℝ) * s)) ∧
      BSOut η n ρ τ out ∧
      HasEntropy out (ENNReal.ofReal S_out) ∧
      S_out / (n : ℝ) = gfun (η * x + (1 - η) * NB) := by
  sorry

/-! ### Not read as theorems

* The abstract sentence on the exact classical capacity region of the degraded
  two-receiver pure-loss broadcast channel is not stated. Capacity requires
  codes, error criteria, a mean photon constraint on codebooks and uses, and
  an achievability and converse theory; none of that is built here. -/

end ReaderC

/-
Ambiguities and choices (Reader C, O141)

1. Hilbert space: `ℓ²(ℕⁿ)` is modelled only through the number basis `Idx n`, not
   as an `lp` space. Vectors in `ℓ²` appear only as functions `Idx n → ℂ` with
   the explicit summability conditions in `IsSpectralDecomp`.

2. Annihilation operators: `annMat` gives their matrix entries; they are unbounded,
   with domain the finitely supported vectors (span of the number basis). The
   guard `0 < k j` keeps `k j - 1` from being a junk value. The statements do not
   use `annMat`; they use the number diagonal `numberOf`. Those are equal:
   `a_j† a_j` is diagonal with entries `k_j`, so `Σ_j a_j† a_j` has diagonal
   `Σ_j k_j`.

3. States: positive trace-class operators of trace one. Positivity is imposed on
   finite sums only (`psd`), and Hermiticity is an explicit field. Trace class is
   encoded as summability of the diagonal with sum one (for positive operators,
   diagonal summability is equivalent to trace class). Positivity on all of `ℓ²`
   is the closure of the finite-support condition; that closure is not built here.

4. Mean energy: `Tr ρ Σ a†a` is `Σ_k ρ_kk N_kk` in `ℝ≥0∞`, so it is never a
   junk value. The source writes `Tr ρ Σ a†a < ∞`; this is `energy ρ < ⊤`.
   Both sides of the trace formula are nonnegative, so ENNReal summation is the
   honest reading of the trace.

5. Von Neumann entropy: `S(ρ) = -Tr ρ log ρ` is defined through spectral
   decompositions (`HasEntropy`), with the value in `ℝ≥0∞`. `xlogx` sends `0` to
   `0`, so `0 log 0 = 0`. Divergent sums give `⊤`. `ENNReal.ofReal` is applied only to
   nonnegative terms (eigenvalues lie in `[0, 1]` because they are nonnegative and
   sum to one), so it does not truncate.
   `HasEntropy ρ s` is a relation. Its uniqueness in `s` (entropy does not depend
   on the chosen spectral decomposition) is a standard fact, not proved here.
   The theorems take the entropies as real numbers `sA` etc. with
   `ENNReal.ofReal sA`. Finite entropy is the source's Lemma (finite energy implies
   finite entropy), so the real-valued formulation does not lose any case; but
   this file does not prove that lemma, so it is an assumption of the form.

6. `g` and `g⁻¹`: `gfun t = (t+1) log(t+1) - t log t` for `t ≥ 0`, exactly as
   printed. `g⁻¹` is not defined as a function. `IsGinv y x` says `g x = y` with
   `x, y ≥ 0`. Such `x` exists and is unique for each `y ≥ 0`, by the source's
   statement that `g` increases from zero to infinity; that is not proved here.
   The printed `g⁻¹(S/n)` is therefore universally quantified as `x`
   with `IsGinv (S/n) x`.

7. Beam splitter: NOT BUILT. `BSOut η n ρA ρB ρC` is an abstract parameter. Its
   intended meaning is: `ρC` is the reduced state on the `n` modes
   `c_j = √η a_j + √(1-η) b_j` after the passive unitary `U` acts on `ρA ⊗ ρB`
   and the `b`-modes are traced out. A concrete definition needs the passive
   unitary on the joint `ℓ²(ℕⁿ × ℕⁿ)` (it is infinite-dimensional, so it cannot be
   a finite matrix), the tensor product of states, and a partial trace whose sums
   converge. The usual way to pin down `U` is through its action on Weyl
   operators or coherent states. None of these is written here, so every
   theorem holds for any `BSOut` that the theorem's hypotheses allow, and the
   theorems are only faithful under the intended `BSOut`.

8. Thermal states: `IsThermal r ρ` says `ρ` is diagonal with product geometric
   weights `(r/(r+1))^{k_j} / (r+1)` per mode. This is `τ_r = (r+1)^{-n}
   e^{-h(r) N}` with `e^{-h(r)} = r/(r+1)`, as printed. At `r = 0` the formula gives
   the vacuum (Lean's `0^0 = 1`).

9. Attenuator: the printed `E_{η,N_B}^{⊗n}(ρ)` is `BSOut η n ρ τ out` with
   `τ = τ_{N_B}`, the thermal environment, independent of the input. The corollary
   uses this without naming the channel.

10. Corollary, bound: the printed inequality is
    `(1/n) S(E(ρ)) ≥ g(η g⁻¹(S(ρ)/n) + (1-η) N_B)`. The statement quantifies over the
    finite-energy input `ρ`, the output `out`, and `x` with `IsGinv (S_ρ/n) x`.

11. Corollary, minimum: the printed minimum is over states with `S(ρ) = ns`,
    attained by `τ_{g⁻¹(s)}`. `reading_cor_thermal_attenuator_min` states the
    attainment (the input `ρ` is thermal with parameter `x = g⁻¹(s)`, its entropy
    is `n s`, and its output entropy divided by `n` is the printed value). The
    matching lower bound over all inputs with `S(ρ) = ns` is
    `reading_cor_thermal_attenuator_bound`, which is not repeated as a
    conjunct. The printed minimum is the conjunction of the two.

12. Corollary, attainment: the printed corollary says "it is attained by the
    product thermal input", which is what `reading_cor_thermal_attenuator_min` states.
    It also says "no independence assumption is imposed among the modes of ρ",
    which the general `State n` encodes.

13. Entropy-value conventions: `reading_thm_epni` takes `sC` for the output
    entropy of `ρC`. In the source the finiteness of `S(ρC)` comes from
    the energy lemma. The reading assumes `hSC` as a hypothesis, which is
    weaker than the source's claim about all output states.

14. Abstract sentences of the abstract not read as theorems: the broadcast
    capacity region (see the module comment in the code above). The
    entropy-minimum sentence is covered by the corollary.
-/

end WrapC
