import Mathlib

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
