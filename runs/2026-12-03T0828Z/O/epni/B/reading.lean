import Mathlib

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
