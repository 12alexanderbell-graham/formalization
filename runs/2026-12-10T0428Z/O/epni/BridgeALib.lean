-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/BridgeA.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniBaseLib
import Closure.EpniOrthoLib
import Closure.EpniOutputEnergyLib
import Closure.EpniSummableLib
import Closure.EpniBridgeBLib
import Closure.EpniEntropyBLib

namespace EpniBridgeA

open OAI.EntropyPhotonNumber Finset Filter Topology
open EpniEntropyB (qq qq_nonneg hasSum_of_ennreal fR_nonneg diag_cfc)
open EpniSummable (fR)

noncomputable section

variable {n : ℕ}

/-! ## 1. `StateBridgeA` -/

lemma norm_of_inner_one (v : Fock n) (h : inner ℂ v v = 1) : ‖v‖ = 1 := by
  have h2 : ‖v‖ ^ 2 = 1 := by
    have := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [h] at this
    simpa using this.symm
  have := norm_nonneg v
  nlinarith

lemma parseval1 (v : Fock n) (hv : ‖v‖ = 1) :
    HasSum (fun k => Complex.normSq (inner ℂ v (numberKet k))) 1 := by
  have := lp.hasSum_norm (p := 2) (by norm_num) v
  rw [hv, Real.one_rpow] at this
  convert this using 1
  funext k
  unfold numberKet
  rw [← inner_conj_symm, lp.inner_single_left, Complex.normSq_conj, Complex.normSq_eq_norm_sq]
  simp

/-- The quadratic form of an `EigenDecomp`. -/
lemma quad_repr (ρ : ReaderA.EPNI.Op n) (D : ReaderA.EPNI.EigenDecomp ρ) (x : Fock n) :
    HasSum (fun i => ((D.p i * Complex.normSq (inner ℂ (D.ψ i) x) : ℝ) : ℂ))
      (inner ℂ x (ρ x)) := by
  have h := (innerSL ℂ x).hasSum (D.repr x)
  simp only [innerSL_apply_apply] at h
  convert h using 1
  funext i
  rw [inner_smul_right, ← inner_conj_symm x (D.ψ i), mul_assoc, Complex.mul_conj]
  push_cast
  ring

theorem stateBridgeA : EpniClosure.StateBridgeA := by
  intro n ρ hρ
  obtain ⟨D⟩ := hρ
  have hnn : ∀ x i, 0 ≤ D.p i * Complex.normSq (inner ℂ (D.ψ i) x) :=
    fun x i => mul_nonneg (D.p_nonneg i) (Complex.normSq_nonneg _)
  have hre : ∀ x, HasSum (fun i => D.p i * Complex.normSq (inner ℂ (D.ψ i) x))
      (inner ℂ x (ρ x)).re := fun x => by
    simpa using Complex.hasSum_re (quad_repr ρ D x)
  have him : ∀ x, (inner ℂ x (ρ x)).im = 0 := fun x => by
    have := Complex.hasSum_im (quad_repr ρ D x)
    simp only [Complex.ofReal_im] at this
    exact this.unique hasSum_zero
  refine ⟨?_, ?_⟩
  · rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    have hz : inner ℂ (ρ x) x = (starRingEnd ℂ) (inner ℂ x (ρ x)) :=
      (inner_conj_symm (ρ x) x).symm
    have h0 : 0 ≤ (inner ℂ x (ρ x)).re := (hre x).nonneg (hnn x)
    have h1 := him x
    rw [hz]
    generalize inner ℂ x (ρ x) = z at h0 h1 ⊢
    refine ⟨Complex.ext (by simp) (by simp [h1]), by simpa using h0⟩
  · -- number-basis trace one
    have hdiag : ∀ k, HasSum (fun i => D.p i * qq D.ψ i k) (ReaderA.EPNI.mel ρ k k).re :=
      fun k => hre (numberKet k)
    refine hasSum_of_ennreal (fun k => (hdiag k).nonneg fun i => hnn _ i) 1 zero_le_one ?_
    calc ∑' k, ENNReal.ofReal (ReaderA.EPNI.mel ρ k k).re
        = ∑' k, ∑' i, ENNReal.ofReal (D.p i * qq D.ψ i k) := by
          congr 1; funext k
          rw [← (hdiag k).tsum_eq, ENNReal.ofReal_tsum_of_nonneg
            (f := fun i => D.p i * qq D.ψ i k) (fun i => hnn _ i) (hdiag k).summable]
      _ = ∑' i, ∑' k, ENNReal.ofReal (D.p i * qq D.ψ i k) := ENNReal.tsum_comm
      _ = ∑' i, ENNReal.ofReal (D.p i) := by
          congr 1; funext i
          by_cases hpi : D.p i = 0
          · simp [hpi]
          · have hv : ‖D.ψ i‖ = 1 :=
              norm_of_inner_one _ (by simpa using D.orthonormal i i hpi hpi)
            have hpar := parseval1 (D.ψ i) hv
            simp_rw [ENNReal.ofReal_mul (D.p_nonneg i)]
            rw [ENNReal.tsum_mul_left]
            unfold qq
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => Complex.normSq_nonneg _) hpar.summable,
              hpar.tsum_eq, ENNReal.ofReal_one, mul_one]
      _ = ENNReal.ofReal 1 := by
          rw [← ENNReal.ofReal_tsum_of_nonneg D.p_nonneg D.sum_one.summable, D.sum_one.tsum_eq]

/-! ## 2. `EntropyBridgeA` -/

/-- An `EigenDecomp` gives eigenvectors on the indices with `p ≠ 0`. -/
lemma eigen_of_decomp (ρ : ReaderA.EPNI.Op n) (D : ReaderA.EPNI.EigenDecomp ρ) (j : ℕ)
    (hj : D.p j ≠ 0) : ρ (D.ψ j) = (D.p j : ℂ) • D.ψ j := by
  refine (D.repr (D.ψ j)).unique ?_
  convert hasSum_single j (f := fun i => ((D.p i : ℂ) * inner ℂ (D.ψ i) (D.ψ j)) • D.ψ i)
    (fun i hi => ?_) using 1
  · rw [D.orthonormal j j hj hj, if_pos rfl, mul_one]
  · by_cases hpi : D.p i = 0
    · simp [hpi]
    · rw [D.orthonormal i j hpi hj, if_neg hi, mul_zero, zero_smul]

theorem decomp_entropy (S : State n) (hE : FiniteEnergy S) (D : ReaderA.EPNI.EigenDecomp S.op) :
    ∑' i, ENNReal.ofReal (Real.negMulLog (D.p i)) = ENNReal.ofReal (entropy S) ∧
      0 ≤ entropy S := by
  let ι := {i : ℕ // D.p i ≠ 0}
  let ψ' : ι → Fock n := fun i => D.ψ i.1
  let p' : ι → ℝ := fun i => D.p i.1
  have hψ' : Orthonormal ℂ ψ' := by
    rw [orthonormal_iff_ite]
    intro i j
    rw [D.orthonormal i.1 j.1 i.2 j.2]
    by_cases h : i = j
    · subst h; simp
    · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]
  have heig : ∀ i, S.op (ψ' i) = (p' i : ℂ) • ψ' i := fun i => eigen_of_decomp S.op D i.1 i.2
  have hp0 : ∀ i, 0 ≤ p' i := fun i => D.p_nonneg i.1
  have hsupp : Function.support D.p ⊆ Set.range (Subtype.val : ι → ℕ) := by
    intro i hi; exact ⟨⟨i, hi⟩, rfl⟩
  have hp1 : HasSum p' 1 := by
    have := (hasSum_subtype_iff_of_support_subset (s := {i | D.p i ≠ 0})
      (fun i hi => hi)).2 D.sum_one
    exact this
  have hp1' : ∀ i, p' i ≤ 1 := fun i => le_hasSum hp1 i (fun j _ => hp0 j)
  have hD := diag_cfc S ψ' p' hψ' heig hp0 hp1
  have ha0 : ∀ k, 0 ≤ (entry (cfc (fun z : ℂ => (-(z.re * Real.log z.re) : ℂ)) S.op) k k).re :=
    fun k => (hD k).nonneg fun i => mul_nonneg (fR_nonneg (hp0 i) (hp1' i)) (qq_nonneg ψ' i k)
  have key := EpniEntropyB.ennreal_swap (fun i => fR (p' i)) (fun k i => qq ψ' i k)
    (fun i => fR_nonneg (hp0 i) (hp1' i)) (fun k i => qq_nonneg ψ' i k)
    (EpniEntropyB.qq_parseval ψ' hψ') _ hD
  have hsum := EpniSummable.entropySummable n S hE
  rw [← ENNReal.ofReal_tsum_of_nonneg ha0 hsum] at key
  refine ⟨?_, tsum_nonneg ha0⟩
  unfold entropy
  rw [key]
  have hneg : ∀ i, Real.negMulLog (D.p i) = fR (D.p i) := by
    intro i; unfold fR Real.negMulLog; ring
  simp only [hneg]
  refine (tsum_subtype_eq_of_support_subset (s := {i | D.p i ≠ 0}) ?_).symm
  intro i hi
  by_contra h
  simp only [Set.mem_setOf_eq, not_not] at h
  apply hi
  simp [h, fR]

theorem entropyBridgeA : EpniClosure.EntropyBridgeA := by
  intro n S hE hS
  obtain ⟨D0⟩ := hS
  have hnn : 0 ≤ entropy S := (decomp_entropy S hE D0).2
  refine ⟨?_, hnn⟩
  unfold ReaderA.EPNI.entropy
  haveI : Nonempty (ReaderA.EPNI.EigenDecomp S.op) := ⟨D0⟩
  simp only [fun D => (decomp_entropy S hE D).1]
  exact iInf_const

/-! ## 3. `OutputBridgeA` -/

theorem bsAmp_eq_v1 (η : ℝ) (k l m m' : ℕ) :
    ReaderA.EPNI.bsAmp η k l m m' = ReaderB.Epni.v1 η m m' k l := by
  unfold ReaderA.EPNI.bsAmp ReaderB.Epni.v1
  by_cases h : m + m' = k + l
  · rw [if_pos h, EpniOrtho.coeff_mixPoly]
    simp only [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_mul]
    refine sum_congr rfl fun q hq => ?_
    rw [mem_range] at hp hq
    by_cases hpq : p + q = m
    · have h2 : k - p + (l - q) = m' := by omega
      rw [if_pos ⟨hpq, h2⟩, if_pos hpq.symm]
      unfold EpniOrtho.Tc
      ring
    · rw [if_neg (fun h' => hpq h'.1), if_neg (fun h' => hpq h'.symm), zero_mul]
  · rw [if_neg h]
    rw [sum_eq_zero, zero_div]
    intro x hx
    refine sum_eq_zero fun y hy => ?_
    simp at hx hy
    rw [if_neg]
    rintro ⟨h1, h2⟩
    omega

theorem bsAmp_eq_oneMode (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (k l m m' : ℕ) :
    ReaderA.EPNI.bsAmp η k l m m' = oneModeBeamCoefficient η k l m m' := by
  rw [bsAmp_eq_v1, EpniOrtho.oneMode_eq_v1 η h0 h1]

lemma mem_pairs {k l : NumberIndex n} {p : Fin n → ℕ × ℕ} :
    p ∈ ReaderA.EPNI.pairs k l ↔ ∀ j, (p j).1 + (p j).2 = k j + l j := by
  simp [ReaderA.EPNI.pairs, Fintype.mem_piFinset, Finset.mem_antidiagonal]

lemma sum_pairs (k l : NumberIndex n) (g : NumberIndex n → NumberIndex n → ℂ) :
    ∑ p ∈ ReaderA.EPNI.pairs k l, g (fun j => (p j).1) (fun j => (p j).2) =
      ∑ x ∈ EpniOrtho.box (k + l), g x (k + l - x) := by
  refine Finset.sum_nbij' (fun p => fun j => (p j).1) (fun x => fun j => (x j, k j + l j - x j))
    ?_ ?_ ?_ ?_ ?_
  · intro p hp
    refine EpniOrtho.mem_box.2 fun j => ?_
    have := mem_pairs.1 hp j
    simp only [Pi.add_apply]
    omega
  · intro x hx
    refine mem_pairs.2 fun j => ?_
    have := EpniOrtho.mem_box.1 hx j
    simp only [Pi.add_apply] at this
    simp only
    omega
  · intro p hp
    funext j
    have := mem_pairs.1 hp j
    refine Prod.ext rfl ?_
    simp only
    omega
  · intro x _
    rfl
  · intro p hp
    congr 1
    funext j
    have := mem_pairs.1 hp j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega

lemma bsAmpN_eq (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (k l : NumberIndex n) (p : Fin n → ℕ × ℕ) :
    ReaderA.EPNI.bsAmpN η k l p =
      beamCoefficient η k l (fun j => (p j).1) (fun j => (p j).2) := by
  unfold ReaderA.EPNI.bsAmpN beamCoefficient
  exact prod_congr rfl fun j _ => bsAmp_eq_oneMode η h0 h1 _ _ _ _

lemma readerA_block (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (SA SB : State n)
    (k k' l : NumberIndex n) :
    ∑ p ∈ ReaderA.EPNI.pairs k l, ∑ p' ∈ ReaderA.EPNI.pairs k' l,
        ((ReaderA.EPNI.bsAmpN η k l p * ReaderA.EPNI.bsAmpN η k' l p' : ℝ) : ℂ) *
          ReaderA.EPNI.mel SA.op (fun j => (p j).1) (fun j => (p' j).1) *
          ReaderA.EPNI.mel SB.op (fun j => (p j).2) (fun j => (p' j).2)
      = outputBlock η SA SB k k' l := by
  simp only [bsAmpN_eq η h0 h1]
  rw [EpniOrtho.outputBlock_box]
  rw [sum_pairs k l (fun x z => ∑ p' ∈ ReaderA.EPNI.pairs k' l,
      ((beamCoefficient η k l x z * beamCoefficient η k' l (fun j => (p' j).1)
        (fun j => (p' j).2) : ℝ) : ℂ) *
        ReaderA.EPNI.mel SA.op x (fun j => (p' j).1) *
        ReaderA.EPNI.mel SB.op z (fun j => (p' j).2))]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_pairs k' l (fun y z => ((beamCoefficient η k l x (k + l - x) *
      beamCoefficient η k' l y z : ℝ) : ℂ) *
        ReaderA.EPNI.mel SA.op x y * ReaderA.EPNI.mel SB.op (k + l - x) z)]
  refine sum_congr rfl fun y _ => ?_
  push_cast
  unfold ReaderA.EPNI.mel entry ReaderA.EPNI.ket numberKet
  ring

/-- **Named open step**: the spectral theorem for positive trace-one operators on `ℓ²(ℕⁿ)`, in
reader A's form (eigenvalues with multiplicity, `ℕ`-indexed, strongly convergent
decomposition). Not available in Mathlib for `lp`. -/
def PositiveTraceOneHasEigenDecomp : Prop :=
  ∀ (n : ℕ) (S : State n), Nonempty (ReaderA.EPNI.EigenDecomp S.op)

theorem outputBridgeA (hEig : PositiveTraceOneHasEigenDecomp) : EpniClosure.OutputBridgeA := by
  intro n η h0 h1 SA SB ρC _ _ hC
  have hC' : ∀ k l, HasSum (outputBlock η SA SB k l) (entry ρC k l) := by
    intro k l
    convert hC k l using 1
    all_goals first
      | rfl
      | (funext r; exact (readerA_block η h0 h1 SA SB k l r).symm)
  let SC : State n := ⟨ρC, EpniOrtho.output_positive η SA SB ρC hC',
    EpniOrtho.trace_one_of η ⟨h0, h1⟩ SA SB ρC hC'⟩
  exact ⟨hEig n SC, SC, rfl, hC'⟩

theorem closure_A_thm_epni' (hEig : PositiveTraceOneHasEigenDecomp) :
    type_of% @ReaderA.EPNI.reading_thm_epni :=
  EpniClosure.closure_A_thm_epni stateBridgeA entropyBridgeA (outputBridgeA hEig)
    EpniOrtho.outputFiniteEnergy

theorem closure_A_abstract_epni' (hEig : PositiveTraceOneHasEigenDecomp) :
    type_of% @ReaderA.EPNI.reading_abstract_epni :=
  EpniClosure.closure_A_abstract_epni stateBridgeA entropyBridgeA (outputBridgeA hEig)
    EpniOrtho.outputFiniteEnergy

end

end EpniBridgeA

#print axioms EpniBridgeA.stateBridgeA
#print axioms EpniBridgeA.entropyBridgeA
#print axioms EpniBridgeA.bsAmp_eq_oneMode
#print axioms EpniBridgeA.outputBridgeA
#print axioms EpniBridgeA.closure_A_thm_epni'
#print axioms EpniBridgeA.closure_A_abstract_epni'
