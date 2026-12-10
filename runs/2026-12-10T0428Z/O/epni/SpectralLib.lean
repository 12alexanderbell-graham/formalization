-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/Spectral.lean with the comparator challenge import replaced by OpenAI's library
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
import Closure.EpniBridgeALib

namespace EpniSpectral

open OAI.EntropyPhotonNumber Finset Filter Topology
open EpniEntropyB (qq qq_nonneg hasSum_of_ennreal)

noncomputable section

/-- A Hilbert basis of eigenvectors (any index type). -/
def EigenHilbertBasis : Prop :=
  ∀ (n : ℕ) (S : State n), ∃ (ι : Type) (b : HilbertBasis ι ℂ (Fock n)) (μ : ι → ℝ),
    ∀ i, S.op (b i) = (μ i : ℂ) • b i

/-! ## 1. From a Hilbert basis of eigenvectors to reader A's `EigenDecomp` -/

section Reduction

variable {n : ℕ} (S : State n) {ι : Type} (b : HilbertBasis ι ℂ (Fock n)) (μ : ι → ℝ)
  (hb : ∀ i, S.op (b i) = (μ i : ℂ) • b i)

include hb in
lemma repr_eig (x : Fock n) :
    HasSum (fun i => ((μ i : ℂ) * inner ℂ (b i) x) • b i) (S.op x) := by
  have h := S.op.hasSum (b.hasSum_repr x)
  convert h using 1
  funext i
  rw [map_smul, hb i, smul_smul, b.repr_apply_apply, mul_comm]

include hb in
lemma quad_eig (x : Fock n) :
    HasSum (fun i => ((μ i * Complex.normSq (inner ℂ (b i) x) : ℝ) : ℂ)) (inner ℂ x (S.op x)) := by
  have h := (innerSL ℂ x).hasSum (repr_eig S b μ hb x)
  simp only [innerSL_apply_apply] at h
  convert h using 1
  funext i
  rw [inner_smul_right, ← inner_conj_symm x (b i), mul_assoc, Complex.mul_conj]
  push_cast
  ring

include hb in
lemma mu_nonneg (i : ι) : 0 ≤ μ i := by
  have h := S.positive.re_inner_nonneg_right (b i)
  rw [hb i, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 i] at h
  simpa using h

include hb in
lemma mu_hasSum : HasSum μ 1 := by
  have hnn : ∀ x i, 0 ≤ μ i * Complex.normSq (inner ℂ (b i) x) :=
    fun x i => mul_nonneg (mu_nonneg S b μ hb i) (Complex.normSq_nonneg _)
  have hdiag : ∀ k, HasSum (fun i => μ i * qq b i k) (entry S.op k k).re := fun k => by
    have := Complex.hasSum_re (quad_eig S b μ hb (numberKet k))
    simp only [Complex.ofReal_re] at this
    exact this
  have hpar : ∀ i, HasSum (fun k => qq b i k) 1 := fun i =>
    EpniEntropyB.qq_parseval b b.orthonormal i
  refine hasSum_of_ennreal (mu_nonneg S b μ hb) 1 zero_le_one ?_
  have key := EpniEntropyB.ennreal_swap μ (fun k i => qq b i k) (mu_nonneg S b μ hb)
    (fun k i => qq_nonneg b i k) hpar _ hdiag
  rw [← key, ← ENNReal.ofReal_tsum_of_nonneg (fun k => EpniOrtho.diag_nonneg S k)
    S.trace_one.summable, S.trace_one.tsum_eq]

include hb in
theorem eigenDecomp_of_basis : Nonempty (ReaderA.EPNI.EigenDecomp S.op) := by
  classical
  have hμ1 := mu_hasSum S b μ hb
  have hμ0 := mu_nonneg S b μ hb
  let s := Function.support μ
  have hs : s.Countable := hμ1.summable.countable_support
  haveI : Countable s := hs.to_subtype
  obtain ⟨f, hf⟩ := exists_injective_nat s
  let p : ℕ → ℝ := Function.extend f (fun i : s => μ i) 0
  let ψ : ℕ → Fock n := Function.extend f (fun i : s => b i) 0
  have hpf : ∀ i : s, p (f i) = μ i := fun i => hf.extend_apply _ _ i
  have hψf : ∀ i : s, ψ (f i) = b i := fun i => hf.extend_apply _ _ i
  have hpout : ∀ m, m ∉ Set.range f → p m = 0 := by
    intro m hm
    simp only [p]
    rw [Function.extend_apply' _ _ _ (fun ⟨a, ha⟩ => hm ⟨a, ha⟩)]
    rfl
  have hsupp : ∀ m, p m ≠ 0 → ∃ i : s, f i = m := by
    intro m hm
    by_contra h
    exact hm (hpout m (fun ⟨a, ha⟩ => h ⟨a, ha⟩))
  -- sums over `ℕ` are sums over `s`, which are sums over `ι`
  have transfer : ∀ (F : ℕ → Fock n) (G : ι → Fock n) (a : Fock n),
      (∀ m, m ∉ Set.range f → F m = 0) → (∀ i : s, F (f i) = G i) →
      (∀ i, μ i = 0 → G i = 0) → HasSum G a → HasSum F a := by
    intro F G a hF hFG hG hGa
    rw [← hf.hasSum_iff hF]
    have hcomp : F ∘ f = fun i : s => G i := funext hFG
    rw [hcomp]
    exact (hasSum_subtype_iff_of_support_subset (s := s) (fun i hi => by
      by_contra h
      exact hi (hG i (by simpa [s] using h)))).2 hGa
  refine ⟨⟨p, ψ, ?_, ?_, ?_, ?_⟩⟩
  · intro m
    by_cases h : m ∈ Set.range f
    · obtain ⟨i, rfl⟩ := h
      rw [hpf]; exact hμ0 i
    · rw [hpout m h]
  · rw [← hf.hasSum_iff hpout]
    have hcomp : p ∘ f = fun i : s => μ i := funext hpf
    rw [hcomp]
    exact (hasSum_subtype_iff_of_support_subset (s := s) (fun i hi => hi)).2 hμ1
  · intro i j hi hj
    obtain ⟨a, rfl⟩ := hsupp i hi
    obtain ⟨c, rfl⟩ := hsupp j hj
    rw [hψf, hψf]
    rw [orthonormal_iff_ite.1 b.orthonormal]
    by_cases h : a = c
    · subst h; simp
    · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg (fun h' => h (hf h'))]
  · intro x
    refine transfer _ (fun i => ((μ i : ℂ) * inner ℂ (b i) x) • b i) _ ?_ ?_ ?_
      (repr_eig S b μ hb x)
    · intro m hm
      rw [hpout m hm]; simp
    · intro i
      rw [hpf, hψf]
    · intro i hi
      simp [hi]

end Reduction


/-! ## 2. A Hilbert basis of eigenvectors from compactness (Mathlib's spectral theorem) -/

/-- **Named open step**: a frozen `State` is a compact operator.
Intended proof: with `P_F x = ∑_{k ∈ F} x_k |k⟩` (finite rank, hence compact),
`‖(ρ - P_F ρ) x‖² = ∑_{k ∉ F} |⟨k|ρ x⟩|² ≤ ∑_{k ∉ F} ⟨k|ρ|k⟩ ⟨x|ρ|x⟩ ≤ ‖ρ‖ ‖x‖² ∑_{k ∉ F} ⟨k|ρ|k⟩`
(Cauchy–Schwarz for the positive form), and the tail of the trace tends to `0`, so `P_F ρ → ρ`
in operator norm (`isCompactOperator_of_tendsto`). -/
def StateCompact : Prop := ∀ (n : ℕ) (S : State n), IsCompactOperator S.op

theorem eigenHilbertBasis_of_compact (hc : StateCompact) : EigenHilbertBasis := by
  intro n S
  classical
  have hsym : S.op.IsSymmetric := S.positive.isSymmetric
  let V : ℂ → Submodule ℂ (Fock n) := fun μ =>
    Module.End.eigenspace (S.op : Module.End ℂ (Fock n)) μ
  have hclosed : ∀ μ, IsClosed (V μ : Set (Fock n)) := by
    intro μ
    have : (V μ : Set (Fock n)) = {x | S.op x = μ • x} := by
      ext x; exact Module.End.mem_eigenspace_iff
    rw [this]
    exact isClosed_eq S.op.continuous (continuous_const_smul μ)
  have hcomp : ∀ μ, CompleteSpace (V μ) := fun μ => (hclosed μ).completeSpace_coe
  choose w bw _ using fun μ => exists_hilbertBasis ℂ (V μ)
  let v : (Σ μ : ℂ, w μ) → Fock n := fun a => ((bw a.1 a.2 : V a.1) : Fock n)
  have hof : OrthogonalFamily ℂ (fun μ => V μ) (fun μ => (V μ).subtypeₗᵢ) :=
    LinearMap.IsSymmetric.orthogonalFamily_eigenspaces hsym
  have hon : Orthonormal ℂ v :=
    hof.orthonormal_sigma_orthonormal (v_family := fun μ => ⇑(bw μ))
      (fun μ => (bw μ).orthonormal)
  have hsp : (Submodule.span ℂ (Set.range v))ᗮ = ⊥ := by
    have hspec := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot (hc n S) hsym
    rw [eq_bot_iff]
    intro y hy
    rw [← hspec, ← Submodule.iInf_orthogonal, Submodule.mem_iInf]
    intro μ
    rw [Submodule.mem_orthogonal]
    intro u hu
    have hyv : ∀ a, inner ℂ y (v a) = 0 := by
      intro a
      have := (Submodule.mem_orthogonal _ y).1 hy (v a) (Submodule.subset_span ⟨a, rfl⟩)
      rw [← inner_conj_symm, this, map_zero]
    have hexp := (bw μ).hasSum_repr ⟨u, hu⟩
    have h2 := ((innerSL ℂ y).comp (V μ).subtypeL).hasSum hexp
    have h3 : HasSum (fun i => ((innerSL ℂ y).comp (V μ).subtypeL)
        ((bw μ).repr ⟨u, hu⟩ i • bw μ i)) 0 := by
      convert hasSum_zero with i
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, map_smul,
        Submodule.subtypeL_apply]
      have := hyv ⟨μ, i⟩
      simp only [v] at this
      rw [this, smul_zero]
    have h4 := h2.unique h3
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Submodule.subtypeL_apply] at h4
    rw [← inner_conj_symm, h4, map_zero]
  let b := HilbertBasis.mkOfOrthogonalEqBot hon hsp
  refine ⟨Σ μ : ℂ, w μ, b, fun a => a.1.re, fun a => ?_⟩
  have hb : b a = v a := by
    simp only [b, HilbertBasis.coe_mkOfOrthogonalEqBot]
  rw [hb]
  have hmem : v a ∈ V a.1 := (bw a.1 a.2).2
  have heig : S.op (v a) = a.1 • v a := Module.End.mem_eigenspace_iff.1 hmem
  have hne : v a ≠ 0 := by
    intro h0
    have := hon.1 a
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hreal : (starRingEnd ℂ) a.1 = a.1 :=
    LinearMap.IsSymmetric.conj_eigenvalue_eq_self hsym
      (Module.End.hasEigenvalue_of_hasEigenvector ⟨hmem, hne⟩)
  rw [heig]
  congr 1
  exact (Complex.conj_eq_iff_re.1 hreal).symm

theorem decomp_of_eigenHilbertBasis (h : EigenHilbertBasis) :
    EpniBridgeA.PositiveTraceOneHasEigenDecomp := by
  intro n S
  obtain ⟨ι, b, μ, hb⟩ := h n S
  exact eigenDecomp_of_basis S b μ hb


theorem decomp_of_compact (hc : StateCompact) : EpniBridgeA.PositiveTraceOneHasEigenDecomp :=
  decomp_of_eigenHilbertBasis (eigenHilbertBasis_of_compact hc)

theorem closure_A_thm_epni_of_compact (hc : StateCompact) :
    type_of% @ReaderA.EPNI.reading_thm_epni :=
  EpniBridgeA.closure_A_thm_epni' (decomp_of_compact hc)

theorem closure_A_abstract_epni_of_compact (hc : StateCompact) :
    type_of% @ReaderA.EPNI.reading_abstract_epni :=
  EpniBridgeA.closure_A_abstract_epni' (decomp_of_compact hc)

end

end EpniSpectral

#print axioms EpniSpectral.eigenDecomp_of_basis
#print axioms EpniSpectral.eigenHilbertBasis_of_compact
#print axioms EpniSpectral.decomp_of_compact
#print axioms EpniSpectral.closure_A_thm_epni_of_compact
#print axioms EpniSpectral.closure_A_abstract_epni_of_compact
