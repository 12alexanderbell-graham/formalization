import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinGap
import Closure.LaughlinPairSpin


/-! # Target O, Laughlin family: readers B and A against the frozen `OAI.LaughlinGap.thm_main`
(run 2026-12-09T0428Z).

The frozen statement is taken with `type_of%`, never retyped. Main results:
* `B_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLB.reading_thm_main)`;
* `A_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLA.reading_thm_main)`.

Both readers define the pair projector from its spin definition (orthogonal projector onto the
`(Q-1)Q`-eigenspace of the pair Casimir). The bridge to OpenAI's explicit pair coefficients is
`Closure.LaughlinPairSpin` (`eigenspace_eq_span`, `starProjection_pairSpinSub`, every `Q ≥ 1`).

Reader B (plain tensors, two-site projector lifted by `pairLift`):
* `B_casimirPair_eq`: B's `casimirPair Q` is `C2 Q` of `Closure.LaughlinPairSpin` (`J₊ = J₋ᴴ` through the
  Kronecker product), so `pairSpace Q = pairSpinSub Q` and `pairMat Q a b = ∑_p c_p(a) c_p(b)`
  (`B_pairMat_eq`), with `c_p` OpenAI's `pairCoefficient` (literally, by `rfl`).
* `B_ip_Hsph`: `⟨ψ, H ψ⟩ = energy ψ` for every tensor `ψ` and every `Q ≥ 1`. Each pair `(i, j)`: the sum over
  configurations is split at the two sites (`sum_split_pair`, representative `a_i = a_j = 0`), and the
  pair amplitude does not depend on the values at `i, j` (`pairAmplitude_update`).
* `B_laughlin_eq`: B's `laughlin Q N` is the frozen `laughlinVector N Q` (renaming `u_i ↦ (i,false)`,
  `v_i ↦ (i,true)`, real coefficients cast to `ℂ`).
* `dist_eq`, `B_ip_sub_PL`: both the frozen `distanceToLaughlinSq` (an `sInf`) and B's `⟨ψ, ψ - P_L ψ⟩`
  equal `‖ψ‖² - |⟨Ψ,ψ⟩|²/‖Ψ‖²` (also when `Ψ = 0`, where both read `‖ψ‖²`).
* `B_antisymm_iff`: antisymmetry under all permutations ⟺ under transpositions.

Reader A (`EuclideanSpace` tensors; the projector is the eigenspace projector of the `N`-site
pair Casimir built from `site` matrices):
* `pairCasimir_intw`: on every two-site slice `sl i j x` (other sites frozen) A's `pairCasimir i j`
  acts as `C2 Q`; hence (`mem_pairSpinSubA`) a tensor has pair spin `Q-1` at `(i,j)` iff all its slices
  are `(Q-1)Q`-eigenvectors of `C2 Q`.
* `A_pairProj_eq`: A's `pairProj i j` (for `i ≠ j`, `Q ≥ 1`) IS B's explicit `pairLift Q N i j`, i.e.
  `∑_p |c_p⟩⟨c_p|` at sites `i, j` (range: the slices of `pairLift` are combinations of the `c_p`;
  orthogonality: `pairLift` is symmetric (`B_pairLift_symm`) and fixes pair-spin-`(Q-1)` vectors
  (`pairLift_fix`, from `slice_expand`)).
* `A_ip_HNQ`: `⟪ψ, H_{N,Q} ψ⟫ = energy ψ`; `A_laughlinVec_eq`: A's integer-coefficient Laughlin vector is
  the frozen one; `A_laughlinProj_eq`: A's `starProjection` onto `ℂ ∙ Ψ` is B's `PL`;
  `A_ip_gap`: `⟪ψ, (1/25)(1 - P_L) ψ⟫ = (1/25) distanceToLaughlinSq ψ` (as a real number in `ℂ`, so the
  imaginary-part clause of A's `ComplexOrder` inequality is automatic).
The thresholds `N₀ ≥ 2` are quantified identically, so all three statements are equivalent.
-/

open Finset Matrix
open scoped Kronecker ComplexConjugate

namespace TargetO.LaughlinGapAB

/-! ## Reader B's pair projector is OpenAI's `∑_p |c_p⟩⟨c_p|` -/

theorem B_JmPair_conjTranspose (Q : ℕ) :
    (ReaderLB.JmPair Q)ᴴ = TargetO.LaughlinPairSpin.Tp Q := by
  unfold ReaderLB.JmPair TargetO.LaughlinPairSpin.Tp TargetO.LaughlinPairSpin.Jplus
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
  rfl

theorem B_casimirPair_eq (Q : ℕ) : ReaderLB.casimirPair Q = TargetO.LaughlinPairSpin.C2 Q := by
  unfold ReaderLB.casimirPair TargetO.LaughlinPairSpin.C2
  rw [B_JmPair_conjTranspose]
  rfl

theorem B_pairSpace_eq (Q : ℕ) :
    ReaderLB.pairSpace Q = TargetO.LaughlinPairSpin.pairSpinSub Q := by
  unfold ReaderLB.pairSpace TargetO.LaughlinPairSpin.pairSpinSub
  rw [B_casimirPair_eq]

theorem B_pairMat_eq (Q : ℕ) (hQ : 1 ≤ Q) (a b : ReaderLB.Orb Q × ReaderLB.Orb Q) :
    ReaderLB.pairMat Q a b = ∑ p : Fin (2 * Q - 1),
      (OAI.Laughlin.pairCoefficient Q p a.1 a.2 : ℂ) *
        (OAI.Laughlin.pairCoefficient Q p b.1 b.2 : ℂ) := by
  unfold ReaderLB.pairMat ReaderLB.pairProj
  simp only [B_pairSpace_eq]
  rw [TargetO.LaughlinPairSpin.starProjection_pairSpinSub Q hQ, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp only [TargetO.LaughlinPairSpin.pairVecE, TargetO.LaughlinPairSpin.pairVec, map_one, one_mul,
    Complex.conj_ofReal]
  rw [mul_comm]
  rfl


/-! ## Splitting a configuration sum at two sites -/

theorem sum_split_pair {N M : ℕ} {β : Type*} [AddCommMonoid β] {i j : Fin N} (hij : i ≠ j)
    (z : Fin M) (f : (Fin N → Fin M) → β) :
    ∑ x, f x = ∑ a, if a i = z ∧ a j = z then
      ∑ u, ∑ v, f (Function.update (Function.update a i u) j v) else 0 := by
  rw [← Finset.sum_filter]
  simp_rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun t => Function.update (Function.update t.1 i t.2.1) j t.2.2)
    (fun x => (Function.update (Function.update x i z) j z, (x i, x j))) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x _
    simp [Function.update_of_ne hij, Function.update_self]
  · rintro ⟨a, u, v⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h
    simp only [Function.update_of_ne hij, Function.update_self]
    refine Prod.ext ?_ rfl
    funext k
    simp only [Function.update_apply]
    split_ifs with h1 h2 <;> simp_all
  · intro x _
    funext k
    simp only [Function.update_apply]
    split_ifs with h1 h2 <;> simp_all
  · intro _ _; rfl

/-- `A_p(a)` depends on `a` only away from the sites `i, j`. -/
theorem pairAmplitude_update {N Q : ℕ} (ψ : OAI.Laughlin.State N Q) (i j : Fin N) (p : ℕ) (a : Fin N → Fin (Q + 1)) (u v : Fin (Q + 1)) :
    OAI.Laughlin.pairAmplitude ψ i j p (Function.update (Function.update a i u) j v) =
      OAI.Laughlin.pairAmplitude ψ i j p a := by
  unfold OAI.Laughlin.pairAmplitude
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem B_pairLift_eq (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) (i j : Fin N)
    (x : Fin N → Fin (Q + 1)) :
    ReaderLB.pairLift Q N i j ψ x = ∑ p ∈ range (2 * Q - 1),
      (OAI.Laughlin.pairCoefficient Q p (x i) (x j) : ℂ) * OAI.Laughlin.pairAmplitude ψ i j p x := by
  unfold ReaderLB.pairLift OAI.Laughlin.pairAmplitude
  simp_rw [B_pairMat_eq Q hQ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem B_ip_pairLift (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    ReaderLB.ip ψ (ReaderLB.pairLift Q N i j ψ) =
      ((∑ p ∈ range (2 * Q - 1), ∑ a : Fin N → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖OAI.Laughlin.pairAmplitude ψ i j p a‖ ^ 2 else 0 : ℝ) : ℂ) := by
  unfold ReaderLB.ip
  simp_rw [B_pairLift_eq Q N hQ ψ i j, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_split_pair hij 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · simp only [pairAmplitude_update ψ i j]
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold OAI.Laughlin.pairAmplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Function.update_of_ne hij, Function.update_self]
    ring
  · rfl

theorem B_ip_Hsph_eq_sum (Q N : ℕ) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ReaderLB.ip ψ (ReaderLB.pairLift Q N i j ψ) := by
  unfold ReaderLB.ip ReaderLB.Hsph
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem B_ip_Hsph (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ) = (OAI.Laughlin.energy ψ : ℂ) := by
  rw [B_ip_Hsph_eq_sum]
  unfold OAI.Laughlin.energy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [B_ip_pairLift Q N hQ ψ (ne_of_lt (Finset.mem_Ioi.mp hj))]


/-! ## Reader B's Laughlin vector is OpenAI's -/

/-- `u_i ↦ (i, false)`, `v_i ↦ (i, true)`. -/
def spinorVar (N : ℕ) : Fin N ⊕ Fin N → Fin N × Bool :=
  Sum.elim (fun i => (i, false)) (fun i => (i, true))

theorem spinorVar_injective (N : ℕ) : Function.Injective (spinorVar N) := by
  rintro (a | a) (b | b) h <;> simp_all [spinorVar]

open MvPolynomial in
theorem B_laughlinPoly_eq (N : ℕ) :
    map (algebraMap ℝ ℂ) (rename (spinorVar N) (ReaderLB.laughlinPoly N)) =
      OAI.Laughlin.laughlinPolynomial N := by
  unfold ReaderLB.laughlinPoly OAI.Laughlin.laughlinPolynomial
  simp only [map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [OAI.Laughlin.bracket, spinorVar]

theorem B_laughlin_eq (Q N : ℕ) : ReaderLB.laughlin Q N = OAI.Laughlin.laughlinVector N Q := by
  funext x
  unfold ReaderLB.laughlin OAI.Laughlin.laughlinVector
  rw [← B_laughlinPoly_eq, MvPolynomial.coeff_map]
  have hm : OAI.Laughlin.monomialExponent x = Finsupp.mapDomain (spinorVar N)
      (Finsupp.equivFunOnFinite.symm
        (Sum.elim (fun i => ((Fin.rev (x i) : Fin (Q + 1)) : ℕ)) (fun i => ((x i : Fin (Q + 1)) : ℕ)))) := by
    ext ⟨i, b⟩
    cases b
    · rw [show ((i, false) : Fin N × Bool) = spinorVar N (Sum.inl i) from rfl,
        Finsupp.mapDomain_apply_of_injective (spinorVar_injective N)]
      simp [OAI.Laughlin.monomialExponent, Fin.val_rev, spinorVar]
    · rw [show ((i, true) : Fin N × Bool) = spinorVar N (Sum.inr i) from rfl,
        Finsupp.mapDomain_apply_of_injective (spinorVar_injective N)]
      simp [OAI.Laughlin.monomialExponent, spinorVar]
  rw [hm, MvPolynomial.coeff_rename_mapDomain _ (spinorVar_injective N)]
  push_cast
  rfl

/-! ## The distance to the Laughlin line (copied from `Closure.LaughlinGap`, generic index type) -/

theorem normSq_expand {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) (c : ℂ) :
    ∑ S, Complex.normSq (φ S - c * Ψ S) = ∑ S, Complex.normSq (φ S) -
      2 * (starRingEnd ℂ c * ∑ S, star (Ψ S) * φ S).re + Complex.normSq c * ∑ S, Complex.normSq (Ψ S) := by
  have h : ∀ S, Complex.normSq (φ S - c * Ψ S) = Complex.normSq (φ S) -
      2 * (starRingEnd ℂ c * (star (Ψ S) * φ S)).re + Complex.normSq c * Complex.normSq (Ψ S) := by
    intro S
    rw [Complex.normSq_sub, Complex.normSq_mul, map_mul]
    have : φ S * (starRingEnd ℂ c * starRingEnd ℂ (Ψ S)) = starRingEnd ℂ c * (star (Ψ S) * φ S) := by
      rw [Complex.star_def]; ring
    rw [this]; ring
  rw [Finset.sum_congr rfl (fun S _ => h S), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.mul_sum (s := univ) (a := starRingEnd ℂ c),
    Complex.re_sum]

theorem sum_normSq_eq_zero {ι : Type*} [Fintype ι] (Ψ : ι → ℂ)
    (h : ∑ S, Complex.normSq (Ψ S) = 0) : ∀ S, Ψ S = 0 := by
  intro S
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S))).mp h S
    (mem_univ S)
  exact Complex.normSq_eq_zero.mp this

theorem dist_lower {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) (c : ℂ) :
    ∑ S, Complex.normSq (φ S) -
      (∑ S, Complex.normSq (Ψ S))⁻¹ * Complex.normSq (∑ S, star (Ψ S) * φ S) ≤
      ∑ S, Complex.normSq (φ S - c * Ψ S) := by
  rw [normSq_expand]
  set r := ∑ S, Complex.normSq (Ψ S) with hr
  set z := ∑ S, star (Ψ S) * φ S with hz
  rcases (Finset.sum_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S)) : 0 ≤ r).lt_or_eq with
    hpos | hzero
  · have hr0 : r ≠ 0 := ne_of_gt hpos
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      Complex.normSq_apply]
    have key : (∑ S, Complex.normSq (φ S) - 2 * (c.re * z.re - -c.im * z.im) +
        (c.re * c.re + c.im * c.im) * r) - (∑ S, Complex.normSq (φ S) -
          r⁻¹ * (z.re * z.re + z.im * z.im)) =
        r⁻¹ * ((r * c.re - z.re) ^ 2 + (r * c.im - z.im) ^ 2) := by
      field_simp; ring
    have : 0 ≤ r⁻¹ * ((r * c.re - z.re) ^ 2 + (r * c.im - z.im) ^ 2) := by positivity
    linarith
  · have hΨ := sum_normSq_eq_zero Ψ hzero.symm
    have hz0 : z = 0 := by rw [hz]; simp [hΨ]
    have hr' : r = 0 := hzero.symm
    rw [hz0, hr']; simp

theorem dist_attained {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) :
    ∑ S, Complex.normSq (φ S - ((∑ S, star (Ψ S) * φ S) /
        ((∑ S, Complex.normSq (Ψ S) : ℝ) : ℂ)) * Ψ S) =
      ∑ S, Complex.normSq (φ S) -
        (∑ S, Complex.normSq (Ψ S))⁻¹ * Complex.normSq (∑ S, star (Ψ S) * φ S) := by
  rw [normSq_expand]
  set r := ∑ S, Complex.normSq (Ψ S) with hr
  set z := ∑ S, star (Ψ S) * φ S with hz
  rcases (Finset.sum_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S)) : 0 ≤ r).lt_or_eq with
    hpos | hzero
  · have hr0 : r ≠ 0 := ne_of_gt hpos
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      Complex.normSq_apply, Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp; ring
  · have hΨ := sum_normSq_eq_zero Ψ hzero.symm
    have hz0 : z = 0 := by rw [hz]; simp [hΨ]
    have hr' : r = 0 := hzero.symm
    rw [hz0, hr']; simp

/-- The frozen `distanceToLaughlinSq` in closed form `‖ψ‖² - |⟨Ψ,ψ⟩|²/‖Ψ‖²` (also when `Ψ = 0`). -/
theorem dist_eq {N Q : ℕ} (ψ : OAI.Laughlin.State N Q) :
    OAI.Laughlin.distanceToLaughlinSq ψ = ∑ a, Complex.normSq (ψ a) -
      (∑ a, Complex.normSq (OAI.Laughlin.laughlinVector N Q a))⁻¹ *
        Complex.normSq (∑ a, star (OAI.Laughlin.laughlinVector N Q a) * ψ a) := by
  have hs : ∀ c : ℂ, ∑ a : Fin N → Fin (Q + 1), ‖ψ a - c * OAI.Laughlin.laughlinVector N Q a‖ ^ 2 =
      ∑ a, Complex.normSq (ψ a - c * OAI.Laughlin.laughlinVector N Q a) := by
    intro c; simp only [Complex.sq_norm]
  unfold OAI.Laughlin.distanceToLaughlinSq
  apply le_antisymm
  · refine csInf_le ⟨0, ?_⟩ ⟨(∑ a, star (OAI.Laughlin.laughlinVector N Q a) * ψ a) /
      ((∑ a, Complex.normSq (OAI.Laughlin.laughlinVector N Q a) : ℝ) : ℂ), ?_⟩
    · rintro _ ⟨c, rfl⟩; positivity
    · dsimp only
      rw [hs, dist_attained]
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨c, rfl⟩
    dsimp only
    rw [hs]
    exact dist_lower _ _ c

/-- Reader B's `⟨ψ, (1 - P_L) ψ⟩` in the same closed form. -/
theorem B_ip_sub_PL_complex (Q N : ℕ) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.ip ψ (ψ - ReaderLB.PL Q N ψ) = ((∑ a, Complex.normSq (ψ a) -
      (∑ a, Complex.normSq (ReaderLB.laughlin Q N a))⁻¹ *
        Complex.normSq (∑ a, star (ReaderLB.laughlin Q N a) * ψ a) : ℝ) : ℂ) := by
  set Ψ := ReaderLB.laughlin Q N
  set z := ∑ a, star (Ψ a) * ψ a with hz
  set r := ∑ a, Complex.normSq (Ψ a) with hr
  have h1 : ReaderLB.ip Ψ ψ = z := rfl
  have h2 : ReaderLB.ip Ψ Ψ = (r : ℂ) := by
    unfold ReaderLB.ip; rw [hr, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have h3 : ReaderLB.ip ψ Ψ = conj z := by
    unfold ReaderLB.ip; rw [hz, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, Complex.star_def, Complex.conj_conj, mul_comm]
  have h4 : ReaderLB.ip ψ ψ = ((∑ a, Complex.normSq (ψ a) : ℝ) : ℂ) := by
    unfold ReaderLB.ip; rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]
  have h5 : ReaderLB.ip ψ (ψ - ReaderLB.PL Q N ψ) =
      ReaderLB.ip ψ ψ - (ReaderLB.ip Ψ ψ / ReaderLB.ip Ψ Ψ) * ReaderLB.ip ψ Ψ := by
    unfold ReaderLB.PL
    unfold ReaderLB.ip
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [h5, h1, h2, h3, h4, mul_comm, ← mul_div_assoc, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_div,
    ← Complex.ofReal_sub, div_eq_inv_mul]

theorem B_ip_sub_PL (Q N : ℕ) (ψ : ReaderLB.Tens Q N) :
    (ReaderLB.ip ψ (ψ - ReaderLB.PL Q N ψ)).re = ∑ a, Complex.normSq (ψ a) -
      (∑ a, Complex.normSq (ReaderLB.laughlin Q N a))⁻¹ *
        Complex.normSq (∑ a, star (ReaderLB.laughlin Q N a) * ψ a) := by
  rw [B_ip_sub_PL_complex, Complex.ofReal_re]

/-! ## Antisymmetry: all permutations vs transpositions -/

theorem B_antisymm_iff {N Q : ℕ} (ψ : OAI.Laughlin.State N Q) :
    ReaderLB.IsAntisymm ψ ↔ OAI.Laughlin.Antisymmetric ψ := by
  constructor
  · intro h i j hij a
    rw [h, Equiv.Perm.sign_swap hij]; simp
  · intro hψ σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro a; simp
    | swap_mul f x y hxy ih =>
      intro a
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
      have : a ∘ ⇑(Equiv.swap x y * f) = (a ∘ ⇑(Equiv.swap x y)) ∘ ⇑f := by
        rw [Equiv.Perm.coe_mul]; rfl
      rw [this, ih, hψ x y hxy]; push_cast; ring

/-! ## Main theorem for reader B -/

theorem B_quad (N : ℕ) (hN : 2 ≤ N) (ψ : OAI.Laughlin.State N (3 * (N - 1))) :
    (ReaderLB.ip ψ (ReaderLB.Hsph (3 * (N - 1)) N ψ)).re = OAI.Laughlin.energy ψ ∧
      (ReaderLB.ip ψ (ψ - ReaderLB.PL (3 * (N - 1)) N ψ)).re =
        OAI.Laughlin.distanceToLaughlinSq ψ := by
  refine ⟨?_, ?_⟩
  · rw [B_ip_Hsph _ _ (by omega), Complex.ofReal_re]
  · rw [B_ip_sub_PL, dist_eq, B_laughlin_eq]

theorem B_main_mp : (type_of% @OAI.LaughlinGap.thm_main) → (type_of% @ReaderLB.reading_thm_main) := by
  intro h
  obtain ⟨N₀, h2, hN₀⟩ := h
  refine ⟨N₀, h2, fun N hN Q hQ ψ hψ => ?_⟩
  subst hQ
  obtain ⟨e1, e2⟩ := B_quad N (by omega) ψ
  rw [e1, e2]
  exact hN₀ N hN ψ ((B_antisymm_iff ψ).1 hψ)

theorem B_main_mpr : (type_of% @ReaderLB.reading_thm_main) → (type_of% @OAI.LaughlinGap.thm_main) := by
  intro h
  obtain ⟨N₀, h2, hN₀⟩ := h
  refine ⟨N₀, h2, fun N hN ψ hψ => ?_⟩
  obtain ⟨e1, e2⟩ := B_quad N (by omega) ψ
  rw [← e1, ← e2]
  exact hN₀ N hN _ rfl ψ ((B_antisymm_iff ψ).2 hψ)

theorem B_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLB.reading_thm_main) :=
  ⟨B_main_mp, B_main_mpr⟩

/-! ## Reader A: the pair projector on the `N`-particle space -/

section ReaderA

variable {Q N : ℕ}

/-- The two-site slice of an `N`-particle tensor at sites `i, j`, the other sites frozen as in `x`. -/
def sl (i j : Fin N) (x : Fin N → Fin (Q + 1)) (v : (Fin N → Fin (Q + 1)) → ℂ) :
    TargetO.LaughlinPairSpin.Idx Q → ℂ :=
  fun uw => v (Function.update (Function.update x i uw.1) j uw.2)

theorem site_mulVec (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (i : Fin N)
    (v : (Fin N → Fin (Q + 1)) → ℂ) (x : Fin N → Fin (Q + 1)) :
    (ReaderLA.site A i *ᵥ v) x = ∑ t, A (x i) t * v (Function.update x i t) := by
  have h : ∀ t, A (x i) t * v (Function.update x i t) =
      ∑ y, if y = Function.update x i t then A (x i) (y i) * v y else 0 := by
    intro t; rw [Finset.sum_ite_eq']; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [mulVec, dotProduct, ReaderLA.site]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [Finset.sum_eq_single (y i)]
    · split_ifs with h'
      · rfl
      · refine absurd ?_ h'
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, hy k hk]
    · intro t _ ht
      split_ifs with h
      · exact absurd (by rw [h]; simp) ht
      · rfl
    · simp
  · rw [zero_mul]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    split_ifs with h
    · subst h
      exact absurd (fun k hk => by simp [Function.update_of_ne hk]) hy
    · rfl

/-- `M` (on `N` sites) acts on every `(i,j)`-slice as `M'` (on two sites). -/
def Intw (i j : Fin N) (M : Matrix (Fin N → Fin (Q + 1)) (Fin N → Fin (Q + 1)) ℂ)
    (M' : Matrix (TargetO.LaughlinPairSpin.Idx Q) (TargetO.LaughlinPairSpin.Idx Q) ℂ) : Prop :=
  ∀ x v, sl i j x (M *ᵥ v) = M' *ᵥ sl i j x v

theorem Intw.add {i j : Fin N} {M K M' K'} (h1 : Intw (Q := Q) i j M M') (h2 : Intw i j K K') :
    Intw i j (M + K) (M' + K') := by
  intro x v
  rw [add_mulVec, add_mulVec, ← h1, ← h2]; rfl

theorem Intw.mul {i j : Fin N} {M K M' K'} (h1 : Intw (Q := Q) i j M M') (h2 : Intw i j K K') :
    Intw i j (M * K) (M' * K') := by
  intro x v
  rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2]

theorem Intw.smul {i j : Fin N} {M M'} (c : ℂ) (h1 : Intw (Q := Q) i j M M') :
    Intw i j (c • M) (c • M') := by
  intro x v
  rw [smul_mulVec, smul_mulVec, ← h1]; rfl

theorem Intw.site_i {i j : Fin N} (hij : i ≠ j) (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) :
    Intw i j (ReaderLA.site A i) (A ⊗ₖ (1 : Matrix _ _ ℂ)) := by
  intro x v
  funext ⟨u, w⟩
  rw [TargetO.LaughlinPairSpin.kron_one_mulVec]
  show (ReaderLA.site A i *ᵥ v) (Function.update (Function.update x i u) j w) = _
  rw [site_mulVec]
  simp only [sl, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_of_ne hij, Function.update_self, Function.update_comm hij,
    Function.update_idem, Function.update_comm hij]

theorem Intw.site_j {i j : Fin N} (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) :
    Intw i j (ReaderLA.site A j) ((1 : Matrix _ _ ℂ) ⊗ₖ A) := by
  intro x v
  funext ⟨u, w⟩
  rw [TargetO.LaughlinPairSpin.one_kron_mulVec]
  show (ReaderLA.site A j *ᵥ v) (Function.update (Function.update x i u) j w) = _
  rw [site_mulVec]
  simp only [sl, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_self, Function.update_idem]

theorem pairCasimir_intw {i j : Fin N} (hij : i ≠ j) :
    Intw i j (ReaderLA.pairCasimir (Q := Q) i j) (TargetO.LaughlinPairSpin.C2 Q) := by
  have hz := (Intw.site_i hij (ReaderLA.Jz Q)).add (Intw.site_j (i := i) (ReaderLA.Jz Q))
  have hp := (Intw.site_i hij (ReaderLA.Jplus Q)).add (Intw.site_j (i := i) (ReaderLA.Jplus Q))
  have hm := (Intw.site_i hij (ReaderLA.Jminus Q)).add (Intw.site_j (i := i) (ReaderLA.Jminus Q))
  exact (hz.mul hz).add (((hp.mul hm).add (hm.mul hp)).smul (1 / 2 : ℂ))

theorem mem_pairSpinSubA {i j : Fin N} (hij : i ≠ j) (v : ReaderLA.TensorSp Q N) :
    v ∈ ReaderLA.pairSpinSub (Q := Q) i j ↔
      ∀ x, TargetO.LaughlinPairSpin.C2 Q *ᵥ sl i j x (WithLp.ofLp v) =
        (((Q : ℂ) - 1) * Q) • sl i j x (WithLp.ofLp v) := by
  rw [ReaderLA.pairSpinSub, Module.End.mem_eigenspace_iff]
  have e : ∀ w : ReaderLA.TensorSp Q N, WithLp.ofLp (Matrix.toEuclideanLin
      (ReaderLA.pairCasimir (Q := Q) i j) w) = ReaderLA.pairCasimir (Q := Q) i j *ᵥ WithLp.ofLp w := by
    intro w; rw [Matrix.ofLp_toLpLin]; rfl
  constructor
  · intro h x
    rw [← pairCasimir_intw hij]
    have := congrArg WithLp.ofLp h
    rw [e, WithLp.ofLp_smul] at this
    rw [this]; rfl
  · intro h
    apply WithLp.ofLp_injective 2
    rw [e, WithLp.ofLp_smul]
    funext y
    have hy := congrFun (h y) (y i, y j)
    rw [← pairCasimir_intw hij] at hy
    simpa [sl] using hy

/-- An eigenvector of the two-site Casimir (eigenvalue `(Q-1)Q`) is `∑_p ⟨c_p, s⟩ c_p`. -/
theorem slice_expand (hQ : 1 ≤ Q) (s : TargetO.LaughlinPairSpin.Idx Q → ℂ)
    (hs : TargetO.LaughlinPairSpin.C2 Q *ᵥ s = (((Q : ℂ) - 1) * Q) • s) (u w : Fin (Q + 1)) :
    s (u, w) = ∑ p : Fin (2 * Q - 1),
      (∑ u' : Fin (Q + 1), ∑ w' : Fin (Q + 1),
        (OAI.Laughlin.pairCoefficient Q p u' w' : ℂ) * s (u', w')) *
        (OAI.Laughlin.pairCoefficient Q p u w : ℂ) := by
  have hmem : WithLp.toLp 2 s ∈ TargetO.LaughlinPairSpin.pairSpinSub Q := by
    rw [TargetO.LaughlinPairSpin.pairSpinSub, Module.End.mem_eigenspace_iff]
    show Matrix.toLpLin 2 2 (TargetO.LaughlinPairSpin.C2 Q) (WithLp.toLp 2 s) = _
    rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, hs, WithLp.toLp_smul]
  have h := TargetO.LaughlinPairSpin.starProjection_pairSpinSub Q hQ (WithLp.toLp 2 s)
  rw [Submodule.starProjection_eq_self_iff.mpr hmem] at h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (TargetO.LaughlinPairSpin.Idx Q) => z (u, w)) h
  simp only at h2
  rw [h2, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun w' _ => ?_
    simp [TargetO.LaughlinPairSpin.pairVecE, TargetO.LaughlinPairSpin.pairVec]
    rw [mul_comm]
    rfl

theorem B_ip_pairLift_bilin (hQ : 1 ≤ Q) (φ χ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    ReaderLB.ip φ (ReaderLB.pairLift Q N i j χ) =
      ∑ p ∈ range (2 * Q - 1), ∑ a : Fin N → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then
          conj (OAI.Laughlin.pairAmplitude φ i j p a) * OAI.Laughlin.pairAmplitude χ i j p a
        else 0 := by
  unfold ReaderLB.ip
  simp_rw [B_pairLift_eq Q N hQ χ i j, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_split_pair hij 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · simp only [pairAmplitude_update χ i j]
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold OAI.Laughlin.pairAmplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Function.update_of_ne hij, Function.update_self]
    ring
  · rfl

theorem B_pairLift_symm (hQ : 1 ≤ Q) (φ χ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    conj (ReaderLB.ip φ (ReaderLB.pairLift Q N i j χ)) = ReaderLB.ip χ (ReaderLB.pairLift Q N i j φ) := by
  rw [B_ip_pairLift_bilin hQ _ _ hij, B_ip_pairLift_bilin hQ _ _ hij, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [map_mul, Complex.conj_conj, mul_comm]
  · simp

theorem inner_eq_ip (a b : ReaderLA.TensorSp Q N) :
    inner ℂ a b = ReaderLB.ip (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [PiLp.inner_apply]
  unfold ReaderLB.ip
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_comm]

theorem ip_conj (a b : ReaderLB.Tens Q N) : ReaderLB.ip a b = conj (ReaderLB.ip b a) := by
  unfold ReaderLB.ip
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Vectors of pair spin `Q - 1` at sites `i, j` are fixed by B's explicit pair operator. -/
theorem pairLift_fix (hQ : 1 ≤ Q) {i j : Fin N} (hij : i ≠ j) (v : ReaderLA.TensorSp Q N)
    (hv : v ∈ ReaderLA.pairSpinSub (Q := Q) i j) :
    ReaderLB.pairLift Q N i j (WithLp.ofLp v) = WithLp.ofLp v := by
  rw [mem_pairSpinSubA hij] at hv
  funext y
  rw [B_pairLift_eq Q N hQ, ← Fin.sum_univ_eq_sum_range
    (fun p => (OAI.Laughlin.pairCoefficient Q p (y i) (y j) : ℂ) *
      OAI.Laughlin.pairAmplitude (WithLp.ofLp v) i j p y)]
  have h := slice_expand hQ _ (hv y) (y i) (y j)
  simp only [sl, Function.update_eq_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  rfl

theorem A_pairProj_eq (hQ : 1 ≤ Q) {i j : Fin N} (hij : i ≠ j) (ψ : ReaderLA.TensorSp Q N) :
    ReaderLA.pairProj (Q := Q) i j ψ =
      WithLp.toLp 2 (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)) := by
  unfold ReaderLA.pairProj
  rw [ContinuousLinearMap.coe_coe]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_pairSpinSubA hij]
    intro x
    have hs : sl i j x (WithLp.ofLp (WithLp.toLp 2 (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)))) =
        ∑ p ∈ range (2 * Q - 1), OAI.Laughlin.pairAmplitude (WithLp.ofLp ψ) i j p x •
          TargetO.LaughlinPairSpin.pairVec Q p := by
      funext ⟨u, w⟩
      simp only [sl, B_pairLift_eq Q N hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        pairAmplitude_update, Function.update_of_ne hij, Function.update_self]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm]
      rfl
    rw [hs, mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mulVec_smul, TargetO.LaughlinPairSpin.C2_mulVec_pairVec, smul_comm]
  · intro w hw
    rw [inner_sub_left, inner_eq_ip, inner_eq_ip]
    have e1 : ReaderLB.ip (WithLp.ofLp ψ) (WithLp.ofLp w) =
        ReaderLB.ip (WithLp.ofLp ψ) (ReaderLB.pairLift Q N i j (WithLp.ofLp w)) := by
      rw [pairLift_fix hQ hij w hw]
    rw [e1, ip_conj (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)), ← B_pairLift_symm hQ _ _ hij,
      sub_self]

theorem A_ip_HNQ (hQ : 1 ≤ Q) (ψ : ReaderLA.TensorSp Q N) :
    inner ℂ ψ (ReaderLA.HNQ Q N ψ) = (OAI.Laughlin.energy (WithLp.ofLp ψ) : ℂ) := by
  rw [← B_ip_Hsph Q N hQ, B_ip_Hsph_eq_sum, ReaderLA.HNQ, LinearMap.sum_apply, inner_sum]
  have h1 : ∀ p ∈ ReaderLA.pairs N, inner ℂ ψ (ReaderLA.pairProj (Q := Q) p.1 p.2 ψ) =
      ReaderLB.ip (WithLp.ofLp ψ) (ReaderLB.pairLift Q N p.1 p.2 (WithLp.ofLp ψ)) := by
    intro p hp
    have hp' : p.1 < p.2 := by simpa [ReaderLA.pairs] using hp
    rw [A_pairProj_eq hQ (ne_of_lt hp'), inner_eq_ip]
  rw [Finset.sum_congr rfl h1, ReaderLA.pairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf]

/-- `u_i = (0, i) ↦ (i, false)`, `v_i = (1, i) ↦ (i, true)`. -/
def spinorVarA (N : ℕ) : Fin 2 × Fin N → Fin N × Bool := fun a => (a.2, decide (a.1 = 1))

theorem spinorVarA_injective (N : ℕ) : Function.Injective (spinorVarA N) := by
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
  simp only [spinorVarA, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  subst h1
  fin_cases a1 <;> fin_cases b1 <;> simp_all

open MvPolynomial in
theorem A_laughlinPoly_eq (N : ℕ) :
    map (Int.castRingHom ℂ) (rename (spinorVarA N) (ReaderLA.laughlinPoly N)) =
      OAI.Laughlin.laughlinPolynomial N := by
  unfold ReaderLA.laughlinPoly OAI.Laughlin.laughlinPolynomial ReaderLA.pairs
  rw [map_prod, map_prod, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · simp [OAI.Laughlin.bracket, spinorVarA]
  · simp

theorem A_laughlinVec_eq (N : ℕ) :
    WithLp.ofLp (ReaderLA.laughlinVec N) = OAI.Laughlin.laughlinVector N (3 * (N - 1)) := by
  funext x
  unfold ReaderLA.laughlinVec OAI.Laughlin.laughlinVector
  rw [← A_laughlinPoly_eq, MvPolynomial.coeff_map]
  have hm : OAI.Laughlin.monomialExponent x = Finsupp.mapDomain (spinorVarA N)
      (ReaderLA.monomialOf (3 * (N - 1)) N x) := by
    ext ⟨i, b⟩
    cases b
    · rw [show ((i, false) : Fin N × Bool) = spinorVarA N (0, i) from rfl,
        Finsupp.mapDomain_apply_of_injective (spinorVarA_injective N)]
      simp [OAI.Laughlin.monomialExponent, ReaderLA.monomialOf, spinorVarA]
    · rw [show ((i, true) : Fin N × Bool) = spinorVarA N (1, i) from rfl,
        Finsupp.mapDomain_apply_of_injective (spinorVarA_injective N)]
      simp [OAI.Laughlin.monomialExponent, ReaderLA.monomialOf, spinorVarA]
  rw [hm, MvPolynomial.coeff_rename_mapDomain _ (spinorVarA_injective N)]
  push_cast
  rfl

theorem A_laughlinProj_eq (N : ℕ) (ψ : ReaderLA.TensorSp (3 * (N - 1)) N) :
    WithLp.ofLp (ReaderLA.laughlinProj N ψ) = ReaderLB.PL (3 * (N - 1)) N (WithLp.ofLp ψ) := by
  have hL : ReaderLB.laughlin (3 * (N - 1)) N = WithLp.ofLp (ReaderLA.laughlinVec N) := by
    rw [B_laughlin_eq, A_laughlinVec_eq]
  unfold ReaderLA.laughlinProj ReaderLB.PL
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_singleton, WithLp.ofLp_smul, hL,
    ← inner_eq_ip, ← inner_eq_ip, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem A_ip_gap (N : ℕ) (ψ : ReaderLA.TensorSp (3 * (N - 1)) N) :
    inner ℂ ψ (((1 / 25 : ℂ) • (LinearMap.id - ReaderLA.laughlinProj N) :
      ReaderLA.TensorSp (3 * (N - 1)) N →ₗ[ℂ] ReaderLA.TensorSp (3 * (N - 1)) N) ψ) =
      (((1 / 25 : ℝ) * OAI.Laughlin.distanceToLaughlinSq (WithLp.ofLp ψ) : ℝ) : ℂ) := by
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.id_apply, inner_smul_right,
    inner_eq_ip, WithLp.ofLp_sub, A_laughlinProj_eq, B_ip_sub_PL_complex, dist_eq, B_laughlin_eq]
  push_cast
  ring

theorem A_quad (N : ℕ) (hN : 2 ≤ N) (ψ : ReaderLA.TensorSp (3 * (N - 1)) N) :
    inner ℂ ψ (ReaderLA.HNQ (3 * (N - 1)) N ψ) = (OAI.Laughlin.energy (WithLp.ofLp ψ) : ℂ) ∧
      inner ℂ ψ (((1 / 25 : ℂ) • (LinearMap.id - ReaderLA.laughlinProj N) :
      ReaderLA.TensorSp (3 * (N - 1)) N →ₗ[ℂ] ReaderLA.TensorSp (3 * (N - 1)) N) ψ) =
        (((1 / 25 : ℝ) * OAI.Laughlin.distanceToLaughlinSq (WithLp.ofLp ψ) : ℝ) : ℂ) :=
  ⟨A_ip_HNQ (by omega) ψ, A_ip_gap N ψ⟩

end ReaderA

open scoped ComplexOrder in
theorem A_main_mp : (type_of% @OAI.LaughlinGap.thm_main) → (type_of% @ReaderLA.reading_thm_main) := by
  intro h
  obtain ⟨N₀, h2, hN₀⟩ := h
  refine ⟨N₀, h2, fun N hN ψ hψ => ?_⟩
  obtain ⟨e1, e2⟩ := A_quad N (by omega) ψ
  rw [e1, e2, Complex.real_le_real]
  exact hN₀ N hN (WithLp.ofLp ψ) ((B_antisymm_iff _).1 hψ)

open scoped ComplexOrder in
theorem A_main_mpr : (type_of% @ReaderLA.reading_thm_main) → (type_of% @OAI.LaughlinGap.thm_main) := by
  intro h
  obtain ⟨N₀, h2, hN₀⟩ := h
  refine ⟨N₀, h2, fun N hN ψ hψ => ?_⟩
  have hmem : (WithLp.toLp 2 ψ : ReaderLA.TensorSp (3 * (N - 1)) N) ∈ ReaderLA.Alt (3 * (N - 1)) N :=
    (B_antisymm_iff ψ).2 hψ
  have := hN₀ N hN _ hmem
  obtain ⟨e1, e2⟩ := A_quad N (by omega) (WithLp.toLp 2 ψ)
  rw [e1, e2, Complex.real_le_real] at this
  exact this

theorem A_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLA.reading_thm_main) :=
  ⟨A_main_mp, A_main_mpr⟩

end TargetO.LaughlinGapAB

#print axioms TargetO.LaughlinGapAB.B_main
#print axioms TargetO.LaughlinGapAB.A_main
