import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace

/-!
# Reader A's height against the frozen one; points of height one (run 2026-12-16T1827Z, row O175, claim 5)

Reader A's `height K x` (product over infinite places with `mult` and over `HeightOneSpectrum (𝓞 K)` with
`adicAbv`, to the power `1/[K:ℚ]`) is `exp` of the frozen `logHeight` (`height_eq_exp`), is at least one
(`one_le_height`), and the nonzero points of height at most one lie in finitely many proper subspaces
(`height_one_finite`; Northcott for `mulHeight₁`, Mathlib `finite_setOfPred_mulHeight₁_le`). The last is
needed because reader A's subspace inequality is `≤ H^{-n-ε}` where the frozen one is `< H^{-n-ε}`.
-/

namespace TargetO.CurveHeightA

open NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (logHeight)

variable {K : Type} [Field K] [NumberField K]


lemma iSup_rpow {n : ℕ} [NeZero n] (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) {r : ℝ} (hr : 0 ≤ r) :
    (⨆ j, f j ^ r) = (⨆ j, f j) ^ r := by
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := f)
  apply le_antisymm
  · exact ciSup_le fun j => Real.rpow_le_rpow (hf j) (le_ciSup (Set.finite_range f).bddAbove j) hr
  · rw [← hj0]
    exact le_ciSup (f := fun j => f j ^ r) (Set.finite_range _).bddAbove j0

open OAI.NumberTheory.Transcendence.CurvePeriods (FinitePrime localDegree finiteAbs)

lemma localDegree_pos (v : FinitePrime K) : 0 < localDegree v := by
  unfold localDegree
  exact Nat.mul_pos (Ideal.ramificationIdx_pos ..) (Ideal.inertiaDeg_pos ..)

lemma finsum_sum_elim {α β : Type*} (f : α → ℝ) (g : β → ℝ) (hf : (Function.support f).Finite)
    (hg : (Function.support g).Finite) :
    ∑ᶠ v : α ⊕ β, Sum.elim f g v = ∑ᶠ a, f a + ∑ᶠ b, g b := by
  classical
  rw [finsum_eq_sum _ hf, finsum_eq_sum _ hg,
    finsum_eq_sum_of_support_subset (s := hf.toFinset.disjSum hg.toFinset)]
  · rw [Finset.sum_disjSum]
    rfl
  · intro v hv
    cases v <;> simpa using hv

lemma sup_mulSupport_finite {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    (Function.mulSupport fun w : FinitePlace K => ⨆ i, w (x i)).Finite := by
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have : NeZero n := ⟨fun h => by subst h; exact Fin.elim0 i0⟩
  refine Set.Finite.subset (Set.Finite.biUnion (s := {i | x i ≠ 0}) (Set.toFinite _)
    fun i hi => FinitePlace.hasFiniteMulSupport (K := K) hi) ?_
  intro w hw
  by_contra hc
  simp only [Set.mem_iUnion, Function.mem_mulSupport, Set.mem_setOf_eq, not_exists,
    not_not] at hc
  apply hw
  apply le_antisymm
  · refine ciSup_le fun i => ?_
    by_cases hi : x i = 0
    · rw [hi, map_zero]
      exact zero_le_one
    · exact (hc i hi).le
  · rw [← hc i0 hi0]
    exact le_ciSup (f := fun i => w (x i)) (Set.finite_range _).bddAbove i0

/-- Reader A's product (before the `1/[K:ℚ]` power) is Mathlib's `mulHeight`. -/
lemma inner_eq_mulHeight {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    (∏ w : InfinitePlace K, (⨆ i, w (x i)) ^ (w.mult : ℝ)) *
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ⨆ i, NumberField.HeightOneSpectrum.adicAbv K v (x i) =
      Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  congr 1
  · simp_rw [Real.rpow_natCast]
  · rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    refine finprod_congr fun v => ?_
    simp only [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding]

lemma height_eq_rpow {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ReaderCurveA.height K x = Height.mulHeight x ^ ((1 : ℝ) / (Module.finrank ℚ K : ℝ)) := by
  unfold ReaderCurveA.height
  rw [inner_eq_mulHeight x hx]

lemma logHeight_eq {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    logHeight x = 1 / (Module.finrank ℚ K : ℝ) * Real.log (Height.mulHeight x) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
  have hinf : ∀ v : InfinitePlace K, 0 < ⨆ i, v (x i) := fun v =>
    lt_of_lt_of_le (v.pos_iff.mpr hi0) (le_ciSup (f := fun i => v (x i))
      (Set.finite_range _).bddAbove i0)
  have hfp : ∀ w : FinitePlace K, 0 < ⨆ i, w (x i) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr hi0) (le_ciSup (f := fun i => w (x i))
      (Set.finite_range _).bddAbove i0)
  have hms := sup_mulSupport_finite x hx
  have hfprod : 0 < ∏ᶠ w : FinitePlace K, ⨆ i, w (x i) := by
    rw [finprod_eq_prod _ hms]
    exact Finset.prod_pos fun w _ => hfp w
  let Lg : FinitePlace K → ℝ := fun w => Real.log (⨆ i, w (x i))
  have hLg : (Function.support Lg).Finite := by
    refine hms.subset fun w hw => ?_
    intro h1
    apply hw
    simp only [Lg, h1, Real.log_one]
  have hG : ∀ v : FinitePrime K, (localDegree v : ℝ) / Module.finrank ℚ K *
      Real.log (⨆ i, finiteAbs v (x i)) =
      1 / Module.finrank ℚ K * Lg (FinitePlace.equivHeightOneSpectrum.symm v) := by
    intro v
    have hf : (0 : ℝ) < localDegree v := by exact_mod_cast localDegree_pos v
    have h2 : (⨆ i, finiteAbs v (x i)) =
        (⨆ i, (FinitePlace.equivHeightOneSpectrum.symm v) (x i)) ^ (localDegree v : ℝ)⁻¹ := by
      unfold finiteAbs
      have : NeZero n := ⟨fun h => by subst h; exact Fin.elim0 i0⟩
      exact iSup_rpow _ (fun _ => (FinitePlace.equivHeightOneSpectrum.symm v).val.nonneg _)
        (inv_nonneg.mpr hf.le)
    rw [h2, Real.log_rpow (hfp _)]
    simp only [Lg]
    field_simp
  unfold logHeight
  rw [finsum_sum_elim _ _ (Set.toFinite _)]
  · rw [finsum_congr hG, ← mul_finsum,
      finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm (f := Lg),
      finsum_eq_sum_of_fintype]
    rw [NumberField.mulHeight_eq hx,
      Real.log_mul (Finset.prod_pos fun v _ => pow_pos (hinf v) _).ne' hfprod.ne',
      Real.log_prod (fun v _ => (pow_pos (hinf v) _).ne'),
      Real.log_finprod hfp, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Real.log_pow]
    show (v.mult : ℝ) / Module.finrank ℚ K * Real.log (⨆ i, v (x i)) =
      1 / Module.finrank ℚ K * ((v.mult : ℝ) * Real.log (⨆ i, v (x i)))
    ring
  · have : (Function.support fun v : FinitePrime K => (localDegree v : ℝ) /
        Module.finrank ℚ K * Real.log (⨆ i, finiteAbs v (x i))) ⊆
        FinitePlace.equivHeightOneSpectrum.symm ⁻¹' Function.support Lg := by
      intro v hv
      rw [Function.mem_support, hG] at hv
      exact right_ne_zero_of_mul hv
    exact (hLg.preimage
      (FinitePlace.equivHeightOneSpectrum.symm.injective.injOn)).subset this

theorem height_eq_exp {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) :
    ReaderCurveA.height K x = Real.exp (logHeight x) := by
  have hM : 0 < Height.mulHeight x := lt_of_lt_of_le one_pos (Height.one_le_mulHeight x)
  rw [height_eq_rpow x hx, logHeight_eq x hx, Real.rpow_def_of_pos hM, mul_comm]

theorem one_le_height {n : ℕ} (x : Fin n → K) (hx : x ≠ 0) : 1 ≤ ReaderCurveA.height K x := by
  rw [height_eq_rpow x hx]
  exact Real.one_le_rpow (Height.one_le_mulHeight x) (by positivity)

theorem height_one_finite (n : ℕ) (hn : 2 ≤ n) :
    ∃ T₀ : Finset (Submodule K (Fin n → K)), (∀ t ∈ T₀, t ≠ ⊤) ∧
      ∀ x : Fin n → K, x ≠ 0 → ReaderCurveA.height K x ≤ 1 → ∃ t ∈ T₀, x ∈ t := by
  classical
  have hF : {z : K | Height.mulHeight₁ z ≤ 1}.Finite := NumberField.finite_setOfPred_mulHeight₁_le K 1
  have hY : (Set.univ.pi fun _ : Fin n => {z : K | Height.mulHeight₁ z ≤ 1}).Finite :=
    Set.Finite.pi fun _ => hF
  refine ⟨hY.toFinset.image fun y => K ∙ y, ?_, ?_⟩
  · intro t ht
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp ht
    intro h
    have h1 := finrank_span_le_card (R := K) ({y} : Set (Fin n → K))
    rw [h, finrank_top, Module.finrank_fin_fun] at h1
    simp at h1
    omega
  · intro x hx hH
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
    have hD : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) := by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      positivity
    have hM : Height.mulHeight x ≤ 1 := by
      by_contra hc
      rw [height_eq_rpow x hx] at hH
      exact absurd hH (not_le.mpr (Real.one_lt_rpow (not_le.mp hc) hD))
    set y : Fin n → K := (x i)⁻¹ • x with hy
    have hyi : y i = 1 := by simp [hy, hi]
    have hMy : Height.mulHeight y ≤ 1 := by
      rw [hy, Height.mulHeight_smul_eq_mulHeight x (inv_ne_zero hi)]
      exact hM
    have hyY : y ∈ hY.toFinset := by
      rw [Set.Finite.mem_toFinset]
      intro j _
      show Height.mulHeight₁ (y j) ≤ 1
      rw [Height.mulHeight₁_eq_mulHeight]
      have : (![y j, 1] : Fin 2 → K) = y ∘ ![j, i] := by
        funext k
        fin_cases k <;> simp [hyi]
      rw [this]
      exact (Height.mulHeight_comp_le _ y).trans hMy
    refine ⟨K ∙ y, Finset.mem_image.mpr ⟨y, hyY, rfl⟩, ?_⟩
    rw [Submodule.mem_span_singleton]
    exact ⟨x i, by simp [hy, smul_smul, hi]⟩

end TargetO.CurveHeightA

#print axioms TargetO.CurveHeightA.height_eq_exp
#print axioms TargetO.CurveHeightA.one_le_height
#print axioms TargetO.CurveHeightA.height_one_finite
