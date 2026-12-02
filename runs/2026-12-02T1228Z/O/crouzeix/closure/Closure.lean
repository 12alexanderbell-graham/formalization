import Readings.crouzeix
import ComparatorChallenges.DirectCrouzeix
import ComparatorChallenges.CompleteCrouzeix
import ComparatorChallenges.CrouzeixHilbert
import ComparatorChallenges.HilbertCrouzeix

/-!
# Closure of the crouzeix family (target O)

Frozen statements used: `OAI.DirectCrouzeix.complete_crouzeix` (the matrix inequality),
`OAI.DirectCrouzeix.uniform_sharpness` (no smaller universal constant), and
`OAI.HilbertCrouzeix.numericalClosure_geometry` (the closure of the numerical range is compact,
convex and contains the spectrum). `OAI.CompleteCrouzeix.main` states the same matrix facts with
definitions that are definitionally the same as the direct ones (proved below).
`StructuralCrouzeix` cannot be imported together with `CompleteCrouzeix` (both declare
`OAI.CompleteCrouzeix.numericalRange`) and is not needed.

Links in plain words:
* the readers' matrix numerical range (unit vectors written with dot products) is the frozen one
  (unit vectors of Euclidean space and the inner product);
* the readers' coefficient sequences indexed by naturals, summed up to the degree, give the frozen
  polynomial and its Kronecker evaluation with the base factor first;
* the readers' operator norm of a matrix is the frozen scoped operator norm by definition;
* the numerical range of a matrix is compact and nonempty for positive size, so the frozen
  supremum is a maximum, attained at some point;
* frozen sharpness says every universal constant is at least two, which gives, for every
  constant below two, one instance strictly violating it;
* the numerical range of a matrix is the frozen Hilbert numerical range of its Euclidean
  operator, which is closed, so the Hilbert geometry statement gives compactness, convexity and
  the spectrum inclusion for matrices; the spectrum is carried over by the star algebra
  equivalence between matrices and operators;
* on a nonzero Hilbert space the least upper bound over the numerical range and the maximum
  over its closure agree (continuity and compactness of the closure);
* a polynomial without zeros on the closure has an invertible operator value (spectral mapping).
-/

open scoped Matrix Matrix.Norms.L2Operator

namespace TargetO.Crouzeix

universe u

variable {n : ℕ}

/-! ## Matrix bridges -/

lemma star_dot_self (u : EuclideanSpace ℂ (Fin n)) :
    star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = ((‖u‖ : ℂ)) ^ 2 := by
  rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u

lemma norm_eq_one_iff (u : EuclideanSpace ℂ (Fin n)) :
    ‖u‖ = 1 ↔ star (WithLp.ofLp u) ⬝ᵥ WithLp.ofLp u = 1 := by
  rw [star_dot_self]
  constructor
  · intro h; simp [h]
  · intro h
    have h2 : ‖u‖ ^ 2 = 1 := by exact_mod_cast h
    have := norm_nonneg u
    nlinarith

lemma inner_eq_dot (A : Matrix (Fin n) (Fin n) ℂ) (u : EuclideanSpace ℂ (Fin n)) :
    inner ℂ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u) =
      star (WithLp.ofLp u) ⬝ᵥ (A *ᵥ WithLp.ofLp u) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

/-- The readers' matrix numerical range is the frozen one. -/
lemma numRange_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    {z | ∃ u : Fin n → ℂ, star u ⬝ᵥ u = 1 ∧ z = star u ⬝ᵥ (A *ᵥ u)} =
      OAI.DirectCrouzeix.numericalRange A := by
  ext z
  simp only [OAI.DirectCrouzeix.numericalRange, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨WithLp.toLp 2 u, (norm_eq_one_iff _).2 hu, ?_⟩
    rw [inner_eq_dot]
  · rintro ⟨u, hu, rfl⟩
    exact ⟨WithLp.ofLp u, (norm_eq_one_iff u).1 hu, inner_eq_dot A u⟩

lemma numRangeA_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ReaderA.numRange A = OAI.DirectCrouzeix.numericalRange A := numRange_eq A

lemma numRangeB_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ReaderB.numRange A = OAI.DirectCrouzeix.numericalRange A := numRange_eq A

lemma numRangeC_eq (A : Matrix (Fin n) (Fin n) ℂ) :
    ReaderC.numRangeMat A = OAI.DirectCrouzeix.numericalRange A := by
  rw [← numRange_eq]
  ext z
  simp only [ReaderC.numRangeMat, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, h.symm⟩
  · rintro ⟨u, hu, h⟩; exact ⟨u, hu, h.symm⟩

lemma numericalRange_eq_image (A : Matrix (Fin n) (Fin n) ℂ) :
    OAI.DirectCrouzeix.numericalRange A =
      (fun u => inner ℂ u (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A u)) ''
        Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
  ext z
  simp [OAI.DirectCrouzeix.numericalRange, mem_sphere_zero_iff_norm]

lemma isCompact_numericalRange (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (OAI.DirectCrouzeix.numericalRange A) := by
  rw [numericalRange_eq_image]
  exact (isCompact_sphere _ _).image (by fun_prop)

lemma numericalRange_nonempty (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ) :
    (OAI.DirectCrouzeix.numericalRange A).Nonempty := by
  refine ⟨_, EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ), by simp, rfl⟩

lemma continuous_polyNorm {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    Continuous fun z => ‖OAI.DirectCrouzeix.polynomialValue B z‖ := by
  unfold OAI.DirectCrouzeix.polynomialValue
  fun_prop

/-- The frozen supremum over the numerical range is attained. -/
lemma exists_max {n m d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ∃ z₀ ∈ OAI.DirectCrouzeix.numericalRange A,
      (∀ z ∈ OAI.DirectCrouzeix.numericalRange A,
        ‖OAI.DirectCrouzeix.polynomialValue B z‖ ≤ ‖OAI.DirectCrouzeix.polynomialValue B z₀‖) ∧
      OAI.DirectCrouzeix.rangeMaximum A B = ‖OAI.DirectCrouzeix.polynomialValue B z₀‖ := by
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_numericalRange A).exists_isMaxOn
    (numericalRange_nonempty hn A) (continuous_polyNorm B).continuousOn
  refine ⟨z₀, hz₀, fun z hz => hmax hz, ?_⟩
  apply IsGreatest.csSup_eq
  refine ⟨⟨z₀, hz₀, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hmax hz

lemma le_rangeMaximum {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) {z : ℂ}
    (hz : z ∈ OAI.DirectCrouzeix.numericalRange A) :
    ‖OAI.DirectCrouzeix.polynomialValue B z‖ ≤ OAI.DirectCrouzeix.rangeMaximum A B :=
  le_csSup (((isCompact_numericalRange A).image (continuous_polyNorm B)).bddAbove)
    ⟨z, hz, rfl⟩

lemma opNormA {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    ReaderA.opNorm M = ‖M‖ := rfl

/-- Natural-indexed coefficients, restricted to the first `d + 1`. -/
def restr {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) :
    Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ := fun k => B k

/-- Finite coefficients extended by zero to all naturals. -/
def extd {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    ℕ → Matrix (Fin m) (Fin m) ℂ := fun k => if h : k < d + 1 then B ⟨k, h⟩ else 0

lemma restr_extd {m d : ℕ} (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) :
    restr d (extd B) = B := by
  funext k; simp [restr, extd, k.isLt]

lemma polyVal_eq {m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ) (z : ℂ) :
    ∑ k ∈ Finset.range (d + 1), z ^ k • B k =
      OAI.DirectCrouzeix.polynomialValue (restr d B) z := by
  rw [Finset.sum_range]; rfl

lemma polyEval_eq {n m : ℕ} (d : ℕ) (B : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    ∑ k ∈ Finset.range (d + 1), Matrix.kronecker (A ^ k) (B k) =
      OAI.DirectCrouzeix.tensorEvaluation A (restr d B) := by
  rw [Finset.sum_range]; rfl

/-- The frozen sharpness, unpacked: an instance strictly violating a constant below two. -/
lemma violation (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) {c : ℝ} (hc : c < 2) :
    ∃ (n m d : ℕ), 0 < n ∧ 0 < m ∧ ∃ (A : Matrix (Fin n) (Fin n) ℂ)
      (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ),
      c * OAI.DirectCrouzeix.rangeMaximum A B < ‖OAI.DirectCrouzeix.tensorEvaluation A B‖ := by
  by_contra h
  push_neg at h
  have := hS c (fun n m d hn hm A B => h n m d hn hm A B)
  linarith

lemma iSup_eq_of_max {S : Set ℂ} {f : ℂ → ℝ} {z₀ : ℂ} (hz₀ : z₀ ∈ S)
    (h : ∀ z ∈ S, f z ≤ f z₀) :
    (⨆ z ∈ S, ENNReal.ofReal (f z)) = ENNReal.ofReal (f z₀) :=
  le_antisymm (iSup₂_le fun z hz => ENNReal.ofReal_le_ofReal (h z hz))
    (le_iSup₂_of_le z₀ hz₀ le_rfl)

/-! ## Reader A, matrices -/

theorem closure_A_direct_main (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderA.reading_direct_main := by
  intro n m hn hm A d B
  obtain ⟨z₀, hz₀, hmax, hR⟩ := exists_max hn A (restr d B)
  refine ⟨z₀, (numRangeA_eq A).symm ▸ hz₀, ?_, ?_⟩
  · intro z hz
    rw [numRangeA_eq] at hz
    have := hmax z hz
    simpa only [opNormA, ReaderA.polyVal, polyVal_eq] using this
  · have := hF n m d hn hm A (restr d B)
    rw [hR] at this
    simpa only [opNormA, ReaderA.polyVal, ReaderA.polyEvalMat, polyVal_eq,
      polyEval_eq] using this

theorem closure_A_cor_polynomial_ineq (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderA.reading_cor_polynomial_ineq :=
  closure_A_direct_main hF

theorem closure_A_direct_resolves (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderA.reading_direct_resolves :=
  fun n m hn hm A d B => closure_A_direct_main hF n m hn hm A d B

theorem closure_A_direct_optimal (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderA.reading_direct_optimal := by
  intro c hc
  obtain ⟨n, m, d, hn, hm, A, B, hv⟩ := violation hS (c := max c 0) (max_lt hc (by norm_num))
  refine ⟨n, m, hn, hm, A, d, extd B, fun z hz => ?_⟩
  rw [numRangeA_eq] at hz
  have h1 := le_rangeMaximum A B hz
  simp only [opNormA, ReaderA.polyVal, ReaderA.polyEvalMat, polyVal_eq, polyEval_eq,
    restr_extd]
  change c * ‖OAI.DirectCrouzeix.polynomialValue B z‖ < ‖OAI.DirectCrouzeix.tensorEvaluation A B‖
  have h0 := norm_nonneg (OAI.DirectCrouzeix.polynomialValue B z)
  have hc0 : c * ‖OAI.DirectCrouzeix.polynomialValue B z‖ ≤
      max c 0 * ‖OAI.DirectCrouzeix.polynomialValue B z‖ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) h0
  have hc1 : max c 0 * ‖OAI.DirectCrouzeix.polynomialValue B z‖ ≤
      max c 0 * OAI.DirectCrouzeix.rangeMaximum A B :=
    mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  linarith

theorem closure_A_cor_polynomial_optimal
    (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderA.reading_cor_polynomial_optimal :=
  closure_A_direct_optimal hS

/-! ## Reader B, matrices -/

lemma maxValue_iff {n m d : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ) (M : ℝ) :
    ReaderB.MaxValue (ReaderB.numRange A) (fun z => ReaderB.opn (ReaderB.polyAt B z)) M ↔
      M = OAI.DirectCrouzeix.rangeMaximum A B := by
  obtain ⟨z₀, hz₀, hmax, hR⟩ := exists_max hn A B
  rw [numRangeB_eq]
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hle⟩
    rw [hR]
    exact le_antisymm (hmax z hz) (hle z₀ hz₀)
  · rintro rfl
    rw [hR]
    exact ⟨⟨z₀, hz₀, rfl⟩, hmax⟩

theorem closure_B_direct_main (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderB.reading_direct_main := by
  intro n m hn hm A d B M hM
  rw [maxValue_iff hn] at hM
  subst hM
  exact hF n m d hn hm A B

theorem closure_B_direct_abstract_first (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderB.reading_direct_abstract_first :=
  fun n m hn hm A d B M hM => closure_B_direct_main hF n m hn hm A d B M hM

theorem closure_B_direct_abstract_second
    (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderB.reading_direct_abstract_second :=
  ⟨closure_B_direct_abstract_first hF,
    fun n m hn hm A d B M _ hM => closure_B_direct_main hF n m hn hm A d B M hM⟩

theorem closure_B_complete_matrix_cor_first
    (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderB.reading_complete_matrix_cor_first :=
  closure_B_direct_main hF

theorem closure_B_complete_matrix_cor_independent
    (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderB.reading_complete_matrix_cor_independent :=
  ⟨2, rfl, closure_B_direct_abstract_first hF⟩

theorem closure_B_direct_sharp (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderB.reading_direct_sharp := by
  intro c hc
  obtain ⟨n, m, d, hn, hm, A, B, hv⟩ := violation hS hc
  exact ⟨n, m, hn, hm, A, d, B, _, (maxValue_iff hn A B _).2 rfl, hv⟩

theorem closure_B_complete_matrix_cor_sharp
    (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderB.reading_complete_matrix_cor_sharp :=
  closure_B_direct_sharp hS

/-- Unconditional: the maximum over the matrix numerical range exists. -/
theorem closure_B_matrix_max_exists : type_of% @ReaderB.reading_matrix_max_exists := by
  intro n m d hn A B
  exact ⟨_, (maxValue_iff hn A B _).2 rfl⟩

/-! ## Reader C, matrices -/

theorem closure_C_direct_eq_main (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderC.reading_direct_eq_main := by
  intro n m d hn hm A B
  obtain ⟨z₀, hz₀, hmax, hR⟩ := exists_max hn A (restr d B)
  have h := hF n m d hn hm A (restr d B)
  rw [hR] at h
  have hS : (⨆ z ∈ ReaderC.numRangeMat A, ENNReal.ofReal ‖ReaderC.matPolyEval d B z‖) =
      ENNReal.ofReal ‖OAI.DirectCrouzeix.polynomialValue (restr d B) z₀‖ := by
    rw [numRangeC_eq]
    simp only [ReaderC.matPolyEval, polyVal_eq]
    exact iSup_eq_of_max hz₀ hmax
  rw [hS]
  simp only [ReaderC.kronPolyMat, polyEval_eq]
  calc ENNReal.ofReal ‖OAI.DirectCrouzeix.tensorEvaluation A (restr d B)‖
      ≤ ENNReal.ofReal (2 * ‖OAI.DirectCrouzeix.polynomialValue (restr d B) z₀‖) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal ‖OAI.DirectCrouzeix.polynomialValue (restr d B) z₀‖ := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp

theorem closure_C_complete_cor_polynomial_ineq
    (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderC.reading_complete_cor_polynomial_ineq :=
  closure_C_direct_eq_main hF

theorem closure_C_direct_abstract_1 (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderC.reading_direct_abstract_1 :=
  closure_C_direct_eq_main hF

theorem closure_C_direct_abstract_2 (hF : type_of% @OAI.DirectCrouzeix.complete_crouzeix) :
    type_of% @ReaderC.reading_direct_abstract_2 :=
  fun n m d hn hm A B => closure_C_direct_eq_main hF n m d hn hm A B

theorem closure_C_direct_two_sharp (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderC.reading_direct_two_sharp := by
  intro c hc0 hc
  obtain ⟨n, m, d, hn, hm, A, B, hv⟩ := violation hS hc
  obtain ⟨z₀, hz₀, hmax, hR⟩ := exists_max hn A B
  refine ⟨n, m, d, A, extd B, hn, hm, ?_⟩
  have hS' : (⨆ z ∈ ReaderC.numRangeMat A, ENNReal.ofReal ‖ReaderC.matPolyEval d (extd B) z‖) =
      ENNReal.ofReal ‖OAI.DirectCrouzeix.polynomialValue B z₀‖ := by
    rw [numRangeC_eq]
    simp only [ReaderC.matPolyEval, polyVal_eq, restr_extd]
    exact iSup_eq_of_max hz₀ hmax
  rw [hS']
  simp only [ReaderC.kronPolyMat, polyEval_eq, restr_extd]
  rw [hR] at hv
  rw [← ENNReal.ofReal_mul hc0]
  exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt
    (mul_nonneg hc0 (norm_nonneg _)) hv)).2 hv

theorem closure_C_complete_cor_polynomial_sharp
    (hS : type_of% @OAI.DirectCrouzeix.uniform_sharpness) :
    type_of% @ReaderC.reading_complete_cor_polynomial_sharp :=
  closure_C_direct_two_sharp hS

/-! ## The two matrix challenges agree -/

theorem complete_universalBound_iff (c : ℝ) :
    OAI.CompleteCrouzeix.UniversalBound c ↔ OAI.DirectCrouzeix.UniversalBound c := Iff.rfl

/-! ## Matrix geometry through the Hilbert geometry statement -/

lemma matrix_geometry (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0})
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    IsCompact (OAI.DirectCrouzeix.numericalRange A) ∧
      Convex ℝ (OAI.DirectCrouzeix.numericalRange A) ∧
      spectrum ℂ A ⊆ OAI.DirectCrouzeix.numericalRange A := by
  have h := hG (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
  have hcl : OAI.HilbertCrouzeix.numericalClosure (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A)
      = OAI.DirectCrouzeix.numericalRange A :=
    (isCompact_numericalRange A).isClosed.closure_eq
  rw [hcl] at h
  refine ⟨h.1, h.2.1, ?_⟩
  have hs := AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) A
  rw [← hs]
  exact h.2.2

theorem closure_B_numRange_matrix
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderB.reading_numRange_matrix := by
  intro n A
  rw [numRangeB_eq]
  exact matrix_geometry hG A

theorem closure_C_numRangeMat_compact :
    type_of% @ReaderC.reading_numRangeMat_compact := by
  intro n A
  rw [numRangeC_eq]
  exact isCompact_numericalRange A

theorem closure_C_numRangeMat_convex
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderC.reading_numRangeMat_convex := by
  intro n A
  rw [numRangeC_eq]
  exact (matrix_geometry hG A).2.1

theorem closure_C_numRangeMat_contains_spectrum
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderC.reading_numRangeMat_contains_spectrum := by
  intro n A
  rw [numRangeC_eq]
  exact (matrix_geometry hG A).2.2

/-! ## Hilbert space: geometry, zero space, invertible denominators, sup versus max -/

section Hilbert

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

lemma numRangeOpA_eq (A : H →L[ℂ] H) :
    ReaderA.numRangeOp A = OAI.HilbertCrouzeix.numericalRange A := by
  ext z
  simp only [ReaderA.numRangeOp, OAI.HilbertCrouzeix.numericalRange, Set.mem_setOf_eq]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

lemma numRangeH_eq (A : H →L[ℂ] H) :
    ReaderB.numRangeH A = OAI.HilbertCrouzeix.numericalRange A := by
  ext z
  simp only [ReaderB.numRangeH, OAI.HilbertCrouzeix.numericalRange, Set.mem_setOf_eq]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

lemma numericalRange_nonempty_H [Nontrivial H] (A : H →L[ℂ] H) :
    (OAI.HilbertCrouzeix.numericalRange A).Nonempty := by
  obtain ⟨x, hx⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  exact ⟨_, x, hx, rfl⟩

lemma ub_closure {S : Set ℂ} {f : ℂ → ℝ} (hf : Continuous f) :
    upperBounds (f '' closure S) = upperBounds (f '' S) := by
  apply Set.Subset.antisymm
  · exact upperBounds_mono_set (Set.image_mono subset_closure)
  · intro b hb
    rintro _ ⟨z, hz, rfl⟩
    exact closure_minimal (fun w hw => hb ⟨w, hw, rfl⟩) (isClosed_Iic.preimage hf) hz

lemma isLUB_iff_maxValue {S : Set ℂ} {f : ℂ → ℝ} (hf : Continuous f)
    (hK : IsCompact (closure S)) (hne : S.Nonempty) (s : ℝ) :
    IsLUB (f '' S) s ↔ ReaderB.MaxValue (closure S) f s := by
  have e : IsLUB (f '' S) s ↔ IsLUB (f '' closure S) s := by
    unfold IsLUB; rw [ub_closure hf]
  rw [e]
  constructor
  · intro h
    obtain ⟨z, hz, hzs⟩ := h.mem_of_isClosed (hne.closure.image f) (hK.image hf).isClosed
    exact ⟨⟨z, hz, hzs⟩, fun w hw => h.1 ⟨w, hw, rfl⟩⟩
  · rintro ⟨⟨z, hz, hzs⟩, hle⟩
    refine IsGreatest.isLUB ⟨⟨z, hz, hzs⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hle w hw

end Hilbert

theorem closure_A_hilbert_K
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{u}) :
    type_of% @ReaderA.reading_hilbert_K.{u} := by
  intro H _ _ _ _ A
  rw [numRangeOpA_eq]
  exact hG A

theorem closure_B_hilbert_K
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{u}) :
    type_of% @ReaderB.reading_hilbert_K.{u} := by
  intro H _ _ _ _ A
  rw [numRangeH_eq]
  exact hG A

theorem closure_C_hilb_K_compact
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderC.reading_hilb_K_compact := by
  intro H _ _ _ _ A
  exact (hG A).1

theorem closure_C_hilb_K_convex
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderC.reading_hilb_K_convex := by
  intro H _ _ _ _ A
  exact (hG A).2.1

theorem closure_C_hilb_K_contains_spectrum
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{0}) :
    type_of% @ReaderC.reading_hilb_K_contains_spectrum := by
  intro H _ _ _ _ A
  exact (hG A).2.2

/-- Unconditional: on the zero space every evaluation vanishes. -/
theorem closure_A_hilbert_zero : type_of% @ReaderA.reading_hilbert_zero.{u} := by
  intro H _ _ _ _ A m d B
  apply ContinuousLinearMap.ext
  intro x
  apply PiLp.ext
  intro i
  exact Subsingleton.elim _ _

/-- Unconditional: the zero space has empty numerical range and zero evaluations. -/
theorem closure_B_hilbert_trivial_space : type_of% @ReaderB.reading_hilbert_trivial_space.{u} := by
  intro H _ _ _ _ A m d B
  refine ⟨?_, fun x => PiLp.ext fun i => Subsingleton.elim _ _⟩
  ext z
  simp only [ReaderB.numRangeH, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨x, hx, -⟩
  rw [Subsingleton.elim x 0, norm_zero] at hx
  exact zero_ne_one hx

theorem closure_B_hilbert_sup_eq_max
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{u}) :
    type_of% @ReaderB.reading_hilbert_sup_eq_max.{u} := by
  intro H _ _ _ _ A m d B s
  have hc : Continuous fun z => ReaderB.opn (ReaderB.polyAt B z) := by
    change Continuous fun z => ‖ReaderB.polyAt B z‖
    unfold ReaderB.polyAt
    fun_prop
  rw [numRangeH_eq]
  exact isLUB_iff_maxValue hc (hG A).1 (numericalRange_nonempty_H A) s

theorem closure_B_rational_denominators_units
    (hG : type_of% @OAI.HilbertCrouzeix.numericalClosure_geometry.{u}) :
    type_of% @ReaderB.reading_rational_denominators_units.{u} := by
  intro H _ _ _ _ A m q hq i j
  have hspec : spectrum ℂ A ⊆ closure (ReaderB.numRangeH A) := by
    rw [numRangeH_eq]; exact (hG A).2.2
  rw [← spectrum.zero_notMem_iff ℂ, spectrum.map_polynomial_aeval]
  rintro ⟨z, hz, hz0⟩
  exact hq i j z (hspec hz) hz0

/-- Unconditional: the supremum over the numerical range equals the supremum over its closure. -/
theorem closure_C_hilb_sup_W_eq_sup_K : type_of% @ReaderC.reading_hilb_sup_W_eq_sup_K := by
  intro H _ _ _ _ m d A B
  have hc : Continuous fun z => ENNReal.ofReal ‖ReaderC.matPolyEval d B z‖ :=
    ENNReal.continuous_ofReal.comp
      (by unfold ReaderC.matPolyEval; fun_prop : Continuous fun z => ‖ReaderC.matPolyEval d B z‖)
  apply le_antisymm
  · exact iSup₂_mono' fun z hz => ⟨z, subset_closure hz, le_rfl⟩
  · apply iSup₂_le
    intro z hz
    exact closure_minimal
      (fun w hw => le_iSup₂ (f := fun z (_ : z ∈ ReaderC.hilbNumRange A) =>
        ENNReal.ofReal ‖ReaderC.matPolyEval d B z‖) w hw)
      (isClosed_Iic.preimage hc) hz

end TargetO.Crouzeix

/-! ## Axioms -/

#print axioms TargetO.Crouzeix.closure_A_direct_main
#print axioms TargetO.Crouzeix.closure_A_cor_polynomial_ineq
#print axioms TargetO.Crouzeix.closure_A_direct_resolves
#print axioms TargetO.Crouzeix.closure_A_direct_optimal
#print axioms TargetO.Crouzeix.closure_A_cor_polynomial_optimal
#print axioms TargetO.Crouzeix.closure_A_hilbert_K
#print axioms TargetO.Crouzeix.closure_A_hilbert_zero
#print axioms TargetO.Crouzeix.closure_B_direct_main
#print axioms TargetO.Crouzeix.closure_B_direct_abstract_first
#print axioms TargetO.Crouzeix.closure_B_direct_abstract_second
#print axioms TargetO.Crouzeix.closure_B_complete_matrix_cor_first
#print axioms TargetO.Crouzeix.closure_B_complete_matrix_cor_independent
#print axioms TargetO.Crouzeix.closure_B_direct_sharp
#print axioms TargetO.Crouzeix.closure_B_complete_matrix_cor_sharp
#print axioms TargetO.Crouzeix.closure_B_matrix_max_exists
#print axioms TargetO.Crouzeix.closure_B_numRange_matrix
#print axioms TargetO.Crouzeix.closure_B_hilbert_K
#print axioms TargetO.Crouzeix.closure_B_hilbert_trivial_space
#print axioms TargetO.Crouzeix.closure_B_hilbert_sup_eq_max
#print axioms TargetO.Crouzeix.closure_B_rational_denominators_units
#print axioms TargetO.Crouzeix.closure_C_direct_eq_main
#print axioms TargetO.Crouzeix.closure_C_complete_cor_polynomial_ineq
#print axioms TargetO.Crouzeix.closure_C_direct_abstract_1
#print axioms TargetO.Crouzeix.closure_C_direct_abstract_2
#print axioms TargetO.Crouzeix.closure_C_direct_two_sharp
#print axioms TargetO.Crouzeix.closure_C_complete_cor_polynomial_sharp
#print axioms TargetO.Crouzeix.closure_C_numRangeMat_compact
#print axioms TargetO.Crouzeix.closure_C_numRangeMat_convex
#print axioms TargetO.Crouzeix.closure_C_numRangeMat_contains_spectrum
#print axioms TargetO.Crouzeix.closure_C_hilb_K_compact
#print axioms TargetO.Crouzeix.closure_C_hilb_K_convex
#print axioms TargetO.Crouzeix.closure_C_hilb_K_contains_spectrum
#print axioms TargetO.Crouzeix.closure_C_hilb_sup_W_eq_sup_K
