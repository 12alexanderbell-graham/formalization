import Readings.harmonicdim
import Closure.HarmonicMain16

/-!
# O136: the Euclidean comparator readings closed from OpenAI's library (run 2026-12-10T0428Z)

Readers A, B and C each state (eq:euclidean-comparator) for flat `ℝⁿ`, `n ≥ 1`, `k ≥ 1`: the space of harmonic
functions with `|u(x)| ≤ C (1 + d(0,x))^k` has dimension `C(n+k-1,k) + C(n+k-2,k-1)` (`euclideanDimension n k`).

* Upper bound / spanning: the polynomial Liouville theorem (`liouvillePoly_lib`, run 2026-12-03T0828Z) makes every
  such function a polynomial of degree `≤ k`, harmonic by `lap_zero_of_fP`.
* Lower bound: OpenAI's `Angular.sum_harmonic_finrank` (`∑_{l < k+2} dim ℋ_l = C(n+k,k+1) + C(n+k-1,k)`, i.e. the
  count at degree `k+1`), the independence of homogeneous components (`homogeneous_components_independent`), and the
  concatenation of bases of the `ℋ_l` (`sigFam`) give `euclideanDimension n K` independent harmonic polynomials of
  degree `≤ K`; our rank bound `HarmonicPolyBound.rank_span_le` then makes them span all harmonic polynomials of
  degree `≤ K` (`harm_basis`).
* Functions: polynomials evaluate (`evaluate`, injective) to smooth functions harmonic for the flat metric
  (`coordDeriv_evaluate`), with `|P(x)| ≤ (∑ |coeff|) (1 + ‖x‖)^K` (`eval_growth`), and the flat intrinsic distance
  from the origin is the radius (`distance_origin_eq_radius`). So they lie in the library's `HarmonicGrowth` for the
  flat `SmoothMetric` (`hg_eval`), which transfers to each reader (`A_harm`, `B_harm`, `C_harm` with the proved
  `divergenceFormBridge`); the flat `SmoothMetric` is literally each reader's Euclidean metric.
-/

namespace HarmonicdimClosure

open MvPolynomial OAI.HarmonicCounterexample OAI.HarmonicCounterexample.Angular
open scoped ContDiff

/-! ## Harmonic polynomials of degree `≤ K` -/

/-- Harmonic polynomials of total degree `≤ K`. -/
noncomputable def harmLe (n K : ℕ) : Submodule ℝ (MvPolynomial (Fin n) ℝ) :=
  restrictTotalDegree (Fin n) ℝ K ⊓ LinearMap.ker (polynomialLaplacian (n := n))

theorem mem_harmLe {n K : ℕ} {p : MvPolynomial (Fin n) ℝ} :
    p ∈ harmLe n K ↔ p.totalDegree ≤ K ∧ ∑ i, pderiv i (pderiv i p) = 0 := by
  simp [harmLe, mem_restrictTotalDegree, polynomialLaplacian_apply]

/-- Concatenated bases of the homogeneous harmonic spaces `ℋ_l`, `l ≤ K`. -/
noncomputable def sigFam (n K : ℕ) :
    (Σ l : Fin (K + 1), Fin (Module.finrank ℝ (harmonicPolynomials n l))) → MvPolynomial (Fin n) ℝ :=
  fun j => (Module.finBasis ℝ (harmonicPolynomials n j.1) j.2 : MvPolynomial (Fin n) ℝ)

theorem sigFam_mem (n K : ℕ) (j) : sigFam n K j ∈ harmonicPolynomials n j.1 :=
  (Module.finBasis ℝ (harmonicPolynomials n j.1) j.2).2

theorem sigFam_linIndep (n K : ℕ) : LinearIndependent ℝ (sigFam n K) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fintype.sum_sigma] at hg
  have hcomp := homogeneous_components_independent (n := n) (fun l : Fin (K + 1) => (l : ℕ))
    Fin.val_injective (fun l => ∑ i, g ⟨l, i⟩ • sigFam n K ⟨l, i⟩)
    (fun l => by
      have : (∑ i, g ⟨l, i⟩ • sigFam n K ⟨l, i⟩) ∈ homogeneousSubmodule (Fin n) ℝ (l : ℕ) :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (sigFam_mem n K ⟨l, i⟩).1
      exact (mem_homogeneousSubmodule _ _).1 this) hg
  rintro ⟨l, i⟩
  have hb := (Module.finBasis ℝ (harmonicPolynomials n l)).linearIndependent
  rw [Fintype.linearIndependent_iff] at hb
  refine hb (fun i => g ⟨l, i⟩) ?_ i
  apply Subtype.ext
  simpa [sigFam] using hcomp l

theorem card_sig (n k : ℕ) (hn : 0 < n) :
    Fintype.card (Σ l : Fin (k + 1 + 1), Fin (Module.finrank ℝ (harmonicPolynomials n l))) =
      euclideanDimension n (k + 1) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun l => Module.finrank ℝ (harmonicPolynomials n l)) (k + 1 + 1),
    sum_harmonic_finrank n hn k]
  unfold euclideanDimension
  rw [show n + (k + 1) - 1 = n + k by omega, show n + (k + 1) - 2 = n + k - 1 by omega,
    show k + 1 - 1 = k by omega]

/-- **Basis of the harmonic polynomials of degree `≤ K`**, of the printed size. -/
theorem harm_basis (n K : ℕ) (hn : 1 ≤ n) (hK : 1 ≤ K) :
    ∃ v : Fin (euclideanDimension n K) → MvPolynomial (Fin n) ℝ, LinearIndependent ℝ v ∧
      (∀ i, v i ∈ harmLe n K) ∧ Submodule.span ℝ (Set.range v) = harmLe n K := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  let e := Fintype.equivFinOfCardEq (card_sig n k hn)
  have hli : LinearIndependent ℝ (sigFam n (k + 1) ∘ e.symm) :=
    (sigFam_linIndep n (k + 1)).comp _ e.symm.injective
  have hmem : ∀ i, (sigFam n (k + 1) ∘ e.symm) i ∈ harmLe n (k + 1) := by
    intro i
    have h := sigFam_mem n (k + 1) (e.symm i)
    refine ⟨?_, h.2⟩
    rw [SetLike.mem_coe, mem_restrictTotalDegree]
    exact ((mem_homogeneousSubmodule _ _).1 h.1).totalDegree_le.trans (by omega)
  refine ⟨_, hli, hmem, ?_⟩
  have hle : Submodule.span ℝ (Set.range (sigFam n (k + 1) ∘ e.symm)) ≤ harmLe n (k + 1) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 hmem)
  have hrank : Module.rank ℝ (harmLe n (k + 1)) ≤ (euclideanDimension n (k + 1) : Cardinal) := by
    have h := HarmonicPolyBound.rank_span_le hn (by omega : 1 ≤ k + 1)
      (harmLe n (k + 1) : Set (MvPolynomial (Fin n) ℝ)) fun p hp => mem_harmLe.1 hp
    rwa [Submodule.span_eq] at h
  have : FiniteDimensional ℝ (harmLe n (k + 1)) :=
    Module.rank_lt_aleph0_iff.1 (hrank.trans_lt (Cardinal.natCast_lt_aleph0))
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  rw [finrank_span_eq_card hli, Fintype.card_fin]
  exact Module.finrank_le_of_rank_le hrank

/-! ## Polynomial functions on flat `ℝⁿ` -/

/-- The flat metric as a library `SmoothMetric`. -/
noncomputable def flat (n : ℕ) : SmoothMetric n where
  coeff := fun _ => 1
  smooth := fun _ _ => contDiff_const
  positive := fun _ => Matrix.PosDef.one

theorem lap_flat {n : ℕ} (u : Space n → ℝ) (x : Space n) :
    laplaceBeltrami (flat n) u x = ∑ i, coordDeriv i (coordDeriv i u) x := by
  have hc : ∀ k i j, christoffel (flat n) x k i j = 0 := by
    intro k i j
    simp [christoffel, flat, coordDeriv]
  simp only [laplaceBeltrami, hc, zero_mul, Finset.sum_const_zero, sub_zero]
  simp [flat, Matrix.one_apply]

theorem abs_coord_le_radius {n : ℕ} (x : Space n) (i : Fin n) : |x i| ≤ Cartesian.radius x := by
  unfold Cartesian.radius Cartesian.squareRadius
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  have h := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg (x j))
    (Finset.mem_univ i)
  simpa [sq, dotProduct] using h

theorem radius_nonneg' {n : ℕ} (x : Space n) : 0 ≤ Cartesian.radius x := Real.sqrt_nonneg _

/-- Growth of a polynomial of degree `≤ K`. -/
theorem eval_growth {n K : ℕ} (P : MvPolynomial (Fin n) ℝ) (hP : P.totalDegree ≤ K) (x : Space n) :
    |eval x P| ≤ (∑ d ∈ P.support, |P.coeff d|) * (1 + Cartesian.radius x) ^ K := by
  rw [MvPolynomial.eval_eq', Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hr := radius_nonneg' x
  rw [Finset.abs_prod]
  have hdeg : ∑ i, d i ≤ K := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (by simp)] at this
    omega
  calc ∏ i, |x i ^ d i| ≤ ∏ i, (1 + Cartesian.radius x) ^ d i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_coord_le_radius x i]) _
    _ = (1 + Cartesian.radius x) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + Cartesian.radius x) ^ K := pow_le_pow_right₀ (by linarith) hdeg

theorem distance_flat {n : ℕ} (x : Space n) : distance (flat n) 0 x = Cartesian.radius x :=
  distance_origin_eq_radius (flat n) (fun y => by simp [flat]) rfl x

/-- A harmonic polynomial of degree `≤ K` is in the library's `ℋ_K` of the flat metric. -/
theorem hg_eval {n K : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P ∈ harmLe n K) :
    HarmonicGrowth (flat n) K (evaluate P) := by
  rw [mem_harmLe] at hP
  refine ⟨evaluate_smooth P, fun x => ?_, ∑ d ∈ P.support, |P.coeff d|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun x => ?_⟩
  · rw [lap_flat]
    simp only [coordDeriv_evaluate]
    show ∑ i, eval x (pderiv i (pderiv i P)) = 0
    rw [← map_sum, hP.2, map_zero]
  · rw [distance_flat]
    exact eval_growth P hP.1 x

/-- Evaluation as a linear map into functions on `Fin n → ℝ`. -/
noncomputable def evalLin (n : ℕ) : MvPolynomial (Fin n) ℝ →ₗ[ℝ] (Space n → ℝ) where
  toFun := evaluate
  map_add' p q := by funext x; simp [evaluate]
  map_smul' c p := by funext x; simp [evaluate, smul_eq_C_mul]

theorem evalLin_linIndep {n N : ℕ} {v : Fin N → MvPolynomial (Fin n) ℝ} (hv : LinearIndependent ℝ v) :
    LinearIndependent ℝ (fun i => evaluate (v i)) :=
  hv.map' (evalLin n) (LinearMap.ker_eq_bot.2 evaluate_injective)

/-- `radius ∘ Lq` is the Euclidean norm. -/
theorem radius_Lq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : Cartesian.radius (Lq n x) = ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold Cartesian.radius Cartesian.squareRadius
  congr 1
  simp [dotProduct, Real.norm_eq_abs, sq]

/-! ## Spanning: Liouville -/

/-- A function on `EuclideanSpace` that is `C²`, has zero coordinate Laplacian (reader A's `pd`) and
`|w y| ≤ C (1 + ‖y‖)^k` is `y ↦ P (Lq y)` for a harmonic polynomial `P` of degree `≤ k`. -/
theorem poly_of_A {n k : ℕ} {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw2 : ContDiff ℝ 2 w)
    (hlap : ∀ x, ∑ i, ReaderA.pd i (ReaderA.pd i w) x = 0) (C : ℝ)
    (hC : ∀ x, |w x| ≤ C * (1 + ‖x‖) ^ k) :
    ∃ p ∈ harmLe n k, w = fun y => evaluate p (Lq n y) := by
  obtain ⟨p, hp, rfl⟩ := liouvillePoly_lib n k w hw2 hlap ⟨C, hC⟩
  exact ⟨p, mem_harmLe.2 ⟨hp, lap_zero_of_fP p hlap⟩, rfl⟩

theorem pdB_eq_pdA {n : ℕ} (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) : ReaderB.pd i f x = ReaderA.pd i f x := by
  have hd : HasDerivAt (fun t : ℝ => x + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  unfold ReaderB.pd ReaderA.pd
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).deriv

theorem pdA_contDiff {n : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : ContDiff ℝ 2 u) (i : Fin n) :
    ContDiff ℝ 1 (ReaderA.pd i u) := by
  unfold ReaderA.pd
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

theorem B_poly {n k : ℕ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : u ∈ ReaderB.Hk (ReaderB.gE n) k) :
    ∃ p ∈ harmLe n k, u = fun y => evaluate p (Lq n y) := by
  obtain ⟨⟨hu2, hlap⟩, C, hC⟩ := hu
  have hdu : Differentiable ℝ u := hu2.differentiable (by norm_num)
  have h1 : ∀ i, ReaderB.pd i u = ReaderA.pd i u := fun i => funext fun x => pdB_eq_pdA i (hdu x)
  refine poly_of_A hu2 (fun x => ?_) C (fun x => ?_)
  · have h := hlap x
    simp only [ReaderB.lap, ReaderB.gE, Matrix.det_one, Real.sqrt_one, inv_one, one_mul,
      Matrix.one_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, pdB_eq_pdA i ((pdA_contDiff hu2 i).differentiable (by norm_num) x)]
  · have hd : ReaderB.dg (ReaderB.gE n) 0 x = ‖x‖ := by
      rw [show ReaderB.gE n = toB (flat n) from rfl, B_dist, map_zero, distance_flat, radius_Lq]
    rw [← hd]; exact hC x

theorem C_poly {n k : ℕ} {u : Space n → ℝ} (hu : u ∈ ReaderC.harmSpace (ReaderC.eucMetric n) k) :
    ∃ p ∈ harmLe n k, u = evaluate p := by
  obtain ⟨hsm, hharm, C, hC⟩ := hu
  have hL : ∀ x, ∑ i, coordDeriv i (coordDeriv i u) x = 0 := fun x => by
    rw [← lap_flat, ← divergenceFormBridge n (flat n) u hsm x]
    exact hharm x
  have hpd : ∀ (f : Space n → ℝ) (i : Fin n),
      ReaderA.pd i (fun y => f (Lq n y)) = fun x => coordDeriv i f (Lq n x) := by
    intro f i
    rw [A_pd]
    funext x
    congr 1
  obtain ⟨p, hp, hw⟩ := poly_of_A (w := fun y => u (Lq n y)) (C2_of_smooth (hsm.comp (Lq n).contDiff))
    (fun x => by simp only [hpd]; exact hL _) C (fun x => by
      have h := hC (Lq n x)
      rwa [show ReaderC.eucMetric n = toC (flat n) from rfl, C_dist, distance_flat, radius_Lq] at h)
  refine ⟨p, hp, funext fun x => ?_⟩
  have := congrFun hw ((Lq n).symm x)
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using this

/-! ## The three closures -/

theorem closure_A_reading_euclidean_comparator_lib :
    type_of% @ReaderA.reading_euclidean_comparator := by
  intro n k hn hk
  apply le_antisymm (euclideanRankBoundA_of_liouville liouvillePoly_lib n k hn hk)
  obtain ⟨v, hv, hmem, -⟩ := harm_basis n k hn hk
  exact card_le_rank_span (linIndep_comp (evalLin_linIndep hv))
    (fun i => A_harm (flat n) (hg_eval (hmem i)))

theorem closure_B_readingEuclideanCount_lib : type_of% @ReaderB.readingEuclideanCount := by
  intro n k hn hk
  obtain ⟨v, hv, hmem, hspan⟩ := harm_basis n k hn hk
  refine ⟨fun i y => evaluate (v i) (Lq n y), linIndep_comp (evalLin_linIndep hv),
    fun i => B_harm divergenceFormBridge (flat n) (hg_eval (hmem i)), ?_⟩
  intro u hu
  obtain ⟨p, hp, rfl⟩ := B_poly hu
  rw [← hspan] at hp
  have h := Submodule.apply_mem_span_image_of_mem_span
    ((LinearMap.funLeft ℝ ℝ (Lq n)) ∘ₗ evalLin n) hp
  rw [← Set.range_comp] at h
  exact h

theorem closure_C_reader_euclid_comparator_lib : type_of% @ReaderC.reader_euclid_comparator := by
  intro n k hn hk
  obtain ⟨v, hv, hmem, hspan⟩ : ∃ v : Fin (ReaderC.eucCount n k) → MvPolynomial (Fin n) ℝ,
      LinearIndependent ℝ v ∧ (∀ i, v i ∈ harmLe n k) ∧ Submodule.span ℝ (Set.range v) = harmLe n k :=
    harm_basis n k hn hk
  refine ⟨fun i => evaluate (v i), evalLin_linIndep hv, ?_⟩
  have hmap : Submodule.span ℝ (Set.range fun i => evaluate (v i)) = (harmLe n k).map (evalLin n) := by
    rw [← hspan, Submodule.map_span, ← Set.range_comp]
    rfl
  ext u
  rw [SetLike.mem_coe, hmap]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact C_harm divergenceFormBridge (flat n) (hg_eval hp)
  · intro hu
    obtain ⟨p, hp, rfl⟩ := C_poly hu
    exact ⟨p, hp, rfl⟩

/-! ## Reader A's other readings in the library environment

The unconditional closures of these three (run 2026-12-03T0828Z, `LiouvilleClose.lean`, `PolyBridge.lean`) import the
comparator challenge; they are restated here over the library so that this module alone covers all 13 readings. -/

theorem harmonicPolyRankBound_lib : HarmonicPolyRankBound := fun n k hn hk =>
  HarmonicPolyBound.rank_span_le hn hk (ReaderA.harmonicPolys n k) fun _ hp => hp

theorem closure_A_reading_thm_main_lib : type_of% @ReaderA.reading_thm_main :=
  closure_A_reading_thm_main (euclideanRankBoundA_of_liouville liouvillePoly_lib)

theorem closure_A_reading_abstract_sentences12_without_tangent_cones_lib :
    type_of% @ReaderA.reading_abstract_sentences12_without_tangent_cones :=
  closure_A_reading_abstract_sentences12_without_tangent_cones harmonicPolyRankBound_lib

theorem closure_A_reading_abstract_sentence1_lib : type_of% @ReaderA.reading_abstract_sentence1 :=
  closure_A_reading_abstract_sentence1 harmonicPolyRankBound_lib

end HarmonicdimClosure

#print axioms HarmonicdimClosure.closure_A_reading_thm_main_lib
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentences12_without_tangent_cones_lib
#print axioms HarmonicdimClosure.closure_A_reading_abstract_sentence1_lib
#print axioms HarmonicdimClosure.closure_A_reading_euclidean_comparator_lib
#print axioms HarmonicdimClosure.closure_B_readingEuclideanCount_lib
#print axioms HarmonicdimClosure.closure_C_reader_euclid_comparator_lib
