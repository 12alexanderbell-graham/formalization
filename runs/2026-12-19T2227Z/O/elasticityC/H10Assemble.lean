import Closure.ElasticityH10Local

/-!
# Density of `C_c^∞(Ω)` in the `H¹(ℝ³)` fields vanishing off a smooth bounded `Ω` (run 2026-12-19T2227Z, O140)

`density_smooth`: let `Ω ⊆ ℝ³` be open and bounded, with local defining functions at every boundary point
(`∃ U ∈ 𝓝 p, ∃ g ∈ C^∞, fderiv g ≠ 0 on U, Ω ∩ U = {g < 0} ∩ U`, reader C's `SmoothBdd` without connectedness).
If `h ∈ L²(ℝ³)` has weak gradient `H ∈ L²(ℝ³)` on ALL of `ℝ³` and `h, H` vanish off `Ω`, then there are
`ψ_n ∈ C_c^∞(ℝ³)` with `tsupport ψ_n ⊆ Ω`, `ψ_n → h` and `∂_i ψ_n → H_i` in `L²(ℝ³)`.

Proof: a smooth partition of unity on `closure Ω` subordinate to `Ω` and finitely many balls `ball q (r q)` at
boundary points (`local_inward`); each piece `χ h` is translated inward and mollified (`piece_approx`); the
pieces' gradients `χ H + (∂χ) h` sum to `H` because `∑ χ = 1` on a neighbourhood of every point of `Ω`.
-/

open MeasureTheory Filter Topology Metric ContinuousLinearMap Set
open scoped ENNReal Convolution Manifold ContDiff

noncomputable section

set_option linter.unusedSectionVars false

namespace H10Density

/-- The boundary hypothesis: local defining functions at every boundary point. -/
def LocalDefining (Ω : Set E3) : Prop :=
  ∀ p ∈ frontier Ω, ∃ U ∈ 𝓝 p, ∃ g : E3 → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧
    (∀ x ∈ U, fderiv ℝ g x ≠ 0) ∧ ∀ x ∈ U, (x ∈ Ω ↔ g x < 0)

theorem memLp_mul_of_cont {χ h : E3 → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hh : StronglyMeasurable h) (hh2 : MemLp h 2 volume) : MemLp (fun x => χ x * h x) 2 volume := by
  obtain ⟨C, hC⟩ := hχ.bounded_above_of_compact_support hχc
  refine hh2.of_le_mul (c := C) (hχ.stronglyMeasurable.mul hh).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

theorem density_smooth {Ω : Set E3} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) (hbd : LocalDefining Ω)
    {h : E3 → ℝ} {H : Fin 3 → E3 → ℝ} (hh : StronglyMeasurable h) (hh2 : MemLp h 2 volume)
    (hH : ∀ i, StronglyMeasurable (H i)) (hH2 : ∀ i, MemLp (H i) 2 volume)
    (hw : ∀ i, WG h (EuclideanSpace.single i 1) (H i)) (hh0 : ∀ x ∉ Ω, h x = 0)
    (hH0 : ∀ i, ∀ x ∉ Ω, H i x = 0) :
    ∃ ψ : ℕ → E3 → ℝ, (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧ tsupport (ψ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (ψ n - h) 2 volume) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single i 1) - H i x) 2
        volume) atTop (𝓝 0) := by
  -- local inward translations at boundary points
  have hloc : ∀ p ∈ frontier Ω, ∃ r > 0, ∃ v : E3, ∀ t ∈ Ioc (0 : ℝ) 1, ∃ δ > 0,
      (fun x => x + t • v) ⁻¹' cthickening δ (closure Ω ∩ closedBall p r) ⊆ Ω := by
    intro p hp
    obtain ⟨U, hU, g, hg, hg0, hgΩ⟩ := hbd p hp
    exact local_inward hU (hg.of_le (by exact_mod_cast le_top)) (hg0 p (mem_of_mem_nhds hU)) hgΩ
  choose! r hr v hv using hloc
  have hfr : IsCompact (frontier Ω) :=
    isCompact_of_isClosed_isBounded isClosed_frontier (hΩb.closure.subset frontier_subset_closure)
  obtain ⟨tq, htq, hcov⟩ := hfr.elim_nhds_subcover (fun p => ball p (r p))
    (fun p hp => ball_mem_nhds p (hr p hp))
  -- the cover of `closure Ω`
  let ι := Option tq
  let U : ι → Set E3 := fun i => match i with
    | none => Ω
    | some q => ball (q : E3) (r q)
  have hUo : ∀ i, IsOpen (U i) := by
    intro i; cases i with
    | none => exact hΩo
    | some q => exact isOpen_ball
  have hUb : ∀ i, Bornology.IsBounded (U i) := by
    intro i; cases i with
    | none => exact hΩb
    | some q => exact isBounded_ball
  have hcl : closure Ω ⊆ ⋃ i, U i := by
    intro x hx
    rw [closure_eq_self_union_frontier] at hx
    rcases hx with hx | hx
    · exact mem_iUnion.2 ⟨none, hx⟩
    · have := hcov hx
      simp only [mem_iUnion, exists_prop] at this
      obtain ⟨q, hq, hxq⟩ := this
      exact mem_iUnion.2 ⟨some ⟨q, hq⟩, hxq⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E3) isClosed_closure U hUo hcl
  have hχs : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (ρ i) := fun i => contMDiff_iff_contDiff.1 (ρ i).contMDiff
  have hχc : ∀ i, HasCompactSupport (ρ i) := fun i =>
    isCompact_of_isClosed_isBounded (isClosed_tsupport _) ((hUb i).subset (hρ i))
  have hsum1 : ∀ x ∈ closure Ω, ∑ i, ρ i x = 1 := by
    intro x hx
    have := ρ.sum_eq_one hx
    rwa [finsum_eq_sum_of_fintype] at this
  -- the pieces
  let f : ι → E3 → ℝ := fun i x => ρ i x * h x
  let F : ι → Fin 3 → E3 → ℝ := fun i j x => ρ i x * H j x + fderiv ℝ (ρ i) x (EuclideanSpace.single j 1) * h x
  have hcontd : ∀ i j, Continuous fun x => fderiv ℝ (ρ i) x (EuclideanSpace.single j 1) := fun i j =>
    ((hχs i).continuous_fderiv (by first | exact le_top | simp)).clm_apply continuous_const
  have hcd : ∀ i j, HasCompactSupport fun x => fderiv ℝ (ρ i) x (EuclideanSpace.single j 1) := fun i j =>
    (hχc i).fderiv_apply (𝕜 := ℝ) _
  have hf_sm : ∀ i, StronglyMeasurable (f i) := fun i => (hχs i).continuous.stronglyMeasurable.mul hh
  have hf_2 : ∀ i, MemLp (f i) 2 volume := fun i => memLp_mul_of_cont (hχs i).continuous (hχc i) hh hh2
  have hF_sm : ∀ i j, StronglyMeasurable (F i j) := fun i j =>
    ((hχs i).continuous.stronglyMeasurable.mul (hH j)).add
      ((hcontd i j).stronglyMeasurable.mul hh)
  have hF_2 : ∀ i j, MemLp (F i j) 2 volume := fun i j =>
    (memLp_mul_of_cont (hχs i).continuous (hχc i) (hH j) (hH2 j)).add
      (memLp_mul_of_cont (hcontd i j) (hcd i j) hh hh2)
  have hlocI : LocallyIntegrable h volume := hh2.locallyIntegrable (by norm_num)
  have hF_w : ∀ i j, WG (f i) (EuclideanSpace.single j 1) (F i j) := fun i j =>
    wg_mul hlocI ((hH2 j).locallyIntegrable (by norm_num)) (hw j) (hχs i) (hχc i)
  -- compact sets with inward translates
  have hpiece : ∀ i, ∃ S : Set E3, IsCompact S ∧ ∃ v' : E3,
      (∀ t ∈ Ioc (0 : ℝ) 1, ∃ δ > 0, (fun x => x + t • v') ⁻¹' cthickening δ S ⊆ Ω) ∧
      ∀ x ∉ S, f i x = 0 := by
    intro i
    cases i with
    | none =>
      obtain ⟨δ, hδ, hδΩ⟩ := (hχc none).exists_cthickening_subset_open hΩo (hρ none)
      refine ⟨tsupport (ρ none), hχc none, 0, fun t _ => ⟨δ, hδ, ?_⟩, fun x hx => ?_⟩
      · intro x hx; simp only [smul_zero, add_zero, mem_preimage] at hx; exact hδΩ hx
      · show ρ none x * h x = 0
        rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    | some q =>
      refine ⟨closure Ω ∩ closedBall (q : E3) (r q),
        (isCompact_closedBall _ _).inter_left isClosed_closure, v q, hv q (htq q q.2), fun x hx => ?_⟩
      show ρ (some q) x * h x = 0
      by_cases hxc : x ∈ closure Ω
      · have hxb : x ∉ closedBall (q : E3) (r q) := fun hb => hx ⟨hxc, hb⟩
        have : x ∉ tsupport (ρ (some q)) := fun ht => hxb (ball_subset_closedBall (hρ (some q) ht))
        rw [image_eq_zero_of_notMem_tsupport this, zero_mul]
      · rw [hh0 x (fun hxΩ => hxc (subset_closure hxΩ)), mul_zero]
  choose S hS v' hv' hS0 using hpiece
  have happ : ∀ i, ∃ ψ : ℕ → E3 → ℝ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (ψ n) ∧ HasCompactSupport (ψ n) ∧ tsupport (ψ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (ψ n - f i) 2 volume) atTop (𝓝 0) ∧
      ∀ j, Tendsto (fun n => eLpNorm (fun x => fderiv ℝ (ψ n) x (EuclideanSpace.single j 1) - F i j x) 2
        volume) atTop (𝓝 0) := fun i =>
    piece_approx (hS i) (hv' i) (hf_sm i) (hf_2 i) (hF_sm i) (hF_2 i) (hF_w i) (hS0 i)
  choose ψ hψ hψ0 hψ1 using happ
  -- the sums of the pieces
  have hfsum : ∀ x, ∑ i, f i x = h x := by
    intro x
    by_cases hx : x ∈ closure Ω
    · simp only [f]; rw [← Finset.sum_mul, hsum1 x hx, one_mul]
    · have : h x = 0 := hh0 x (fun hxΩ => hx (subset_closure hxΩ))
      simp only [f, this, mul_zero, Finset.sum_const_zero]
  have hFsum : ∀ j x, ∑ i, F i j x = H j x := by
    intro j x
    by_cases hx : x ∈ Ω
    · have hev : (fun y => ∑ i, ρ i y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (hΩo.mem_nhds hx) (fun y hy => hsum1 y (subset_closure hy))
      have hd0 : fderiv ℝ (fun y => ∑ i, ρ i y) x = 0 := by
        rw [hev.fderiv_eq]; simp
      have hdsum : fderiv ℝ (fun y => ∑ i, ρ i y) x = ∑ i, fderiv ℝ (ρ i) x := by
        rw [fderiv_fun_sum (fun i _ => ((hχs i).differentiable (by first | exact le_top | simp)) x)]
      have hd1 : ∑ i, fderiv ℝ (ρ i) x (EuclideanSpace.single j 1) = 0 := by
        rw [← sum_apply, ← hdsum, hd0]; rfl
      simp only [F, Finset.sum_add_distrib, ← Finset.sum_mul]
      rw [hsum1 x (subset_closure hx), hd1, one_mul, zero_mul, add_zero]
    · simp only [F, hh0 x hx, hH0 j x hx, mul_zero, add_zero, Finset.sum_const_zero]
  refine ⟨fun n => ∑ i, ψ i n, fun n => ⟨?_, ?_, ?_⟩, ?_, fun j => ?_⟩
  · have e : (∑ i, ψ i n) = fun x => ∑ i, ψ i n x := by funext x; rw [Finset.sum_apply]
    show ContDiff ℝ (⊤ : ℕ∞) (∑ i, ψ i n)
    rw [e]
    exact ContDiff.sum (fun i _ => (hψ i n).1)
  · have hsub : Function.support (∑ i, ψ i n) ⊆ ⋃ i, tsupport (ψ i n) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [mem_iUnion, not_exists] at hc
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (hc i))
    exact HasCompactSupport.intro (isCompact_iUnion fun i => (hψ i n).2.1)
      (fun x hx => Function.notMem_support.1 (fun h => hx (hsub h)))
  · have hsub : Function.support (∑ i, ψ i n) ⊆ ⋃ i, tsupport (ψ i n) := by
      intro x hx
      by_contra hc
      apply hx
      simp only [mem_iUnion, not_exists] at hc
      rw [Finset.sum_apply]
      exact Finset.sum_eq_zero (fun i _ => image_eq_zero_of_notMem_tsupport (hc i))
    refine (closure_minimal hsub (isClosed_iUnion_of_finite fun i => isClosed_tsupport _)).trans ?_
    exact iUnion_subset fun i => (hψ i n).2.2
  · have e : ∀ n, (∑ i, ψ i n) - h = ∑ i, (ψ i n - f i) := by
      intro n; funext x
      simp only [Pi.sub_apply, Finset.sum_apply, Finset.sum_sub_distrib, hfsum]
    simp_rw [e]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      (fun n => eLpNorm_sum_le (by norm_num))
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hψ0 i)
  · have e : ∀ n, (fun x => fderiv ℝ (∑ i, ψ i n) x (EuclideanSpace.single j 1) - H j x) =
        ∑ i, (fun x => fderiv ℝ (ψ i n) x (EuclideanSpace.single j 1) - F i j x) := by
      intro n; funext x
      have hdiff : ∀ i ∈ (Finset.univ : Finset ι), DifferentiableAt ℝ (ψ i n) x := fun i _ =>
        ((hψ i n).1.differentiable (by first | exact le_top | simp)) x
      rw [fderiv_sum hdiff, sum_apply, Finset.sum_apply, Finset.sum_sub_distrib,
        hFsum]
    simp_rw [e]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => bot_le)
      (fun n => eLpNorm_sum_le (by norm_num))
    simpa using tendsto_finsetSum (Finset.univ : Finset ι) (fun i _ => hψ1 i j)

end H10Density
