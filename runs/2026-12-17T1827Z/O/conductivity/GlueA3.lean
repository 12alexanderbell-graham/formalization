import Closure.ConductivityGlueA2

/-!
# O125, reader A: the gluing theorem (run 2026-12-17T1827Z). See `GlueA.lean` for the plan.
-/

namespace GlueA

open ReaderA MeasureTheory Filter Topology Set
open scoped ContDiff ENNReal

variable {n : ℕ}

/-- Local equality of the DN maps on `B`, with existence of the `γ'` partner of each `γ` solution. -/
def GoodOn (B : Set (E n)) (γ γ' : E n → ℝ) : Prop :=
  ∀ u : E n → ℝ, ∀ G : E n → E n, IsWeakSolution B γ u G →
    ∃ u' : E n → ℝ, ∃ G' : E n → E n, IsH10 B (fun x => u' x - u x) (fun x => G' x - G x) ∧
      ∀ v : E n → ℝ, ∀ Gv : E n → E n, IsH1 B v Gv → energy B γ G Gv = energy B γ' G' Gv

theorem setIntegral_indicator_of_subset {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) (hB : MeasurableSet B)
    (f : E n → ℝ) : ∫ x in Ω, B.indicator f x = ∫ x in B, f x := by
  rw [integral_indicator hB, Measure.restrict_restrict hB, inter_eq_self_of_subset_left hBΩ]

theorem isConductivity_mono {Ω B : Set (E n)} (hBΩ : B ⊆ Ω) {c C : ℝ} {γ : E n → ℝ}
    (h : IsConductivity Ω c C γ) : IsConductivity B c C γ :=
  ⟨h.1.mono_measure (Measure.restrict_mono hBΩ le_rfl),
    ae_restrict_of_ae_restrict_of_subset hBΩ h.2⟩

/-- **Gluing.** Local equality of DN maps (with existence) on finitely many disjoint pieces where
the conductivities differ gives `SameDtoN` on `Ω`. -/
theorem sameDtoN_of_glue {Ω : Set (E n)} (hΩ : MeasurableSet Ω) {ι : Type*} [Fintype ι]
    {B : ι → Set (E n)} (hBm : ∀ i, MeasurableSet (B i)) (hBΩ : ∀ i, B i ⊆ Ω)
    (hdisj : Pairwise (Function.onFun Disjoint B)) {γ γ' : E n → ℝ} {c C : ℝ} (hc : 0 < c)
    (hγ : IsConductivity Ω c C γ) (hγ' : IsConductivity Ω c C γ')
    (hout : ∀ x ∈ Ω \ ⋃ i, B i, γ x = γ' x) (hgood : ∀ i, GoodOn (B i) γ γ') :
    SameDtoN Ω γ γ' := by
  classical
  intro u₀ G₀ u₁ G₁ hs₀ hs₁ h01 v Gv hv
  -- `u₀` solves the `γ` problem on each piece
  have hloc : ∀ i, IsWeakSolution (B i) γ u₀ G₀ := by
    intro i
    refine ⟨isH1_restrict (hBΩ i) hΩ hs₀.1, fun φ Gφ hφ => ?_⟩
    have h0 := hs₀.2 _ _ (isH10_indicator (hBΩ i) (hBm i) hφ)
    unfold energy at h0 ⊢
    rw [← h0, ← setIntegral_indicator_of_subset (hBΩ i) (hBm i)]
    congr 1; ext x
    by_cases hx : x ∈ B i <;> simp [hx]
  choose u' G' hu' using fun i => hgood i u₀ G₀ (hloc i)
  set w : E n → ℝ := fun x => ∑ i, (B i).indicator (fun y => u' i y - u₀ y) x with hw_def
  set Gw : E n → E n := fun x => ∑ i, (B i).indicator (fun y => G' i y - G₀ y) x with hGw_def
  have hw : IsH10 Ω w Gw := by
    have : ∀ s : Finset ι, IsH10 Ω (fun x => ∑ i ∈ s, (B i).indicator (fun y => u' i y - u₀ y) x)
        (fun x => ∑ i ∈ s, (B i).indicator (fun y => G' i y - G₀ y) x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using isH10_zero Ω
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact isH10_add (isH10_indicator (hBΩ a) (hBm a) (hu' a).1) ih
    exact this Finset.univ
  -- values of `Gw`
  have hGin : ∀ i, ∀ x ∈ B i, G₀ x + Gw x = G' i x := by
    intro i x hx
    have : Gw x = G' i x - G₀ x := by
      rw [hGw_def]
      dsimp only
      rw [Finset.sum_eq_single i]
      · simp [hx]
      · intro j _ hji
        have hxj : x ∉ B j := fun hxj => Set.disjoint_left.1 (hdisj hji) hxj hx
        simp [hxj]
      · simp
    rw [this]; abel
  have hGout : ∀ x, x ∉ ⋃ i, B i → Gw x = 0 := by
    intro x hx
    rw [hGw_def]
    dsimp only
    refine Finset.sum_eq_zero fun i _ => ?_
    have : x ∉ B i := fun h => hx (mem_iUnion.2 ⟨i, h⟩)
    simp [this]
  have hG₀ : MemLp G₀ 2 (volume.restrict Ω) := hs₀.1.2.1
  have hGt : MemLp (fun x => G₀ x + Gw x) 2 (volume.restrict Ω) := hG₀.add hw.1.2.1
  -- the replaced solution has the same energy pairings
  have key : ∀ v : E n → ℝ, ∀ Gv : E n → E n, IsH1 Ω v Gv →
      energy Ω γ' (fun x => G₀ x + Gw x) Gv = energy Ω γ G₀ Gv := by
    intro v Gv hv
    have i1 := integrable_energy hγ' hGt hv.2.1
    have i2 := integrable_energy hγ hG₀ hv.2.1
    have i3 : ∀ i, IntegrableOn (fun x => γ' x * inner ℝ (G₀ x + Gw x) (Gv x) -
        γ x * inner ℝ (G₀ x) (Gv x)) (B i) := fun i =>
      (i1.sub i2).mono_measure (Measure.restrict_mono (hBΩ i) le_rfl)
    unfold energy
    rw [← sub_eq_zero, ← integral_sub i1 i2,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ (iUnion_subset hBΩ) (fun x hx => by
        rw [hGout x hx.2, add_zero, hout x hx]; ring),
      integral_iUnion_fintype hBm hdisj i3]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [setIntegral_congr_fun (hBm i) (fun x hx => by rw [hGin i x hx])]
    have hvi := isH1_restrict (hBΩ i) hΩ hv
    have hGi : MemLp (G' i) 2 (volume.restrict (B i)) := by
      have h1 := (hu' i).1.1.2.1
      have h2 : MemLp G₀ 2 (volume.restrict (B i)) := (hloc i).1.2.1
      have e : G' i = (fun x => G' i x - G₀ x) + G₀ := by ext1 x; simp
      rw [e]; exact h1.add h2
    rw [integral_sub (integrable_energy (isConductivity_mono (hBΩ i) hγ') hGi hvi.2.1)
      (integrable_energy (isConductivity_mono (hBΩ i) hγ) (hloc i).1.2.1 hvi.2.1)]
    have := (hu' i).2 v Gv hvi
    unfold energy at this
    rw [this, sub_self]
  -- `h = u₁ - ũ ∈ H¹₀(Ω)`
  have hh : IsH10 Ω (fun x => -(u₀ x - u₁ x) + -w x)
      (fun x => -(G₀ x - G₁ x) + -Gw x) :=
    isH10_add (isH10_neg h01) (isH10_neg hw)
  set H : E n → E n := fun x => -(G₀ x - G₁ x) + -Gw x with hH_def
  have hHe : H = fun x => G₁ x - (G₀ x + Gw x) := by ext1 x; simp [hH_def]; abel
  have hE : energy Ω γ' H H = 0 := by
    have e1 : energy Ω γ' G₁ H = 0 := hs₁.2 _ _ hh
    have e2 : energy Ω γ' (fun x => G₀ x + Gw x) H = 0 := by
      rw [key _ _ hh.1]; exact hs₀.2 _ _ hh
    conv_lhs => rw [show H = H from rfl]
    rw [show (energy Ω γ' H H) = energy Ω γ' (fun x => G₁ x - (G₀ x + Gw x)) H by rw [← hHe],
      energy_sub_left hγ' hs₁.1.2.1 hGt hh.1.2.1, e1, e2, sub_zero]
  -- hence `∇u₁ = ∇ũ` a.e. on `Ω`
  have hHz : ∀ᵐ x ∂(volume.restrict Ω), G₁ x = G₀ x + Gw x := by
    have hint := integrable_energy hγ' hh.1.2.1 hh.1.2.1
    have hnn : 0 ≤ᵐ[volume.restrict Ω] fun x => γ' x * inner ℝ (H x) (H x) := by
      filter_upwards [hγ'.2] with x hx
      exact mul_nonneg (hc.le.trans hx.1) real_inner_self_nonneg
    have := (integral_eq_zero_iff_of_nonneg_ae hnn hint).1 hE
    filter_upwards [this, hγ'.2] with x hx hb
    have hpos : 0 < γ' x := hc.trans_le hb.1
    have h0 : inner ℝ (H x) (H x) = 0 := by
      simpa [hpos.ne'] using hx
    have : H x = 0 := inner_self_eq_zero.1 h0
    rw [hHe] at this
    exact sub_eq_zero.1 this
  -- conclusion
  rw [← key v Gv hv]
  unfold energy
  refine integral_congr_ae ?_
  filter_upwards [hHz] with x hx
  rw [hx]

end GlueA
