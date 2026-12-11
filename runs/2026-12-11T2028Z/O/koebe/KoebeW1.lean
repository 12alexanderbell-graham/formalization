import Mathlib

/-!
# O100 closure round, writer W1: an injective holomorphic function has nonzero derivative

Pure complex analysis, Mathlib only (not in Mathlib at our pin or OpenAI's).
-/

namespace KoebeClosure.W1

open Filter Topology Complex

/-- If near `z` we have `f = f z + ψ ^ n` with `n ≥ 2`, `ψ z = 0` and `ψ` strictly differentiable
at `z` with nonzero derivative, then `f` is not injective on any neighbourhood of `z`. -/
theorem not_injOn_of_eventually_eq_add_pow {U : Set ℂ} {f ψ : ℂ → ℂ} {z d : ℂ} {n : ℕ}
    (hn : 2 ≤ n) (hU : U ∈ 𝓝 z) (hψ : HasStrictDerivAt ψ d z) (hd : d ≠ 0) (hψz : ψ z = 0)
    (hfψ : ∀ᶠ w in 𝓝 z, f w = f z + ψ w ^ n) : ¬ Set.InjOn f U := by
  intro hinj
  have hω : IsPrimitiveRoot (exp (2 * Real.pi * I / n)) n := isPrimitiveRoot_exp n (by omega)
  set ω : ℂ := exp (2 * Real.pi * I / n) with hω_def
  have hω1 : ω ≠ 1 := hω.ne_one (by omega)
  have hωn : ω ^ n = 1 := hω.pow_eq_one
  have hmap := hψ.map_nhds_eq hd
  rw [hψz] at hmap
  set V : Set ℂ := U ∩ {w | f w = f z + ψ w ^ n} with hV_def
  have hV : V ∈ 𝓝 z := inter_mem hU hfψ
  have hW : ψ '' V ∈ 𝓝 (0 : ℂ) := by
    rw [← hmap]; exact image_mem_map hV
  have hcont : Tendsto (fun w : ℂ => ω * w) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_const_mul ω).tendsto (0 : ℂ))
  have hW' : ∀ᶠ w in 𝓝[≠] (0 : ℂ), (w ∈ ψ '' V ∧ ω * w ∈ ψ '' V) ∧ w ≠ 0 :=
    ((Filter.Eventually.and hW (hcont.eventually hW)).filter_mono nhdsWithin_le_nhds).and
      self_mem_nhdsWithin
  obtain ⟨w, ⟨hw1, hw2⟩, hw0⟩ := hW'.exists
  obtain ⟨a, ⟨haU, ha⟩, rfl⟩ := hw1
  obtain ⟨b, ⟨hbU, hb⟩, hab⟩ := hw2
  have hfab : f a = f b := by
    rw [ha, hb, hab, mul_pow, hωn, one_mul]
  have hab' := hinj haU hbU hfab
  subst hab'
  apply hω1
  have h0 : (ω - 1) * ψ a = 0 := by rw [sub_mul, ← hab]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hw0)

/-- `exp (log x / n) ^ n = x` for `x ≠ 0` and `n ≠ 0`. -/
theorem exp_log_div_pow {x : ℂ} (hx : x ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    exp (log x / n) ^ n = x := by
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by exact_mod_cast hn), exp_log hx]

end KoebeClosure.W1

namespace KoebeClosure

open Filter Topology Complex

/-- A complex-differentiable function that is injective on an open set has nonzero derivative at
every point of it. -/
theorem deriv_ne_zero_of_injOn {U : Set ℂ} {f : ℂ → ℂ} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : Set.InjOn f U) {z : ℂ} (hz : z ∈ U) :
    deriv f z ≠ 0 := by
  intro hd
  have hUz : U ∈ 𝓝 z := hU.mem_nhds hz
  have hfa : AnalyticAt ℂ f z := hf.analyticAt hUz
  set g : ℂ → ℂ := fun w => f w - f z with hg_def
  have hga : AnalyticAt ℂ g z := hfa.sub analyticAt_const
  by_cases htop : analyticOrderAt g z = ⊤
  · rw [analyticOrderAt_eq_top] at htop
    have hev : ∀ᶠ w in 𝓝[≠] z, (w ∈ U ∧ g w = 0) ∧ w ≠ z :=
      ((Filter.Eventually.and hUz htop).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨w, ⟨hwU, hgw⟩, hwz⟩ := hev.exists
    exact hwz (hinj hwU hz (sub_eq_zero.mp hgw))
  · obtain ⟨h, hha, hhz, hgh⟩ := (hga.analyticOrderAt_ne_top).mp htop
    generalize analyticOrderNatAt g z = n at hgh
    simp only [smul_eq_mul] at hgh
    have hdg : deriv g z = 0 := by
      rw [hg_def, deriv_sub_const, hd]
    have hn : 2 ≤ n := by
      rcases Nat.lt_or_ge n 2 with hlt | hge
      · exfalso
        interval_cases n
        · have := hgh.self_of_nhds
          simp [hg_def] at this
          exact hhz this.symm
        · have h1 : HasDerivAt (fun w => (w - z) ^ 1 * h w) (h z) z := by
            have := ((hasDerivAt_id z).sub_const z).fun_mul hha.differentiableAt.hasDerivAt
            simpa using this
          rw [hgh.deriv_eq, h1.deriv] at hdg
          exact hhz hdg
      · exact hge
    have hn0 : n ≠ 0 := by omega
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn0
    set c : ℂ := exp (log (h z) / n) with hc_def
    set q : ℂ → ℂ := fun w => c * exp (log (h w / h z) / n) with hq_def
    have hqa : AnalyticAt ℂ q z := by
      have h1 : AnalyticAt ℂ (fun w => h w / h z) z := hha.div analyticAt_const hhz
      have h2 : AnalyticAt ℂ (fun w => log (h w / h z)) z :=
        h1.clog (by simp [div_self hhz])
      have h3 : AnalyticAt ℂ (fun w => log (h w / h z) / n) z :=
        h2.div analyticAt_const hnC
      exact analyticAt_const.mul h3.cexp
    have hqz : q z = c := by simp [hq_def, div_self hhz]
    have hc0 : c ≠ 0 := exp_ne_zero _
    set ψ : ℂ → ℂ := fun w => (w - z) * q w with hψ_def
    have hψa : AnalyticAt ℂ ψ z := (analyticAt_id.sub analyticAt_const).mul hqa
    have hψd : HasDerivAt ψ c z := by
      have := ((hasDerivAt_id z).sub_const z).fun_mul hqa.differentiableAt.hasDerivAt
      simpa [hqz] using this
    have hψs : HasStrictDerivAt ψ c z := by
      have := hψa.hasStrictDerivAt
      rwa [hψd.deriv] at this
    have hfψ : ∀ᶠ w in 𝓝 z, f w = f z + ψ w ^ n := by
      filter_upwards [hgh, hha.continuousAt.eventually_ne hhz] with w hw hw0
      have hqn : q w ^ n = h w := by
        simp only [hq_def, hc_def, mul_pow]
        rw [W1.exp_log_div_pow hhz hn0, W1.exp_log_div_pow (div_ne_zero hw0 hhz) hn0,
          mul_div_cancel₀ _ hhz]
      simp only [hψ_def, mul_pow, hqn]
      rw [← hw]
      simp [hg_def]
    exact W1.not_injOn_of_eventually_eq_add_pow hn hUz hψs hc0 (by simp [hψ_def]) hfψ hinj

end KoebeClosure
