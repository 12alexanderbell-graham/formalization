import Mathlib
/-!
# Analytic glue for the BSD closures (run 2026-12-20T1227Z; row O176). Mathlib only; a general tool.

* `hasProd_compl_div`: removing finitely many nonzero factors from a convergent product in `ℂ` divides its value
  (Mathlib's `Finset.hasProd_compl_iff` needs a topological group; `ℂ` under `*` is not one).
* `eq_of_eqOn_halfPlane`: two entire functions agreeing on `Re s > σ` are equal (identity theorem).
* `analyticOrderAt_mul_of_ne_zero`: multiplying by a function analytic and nonzero at a point keeps the order there.
* `differentiable_eval_cpow`: `s ↦ P(q^{-s})` is entire for an integer polynomial `P` and `q ≠ 0`.
-/
namespace BSDClosure
open Filter Topology Polynomial

theorem hasProd_compl_div {β : Type*} [DecidableEq β] {f : β → ℂ} {a : ℂ} (hf : HasProd f a) (S : Finset β)
    (hS : ∀ b ∈ S, f b ≠ 0) :
    HasProd (fun b : {b // b ∉ S} => f b) (a / ∏ b ∈ S, f b) := by
  have hc : ∏ b ∈ S, f b ≠ 0 := Finset.prod_ne_zero_iff.2 hS
  have hsub : HasProd (f ∘ (↑) : ({b | b ∉ S} : Set β) → ℂ) (a / ∏ b ∈ S, f b) := by
    rw [hasProd_subtype_iff_mulIndicator]
    unfold HasProd at hf ⊢
    simp only [SummationFilter.unconditional_filter] at hf ⊢
    refine (hf.div_const (∏ b ∈ S, f b)).congr' ?_
    filter_upwards [eventually_ge_atTop S] with t ht
    rw [Finset.prod_mulIndicator_eq_prod_filter, div_eq_iff hc, ← Finset.prod_sdiff ht]
    congr 1
    refine Finset.prod_congr ?_ (fun _ _ => rfl)
    ext b; simp [Finset.mem_sdiff]
  exact hsub

theorem eq_of_eqOn_halfPlane {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) (σ : ℝ)
    (h : ∀ s : ℂ, σ < s.re → f s = g s) : f = g := by
  have hfa : AnalyticOnNhd ℂ f Set.univ := fun z _ => hf.analyticAt z
  have hga : AnalyticOnNhd ℂ g Set.univ := fun z _ => hg.analyticAt z
  have z0 : ((σ + 1 : ℝ) : ℂ) ∈ Set.univ := Set.mem_univ _
  have hev : f =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)] g := by
    have hopen : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp)] with s hs using h s hs
  funext z
  exact hfa.eqOn_of_preconnected_of_eventuallyEq hga isPreconnected_univ z0 hev (Set.mem_univ z)

theorem analyticOrderAt_mul_of_ne_zero {f c : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (hc : AnalyticAt ℂ c z)
    (hcz : c z ≠ 0) : analyticOrderAt (fun s => f s * c s) z = analyticOrderAt f z := by
  have : (fun s => f s * c s) = f * c := rfl
  rw [this, analyticOrderAt_mul hf hc, (hc.analyticOrderAt_eq_zero).2 hcz, add_zero]

theorem differentiable_eval_cpow (P : ℤ[X]) {q : ℂ} (hq : q ≠ 0) :
    Differentiable ℂ fun s : ℂ => P.eval₂ (Int.castRingHom ℂ) (q ^ (-s)) := by
  have hpow : Differentiable ℂ fun s : ℂ => q ^ (-s) :=
    fun s => (differentiableAt_id.neg).const_cpow (Or.inl hq)
  have : (fun s : ℂ => P.eval₂ (Int.castRingHom ℂ) (q ^ (-s))) =
      fun s => (P.map (Int.castRingHom ℂ)).eval (q ^ (-s)) := by
    funext s; rw [eval_map]
  rw [this]
  exact (P.map (Int.castRingHom ℂ)).differentiable.comp hpow

end BSDClosure
