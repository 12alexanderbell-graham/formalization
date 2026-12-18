import Mathlib
import Closure.FlatJet.SymmIter
import Closure.FlatJet.LineZero
import Closure.FlatJet.FlatMul

/-! # Jet lemma for a Cauchy problem in one coordinate (run 2026-12-18T0227Z, general tool)

Step 1 of the O83 flat-jet closure (`runs/2026-12-18T0027Z/O/flatjet/PLAN.md`), in general form. Let `E` have a
basis `b₀, b₁`, and let `u` be `C^∞` on an open `s ∋ 0` with
* `u = 0` on the line `t ↦ t b₁` near `0`,
* `∂_{b₀} u = 0` on that line near `0`,
* `∂_{b₀} ∂_{b₀} u = R` near `0`, where every iterated derivative of `R` vanishes at `0`.
Then every iterated derivative of `u` vanishes at `0` (`jet_flat_of_line`). For the warped factor `f` of OpenAI's
counterexample metric, `u = f − 1` and `R = −K f` with `K` flat at `0` (`flat_mul`).

Proof: by symmetry (`iteratedFDeriv_comp_perm_of_contDiffOn`) it suffices to evaluate `Dⁿu(0)` on basis tuples
whose `b₀` entries come last. If the last two are `b₀`, the value is `Dⁿ⁻²(∂_{b₀}∂_{b₀}u)(0)(…) = Dⁿ⁻²R(0)(…) = 0`.
If only the last is `b₀`, it is `Dⁿ⁻¹(∂_{b₀}u)(0)(b₁, …, b₁) = 0` (`line_zero`). If none is, it is
`Dⁿu(0)(b₁, …, b₁) = 0` (`line_zero`). A multilinear map that vanishes on basis tuples is zero. -/

namespace TargetO.FlatJet

open scoped ContDiff Topology
open Equiv Fin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `Dᵏ⁺²f(x)(w) = Dᵏ(y ↦ D²f(y)(w_{k}, w_{k+1}))(x)(w_0, …, w_{k-1})` for `f` that is `C^∞` on an open set.
General tool. -/
theorem iteratedFDeriv_succ_succ_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {s : Set E} (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s) (k : ℕ)
    (w : Fin (k + 2) → E) :
    iteratedFDeriv ℝ (k + 2) f x w =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ (fderiv ℝ f) y (w (castSucc (last k))) (w (last (k + 1))))
        x (init (init w)) := by
  have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by simp)
  have hD2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) s := hDf.fderiv_of_isOpen hs (by simp)
  have hD2x : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hD2.contDiffAt (hs.mem_nhds hx)
  have hD2a : ∀ a : E, ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ f) y a) x := fun a => by
    show ContDiffAt ℝ ∞ ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a) ∘ fderiv ℝ (fderiv ℝ f)) x
    exact ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a).contDiff.comp_contDiffOn hD2).contDiffAt
      (hs.mem_nhds hx)
  rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
    ← iteratedFDeriv_apply_eval hD2x, ← iteratedFDeriv_apply_eval (hD2a _)]
  rfl

/-- The jet lemma. General tool. -/
theorem jet_flat_of_line {u R : E → ℝ} {s : Set E} (hs : IsOpen s) (h0 : (0 : E) ∈ s)
    (hu : ContDiffOn ℝ ∞ u s) (b : Module.Basis (Fin 2) ℝ E)
    (hline0 : ∀ᶠ t in 𝓝 (0 : ℝ), u (t • b 1) = 0)
    (hline1 : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ u (t • b 1) (b 0) = 0)
    (heq : ∀ᶠ y in 𝓝 (0 : E), fderiv ℝ (fun z => fderiv ℝ u z (b 0)) y (b 0) = R y)
    (hR : ∀ n, iteratedFDeriv ℝ n R 0 = 0) (n : ℕ) :
    iteratedFDeriv ℝ n u 0 = 0 := by
  have hDu : ContDiffOn ℝ ∞ (fderiv ℝ u) s := hu.fderiv_of_isOpen hs (by simp)
  have hg1 : ContDiffOn ℝ ∞ (fun y => fderiv ℝ u y (b 0)) s :=
    (ContinuousLinearMap.apply ℝ ℝ (b 0)).contDiff.comp_contDiffOn hDu
  have hev : (fun y => fderiv ℝ (fderiv ℝ u) y (b 0) (b 0)) =ᶠ[𝓝 0] R := by
    filter_upwards [heq, hs.mem_nhds h0] with y hy hys
    have hdiff : DifferentiableAt ℝ (fderiv ℝ u) y :=
      (hDu.contDiffAt (hs.mem_nhds hys)).differentiableAt (by simp)
    rw [← hy, fderiv_clm_apply hdiff (differentiableAt_const _)]
    simp
  -- tuples of basis vectors with every `b₀` after every `b₁`
  have hanti : ∀ (n : ℕ) (d : Fin n → Fin 2), Antitone d → iteratedFDeriv ℝ n u 0 (fun i => b (d i)) = 0 := by
    intro n d hd
    by_cases hall : ∀ i, d i = 1
    · have : (fun i => b (d i)) = fun _ => b 1 := funext fun i => by rw [hall i]
      rw [this]; exact line_zero hs h0 hu hline0 n
    push Not at hall
    obtain ⟨i0, hi0⟩ := hall
    have hi0' : d i0 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨d i0, rfl⟩ with h | h
      · exact h
      · exact absurd h hi0
    cases n with
    | zero => exact i0.elim0
    | succ m =>
      have hlast : d (last m) = 0 := le_antisymm (hi0' ▸ hd (le_last i0)) (Fin.zero_le _)
      by_cases hinit : ∀ i : Fin m, d (castSucc i) = 1
      · rw [iteratedFDeriv_succ_apply_right,
          ← iteratedFDeriv_apply_eval (hDu.contDiffAt (hs.mem_nhds h0))]
        have e1 : init (fun i => b (d i)) = fun _ => b 1 := funext fun i => by simp [init, hinit i]
        rw [e1]
        simp only [hlast]
        exact line_zero hs h0 hg1 hline1 m
      · push Not at hinit
        obtain ⟨j0, hj0⟩ := hinit
        cases m with
        | zero => exact j0.elim0
        | succ k =>
          have hj0' : d (castSucc j0) = 0 := by
            rcases Fin.exists_fin_two.mp ⟨d (castSucc j0), rfl⟩ with h | h
            · exact h
            · exact absurd h hj0
          have hpen : d (castSucc (last k)) = 0 :=
            le_antisymm (hj0' ▸ hd (castSucc_le_castSucc_iff.2 (le_last j0))) (Fin.zero_le _)
          rw [iteratedFDeriv_succ_succ_eq hs hu h0 k]
          simp only [hpen, hlast]
          rw [(hev.iteratedFDeriv ℝ k).self_of_nhds, hR]
          rfl
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro c
  simp only [ContinuousMultilinearMap.coe_coe, zero_apply, ContinuousMultilinearMap.toMultilinearMap_zero]
  let σ : Perm (Fin n) := Tuple.sort c * Fin.revPerm
  have hd : Antitone (c ∘ ⇑σ) := by
    have hσ : ⇑σ = ⇑(Tuple.sort c) ∘ ⇑(Fin.revPerm : Perm (Fin n)) := Perm.coe_mul _ _
    rw [hσ, ← Function.comp_assoc]
    exact (Tuple.monotone_sort c).comp_antitone (fun i j hij => Fin.rev_anti hij)
  rw [← iteratedFDeriv_comp_perm_of_contDiffOn hs n hu h0 (fun i => b (c i)) σ]
  exact hanti n _ hd

/-- The application shape: `u = f − 1` with `∂_{b₀}∂_{b₀} f = −K f` and `K` flat at `0`. General tool. -/
theorem jet_flat_warped {f K : E → ℝ} {s : Set E} (hs : IsOpen s) (h0 : (0 : E) ∈ s)
    (hf : ContDiffOn ℝ ∞ f s) (hK : ContDiffOn ℝ ∞ K s) (hKflat : ∀ n, iteratedFDeriv ℝ n K 0 = 0)
    (b : Module.Basis (Fin 2) ℝ E)
    (hline0 : ∀ᶠ t in 𝓝 (0 : ℝ), f (t • b 1) = 1)
    (hline1 : ∀ᶠ t in 𝓝 (0 : ℝ), fderiv ℝ f (t • b 1) (b 0) = 0)
    (heq : ∀ᶠ y in 𝓝 (0 : E), fderiv ℝ (fun z => fderiv ℝ f z (b 0)) y (b 0) = -(K y * f y)) (n : ℕ) :
    iteratedFDeriv ℝ n (fun y => f y - 1) 0 = 0 := by
  have hu : ContDiffOn ℝ ∞ (fun y => f y - 1) s := hf.sub contDiffOn_const
  have hD : fderiv ℝ (fun y => f y - 1) = fderiv ℝ f := funext fun y => fderiv_sub_const (1 : ℝ)
  refine jet_flat_of_line (R := fun y => -(K y * f y)) hs h0 hu b ?_ ?_ ?_ ?_ n
  · filter_upwards [hline0] with t ht; rw [ht, sub_self]
  · filter_upwards [hline1] with t ht; rw [hD, ht]
  · filter_upwards [heq] with y hy; rw [hD]; exact hy
  · intro m
    have := flat_mul hs h0 hK hf hKflat m
    show iteratedFDeriv ℝ m (-(fun y => K y * f y)) 0 = 0
    rw [iteratedFDeriv_neg_apply, this, neg_zero]

end TargetO.FlatJet

#print axioms TargetO.FlatJet.jet_flat_of_line
#print axioms TargetO.FlatJet.jet_flat_warped
