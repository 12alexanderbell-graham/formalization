import Mathlib

/-! # Symmetry of the iterated derivative of a C^∞ map over ℝ (run 2026-12-18T0227Z, general tool)

Step (ii) of the O83 flat-jet route (`runs/2026-12-18T0027Z/O/flatjet/PLAN.md`). Mathlib (here and at OpenAI's
pin d13f23b) proves that `iteratedFDeriv 𝕜 n f x` is symmetric only for analytic `f`
(`ContDiffAt.iteratedFDeriv_comp_perm` needs `ContDiffAt 𝕜 ω f x`) and, for `n = 2`, for `C²` maps
(`ContDiffAt.isSymmSndFDerivAt`). This file proves it for every `n` and every map that is `C^∞` on an open set,
over `ℝ`.

Proof, by induction on `n`, for every such `f` at once: the permutations `σ` with
`Dⁿ⁺¹f(x)(v ∘ σ) = Dⁿ⁺¹f(x)(v)` for all `v` form a subgroup. It contains every swap of two arguments other than the
last (write `Dⁿ⁺¹f(x)(v) = Dⁿ(y ↦ Df(y)(v_last))(x)(init v)` and use the induction hypothesis for
`y ↦ Df(y)(v_last)`), and the swap of the last two arguments (write
`Dⁿ⁺²f(x)(v) = Dⁿ(y ↦ D²f(y)(a)(b))(x)(…)` and use the symmetry of `D²f(y)` for `y` near `x`). Every other swap is
a conjugate of these, and swaps generate the symmetric group (`Equiv.Perm.closure_isSwap`). -/

namespace TargetO.FlatJet

open scoped ContDiff Topology
open Equiv Fin

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Evaluating a family of continuous linear maps at a fixed vector commutes with iterated differentiation.
General tool. -/
theorem iteratedFDeriv_apply_eval {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {h : E → (E →L[ℝ] G)} {x : E} (hh : ContDiffAt ℝ ∞ h x) (w : E) (k : ℕ) (u : Fin k → E) :
    iteratedFDeriv ℝ k (fun y => h y w) x u = iteratedFDeriv ℝ k h x u w := by
  have : (fun y => h y w) = (ContinuousLinearMap.apply ℝ G w) ∘ h := rfl
  rw [this, ContinuousLinearMap.iteratedFDeriv_comp_left _ hh (by exact_mod_cast le_top)]
  rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem init_comp_swap_castSucc {n : ℕ} (v : Fin (n + 1) → E) (i j : Fin n) :
    init (v ∘ swap (castSucc i) (castSucc j)) = init v ∘ swap i j := by
  funext l
  simp [init, (castSucc_injective n).swap_apply]

/-- The `n`-th iterated derivative of a map that is `C^∞` on an open set is symmetric there. General tool. -/
theorem iteratedFDeriv_comp_perm_of_contDiffOn {s : Set E} (hs : IsOpen s) :
    ∀ (n : ℕ) {f : E → F}, ContDiffOn ℝ ∞ f s → ∀ {x : E}, x ∈ s →
      ∀ (v : Fin n → E) (σ : Perm (Fin n)),
        iteratedFDeriv ℝ n f x (v ∘ σ) = iteratedFDeriv ℝ n f x v := by
  intro n
  induction n with
  | zero =>
    intro f _ x _ v σ
    congr 1; funext i; exact i.elim0
  | succ n ih =>
    intro f hf x hx
    -- smoothness facts
    have hDf : ContDiffOn ℝ ∞ (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by simp)
    have hDfw : ∀ w : E, ContDiffOn ℝ ∞ (fun y => fderiv ℝ f y w) s := fun w =>
      (ContinuousLinearMap.apply ℝ F w).contDiff.comp_contDiffOn hDf
    -- (a) swaps of two arguments other than the last
    have ha : ∀ (i j : Fin n) (v : Fin (n + 1) → E),
        iteratedFDeriv ℝ (n + 1) f x (v ∘ swap (castSucc i) (castSucc j)) =
          iteratedFDeriv ℝ (n + 1) f x v := by
      intro i j v
      rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right, init_comp_swap_castSucc]
      have hl : (v ∘ swap (castSucc i) (castSucc j)) (last n) = v (last n) := by
        simp [swap_apply_of_ne_of_ne (castSucc_ne_last i).symm (castSucc_ne_last j).symm]
      rw [hl, ← iteratedFDeriv_apply_eval (hDf.contDiffAt (hs.mem_nhds hx)),
        ← iteratedFDeriv_apply_eval (hDf.contDiffAt (hs.mem_nhds hx))]
      exact ih (hDfw _) hx _ _
    -- the invariance subgroup
    let H : Subgroup (Perm (Fin (n + 1))) :=
      { carrier := {σ | ∀ v, iteratedFDeriv ℝ (n + 1) f x (v ∘ σ) = iteratedFDeriv ℝ (n + 1) f x v}
        mul_mem' := by
          intro σ τ hσ hτ v
          show iteratedFDeriv ℝ (n + 1) f x (v ∘ ⇑(σ * τ)) = iteratedFDeriv ℝ (n + 1) f x v
          rw [Perm.coe_mul, ← Function.comp_assoc, hτ, hσ]
        one_mem' := by intro v; rfl
        inv_mem' := by
          intro σ hσ v
          have e : (v ∘ ⇑σ⁻¹) ∘ ⇑σ = v := by funext i; simp
          show iteratedFDeriv ℝ (n + 1) f x (v ∘ ⇑σ⁻¹) = iteratedFDeriv ℝ (n + 1) f x v
          rw [← hσ (v ∘ ⇑σ⁻¹), e] }
    have hsw : ∀ a b : Fin (n + 1), a ≠ b → swap a b ∈ H := by
      cases n with
      | zero => intro a b hab; exact absurd (Fin.ext (by have := a.isLt; have := b.isLt; omega)) hab
      | succ k =>
        -- (b) the swap of the last two arguments
        have hb : swap (castSucc (last k)) (last (k + 1)) ∈ H := by
          intro v
          have hD2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ f)) s := hDf.fderiv_of_isOpen hs (by simp)
          have hsymm : ∀ a b : E, (fun y => fderiv ℝ (fderiv ℝ f) y a b) =ᶠ[𝓝 x]
              fun y => fderiv ℝ (fderiv ℝ f) y b a := by
            intro a b
            filter_upwards [hs.mem_nhds hx] with y hy
            exact (hf.contDiffAt (hs.mem_nhds hy)).isSymmSndFDerivAt (by simp) a b
          have hD2a : ∀ a : E, ContDiffAt ℝ ∞ (fun y => fderiv ℝ (fderiv ℝ f) y a) x := fun a => by
            show ContDiffAt ℝ ∞ ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a) ∘ fderiv ℝ (fderiv ℝ f)) x
            exact ((ContinuousLinearMap.apply ℝ (E →L[ℝ] F) a).contDiff.comp_contDiffOn hD2).contDiffAt
              (hs.mem_nhds hx)
          have hD2x : ContDiffAt ℝ ∞ (fderiv ℝ (fderiv ℝ f)) x := hD2.contDiffAt (hs.mem_nhds hx)
          -- D^{k+2} f x v = D^k (y ↦ D²f y (v k) (v (k+1))) x (init (init v))
          have expand : ∀ w : Fin (k + 2) → E, iteratedFDeriv ℝ (k + 2) f x w =
              iteratedFDeriv ℝ k (fun y => fderiv ℝ (fderiv ℝ f) y (w (castSucc (last k))) (w (last (k + 1))))
                x (init (init w)) := by
            intro w
            rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_succ_apply_right,
              ← iteratedFDeriv_apply_eval hD2x, ← iteratedFDeriv_apply_eval (hD2a _)]
            rfl
          rw [expand, expand]
          have e1 : init (init (v ∘ swap (castSucc (last k)) (last (k + 1)))) = init (init v) := by
            funext l
            simp only [init, Function.comp_apply]
            rw [swap_apply_of_ne_of_ne]
            · exact fun h => (castSucc_lt_last l).ne (castSucc_injective _ h)
            · exact (castSucc_lt_last _).ne
          have e2 : (v ∘ swap (castSucc (last k)) (last (k + 1))) (castSucc (last k)) = v (last (k + 1)) := by
            simp
          have e3 : (v ∘ swap (castSucc (last k)) (last (k + 1))) (last (k + 1)) = v (castSucc (last k)) := by
            simp
          rw [e1, e2, e3, (hsymm _ _).iteratedFDeriv ℝ k |>.self_of_nhds]
        intro a b hab
        -- reduce to `b` the larger index
        wlog hlt : a < b generalizing a b
        · rw [swap_comm]; exact this b a hab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
        by_cases hbl : b = last (k + 1)
        · subst hbl
          by_cases hak : a = castSucc (last k)
          · subst hak; exact hb
          · -- swap a last = swap k last * swap a k * swap k last
            have ha' : a ≠ last (k + 1) := hab
            obtain ⟨a', rfl⟩ := exists_castSucc_eq.2 ha'
            have hk : a' ≠ last k := fun h => hak (h ▸ rfl)
            have key := swap_mul_swap_mul_swap (x := castSucc a') (y := castSucc (last k)) (z := last (k + 1))
              hak (castSucc_ne_last a')
            rw [swap_comm, ← key]
            refine H.mul_mem (H.mul_mem hb ?_) hb
            exact fun v => ha a' (last k) v
        · obtain ⟨b', rfl⟩ := exists_castSucc_eq.2 hbl
          obtain ⟨a', rfl⟩ := exists_castSucc_eq.2 (ne_last_of_lt hlt)
          exact fun v => ha a' b' v
    have htop : Subgroup.closure {σ : Perm (Fin (n + 1)) | σ.IsSwap} ≤ H := by
      rw [Subgroup.closure_le]
      rintro σ ⟨a, b, hab, rfl⟩
      exact hsw a b hab
    rw [Perm.closure_isSwap] at htop
    intro v σ
    exact htop (Subgroup.mem_top σ) v

end TargetO.FlatJet

#print axioms TargetO.FlatJet.iteratedFDeriv_comp_perm_of_contDiffOn
