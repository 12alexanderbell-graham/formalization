import Mathlib

/-!
# A valuation-preserving ring map of valued rings is uniformly continuous (general tool, Mathlib only)

Run 2026-12-24T1627Z, piece (t2) of `runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`: Mathlib at the pin proves
uniform continuity of `WithVal.congr` only for two equivalent valuations on one ring
(`Valuation.IsEquiv.uniformContinuous_congr`). **`uniformContinuous_map`**: for rings `R`, `S` with valuations `v`,
`w` into the same group with zero and a ring map `f` with `w ∘ f = v`, `WithVal.map v w f` is uniformly continuous;
**`completionEquiv`**: for a ring isomorphism, the completions are isomorphic as rings, compatibly with `f`.
-/

namespace FFCurveFin

open MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀ WithVal

variable {R S : Type*} [Ring R] [Ring S] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]

theorem uniformContinuous_map (v : Valuation R Γ₀) (w : Valuation S Γ₀) (f : R →+* S)
    (hf : ∀ a, w (f a) = v a) (hsurj : Function.Surjective f) : UniformContinuous (WithVal.map v w f) := by
  refine uniformContinuous_of_continuousAt_zero _ ?_
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero _ _).tendsto_iff
    (Valued.hasBasis_nhds_zero _ _), true_and, forall_const]
  intro γ
  obtain ⟨r, s, hr₀, hs₀, hr⟩ := Valuation.exists_div_eq_of_unit Valued.v γ
  obtain ⟨r', hr'⟩ := hsurj r.ofVal
  obtain ⟨s', hs'⟩ := hsurj s.ofVal
  have hvr : 0 < v r' := by rw [← hf, hr']; exact hr₀
  have hvs : 0 < v s' := by rw [← hf, hs']; exact hs₀
  have hvs' : 0 < (Valued.v : Valuation (WithVal v) Γ₀).restrict (toVal v s') :=
    (Valuation.restrict_pos_iff _ _).mpr hvs
  have hvr' : 0 < (Valued.v : Valuation (WithVal v) Γ₀).restrict (toVal v r') :=
    (Valuation.restrict_pos_iff _ _).mpr hvr
  refine ⟨.mk0 ((Valued.v : Valuation (WithVal v) Γ₀).restrict (toVal v r') /
    (Valued.v : Valuation (WithVal v) Γ₀).restrict (toVal v s')) (div_ne_zero hvr'.ne' hvs'.ne'), fun x hx => ?_⟩
  simp only [Units.val_mk0, Set.mem_ofPred_eq] at hx ⊢
  rw [lt_div_iff₀ hvs', ← map_mul, Valuation.restrict_lt_iff] at hx
  rw [← hr, lt_div_iff₀ ((Valuation.restrict_pos_iff _ _).mpr hs₀), ← map_mul, Valuation.restrict_lt_iff]
  change w (f x.ofVal * s.ofVal) < w r.ofVal
  rw [← hr', ← hs', ← map_mul, hf, hf]
  exact hx

universe u

variable {K L : Type u} [Field K] [Field L]

/-- **Completions along a valuation-preserving ring isomorphism.** -/
noncomputable def completionEquiv (v : Valuation K Γ₀) (w : Valuation L Γ₀) (f : K ≃+* L)
    (hf : ∀ a, w (f a) = v a) : v.Completion ≃+* w.Completion :=
  have hφ := (uniformContinuous_map v w f.toRingHom hf f.surjective).continuous
  have hψ := (uniformContinuous_map w v f.symm.toRingHom (fun a => by
    rw [← hf]; simp) f.symm.surjective).continuous
  { UniformSpace.Completion.mapRingHom _ hφ with
    invFun := UniformSpace.Completion.mapRingHom _ hψ
    left_inv := fun x => by
      refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ continuous_id) fun a => ?_
      · simp only [UniformSpace.Completion.mapRingHom_apply]
        exact UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map
      · simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, UniformSpace.Completion.mapRingHom_coe]
        congr 1
        simp [WithVal.map_apply]
    right_inv := fun x => by
      refine UniformSpace.Completion.induction_on x (isClosed_eq ?_ continuous_id) fun a => ?_
      · simp only [UniformSpace.Completion.mapRingHom_apply]
        exact UniformSpace.Completion.continuous_map.comp UniformSpace.Completion.continuous_map
      · simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, UniformSpace.Completion.mapRingHom_coe]
        congr 1
        simp [WithVal.map_apply] }

/-- `completionEquiv` extends `f`. -/
theorem completionEquiv_coe (v : Valuation K Γ₀) (w : Valuation L Γ₀) (f : K ≃+* L)
    (hf : ∀ a, w (f a) = v a) (a : K) :
    completionEquiv v w f hf (WithVal.toVal v a : v.Completion) = (WithVal.toVal w (f a) : w.Completion) :=
  UniformSpace.Completion.mapRingHom_coe (uniformContinuous_map v w f.toRingHom hf f.surjective).continuous _

end FFCurveFin
