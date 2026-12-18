import Mathlib

/-!
# A variation of solutions of an autonomous ODE solves the linearized ODE (general tool)

Run 2026-12-18T2227Z. If `Z : ℝ × ℝ → V` is `C^∞` at `(0, t)` and every curve `t' ↦ Z (s, t')` near
`(0, t)` solves `x' = Φ x`, then `w t' := ∂_s Z (0, t')` has derivative `DΦ(Z (0,t)) (w t)` at `t`
(symmetry of the mixed second derivative). General tool, used for O143's Jacobi fields.
-/

open scoped Topology ContDiff

namespace MixedODE

theorem mixed_ode {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Z : ℝ × ℝ → V} {Φ : V → V}
    {t : ℝ} (hZ : ContDiffAt ℝ ∞ Z (0, t)) (hΦ : DifferentiableAt ℝ Φ (Z (0, t)))
    (hode : ∀ᶠ p in 𝓝 ((0 : ℝ), t), HasDerivAt (fun t' => Z (p.1, t')) (Φ (Z p)) p.2) :
    HasDerivAt (fun t' => fderiv ℝ Z (0, t') (1, 0))
      (fderiv ℝ Φ (Z (0, t)) (fderiv ℝ Z (0, t) (1, 0))) t := by
  have hZ2 : ContDiffAt ℝ 2 Z (0, t) := hZ.of_le (by norm_cast)
  have hZd : ∀ᶠ p in 𝓝 ((0 : ℝ), t), DifferentiableAt ℝ Z p :=
    (hZ2.eventually (by simp)).mono fun p hp => hp.differentiableAt (by norm_num)
  have hG : (fun p => fderiv ℝ Z p (0, 1)) =ᶠ[𝓝 ((0 : ℝ), t)] (fun p => Φ (Z p)) := by
    filter_upwards [hode, hZd] with p hp hd
    have he : HasDerivAt (fun t' : ℝ => ((p.1, t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h1 := hd.hasFDerivAt.comp_hasDerivAt p.2 (by simpa using he)
    exact h1.unique hp
  have hFF : DifferentiableAt ℝ (fderiv ℝ Z) (0, t) :=
    (hZ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he0 : HasDerivAt (fun t' : ℝ => (((0 : ℝ), t') : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have hw : HasDerivAt (fun t' => fderiv ℝ Z (0, t') (1, 0))
      (fderiv ℝ (fderiv ℝ Z) (0, t) (0, 1) (1, 0)) t := by
    have h2 := hFF.hasFDerivAt.comp_hasDerivAt t he0
    have h3 := h2.clm_apply (hasDerivAt_const t ((1 : ℝ), (0 : ℝ)))
    simpa using h3
  have hsym := (hZ.isSymmSndFDerivAt (by simp)) ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ))
  have happ : fderiv ℝ (fun p => fderiv ℝ Z p (0, 1)) (0, t) (1, 0) =
      fderiv ℝ (fderiv ℝ Z) (0, t) (1, 0) (0, 1) := by
    rw [fderiv_clm_apply hFF (differentiableAt_const _)]
    simp
  have hcomp : fderiv ℝ (fun p => fderiv ℝ Z p (0, 1)) (0, t) =
      (fderiv ℝ Φ (Z (0, t))).comp (fderiv ℝ Z (0, t)) := by
    rw [hG.fderiv_eq]
    exact fderiv_comp (0, t) hΦ (hZd.self_of_nhds)
  rw [hsym, ← happ, hcomp] at hw
  simpa using hw

end MixedODE

#print axioms MixedODE.mixed_ode
