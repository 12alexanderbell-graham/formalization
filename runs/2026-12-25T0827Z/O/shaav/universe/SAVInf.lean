import Closure.SAVUnivGen
import Closure.FFUnivFieldLower

/-!
# ShaAV reader A across universes: the number field and its infinite places (row O176; general tool)

Run 2026-12-25T0827Z, pieces (s4) and (s5) of `runs/2026-12-25T0827Z/O/shaav/UNIVERSE_ROUTE.md`. Mathlib only.
* `small_numberField`: a number field in any universe is `Small.{0}` (countable: finite over `ℚ`);
  `instNumberFieldShrink`: its `Shrink` is a number field;
* `infEquiv e`: infinite places along `e : k₀ ≃+* k` (Mathlib's `InfinitePlace.comap`);
* `wabsE`, `continuous_wabsE`: `WithAbs` along `e` preserves the norm;
* **`cE e w : (infEquiv e w).Completion ≃+* w.Completion`**, compatible with `k₀ → k` (`cE_alg`), the `hF` of
  `SAVUnivGen`'s transports.
-/

universe w v u

open NumberField

namespace SAVUniv

/-- **A number field (any universe) is small.** -/
theorem small_numberField (k : Type u) [Field k] [NumberField k] : Small.{0} k := by
  have := FFUniv.countable_of_finite ℚ k
  exact Countable.toSmall k

attribute [local instance] small_numberField

/-- `Shrink` of a number field is a number field. -/
noncomputable instance instNumberFieldShrink (k : Type u) [Field k] [NumberField k] : NumberField (Shrink.{0} k) :=
  NumberField.of_ringEquiv k (Shrink.{0} k) (Shrink.ringEquiv.{0} k).symm

section Inf

variable {k₀ : Type v} {k : Type (max v w)} [Field k₀] [Field k] (e : k₀ ≃+* k)

/-- **Infinite places along `e`.** -/
def infEquiv : InfinitePlace k ≃ InfinitePlace k₀ where
  toFun w := w.comap e.toRingHom
  invFun w₀ := w₀.comap e.symm.toRingHom
  left_inv w := by
    change w.comap (e.toRingHom.comp e.symm.toRingHom) = w
    rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id k by ext; simp]
    rfl
  right_inv w₀ := by
    change w₀.comap (e.symm.toRingHom.comp e.toRingHom) = w₀
    rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id k₀ by ext; simp]
    rfl

variable (w : InfinitePlace k)

/-- `WithAbs` along `e`. -/
def wabsE : WithAbs (infEquiv.{w, v} e w).1 ≃+* WithAbs w.1 := WithAbs.congr _ _ e

theorem norm_wabsE (x : WithAbs (infEquiv.{w, v} e w).1) : ‖wabsE.{w, v} e w x‖ = ‖x‖ := rfl

theorem continuous_wabsE : Continuous (wabsE.{w, v} e w) :=
  (AddMonoidHomClass.isometry_of_norm (wabsE.{w, v} e w) (norm_wabsE.{w, v} e w)).continuous

theorem continuous_wabsE_symm : Continuous (wabsE.{w, v} e w).symm :=
  (AddMonoidHomClass.isometry_of_norm (wabsE.{w, v} e w).symm (fun y => by
    rw [← norm_wabsE.{w, v} e w, RingEquiv.apply_symm_apply])).continuous

/-- **Completions at corresponding infinite places.** -/
noncomputable def cE : (infEquiv.{w, v} e w).Completion ≃+* w.Completion :=
  (InfinitePlace.Completion.equiv _).trans ((UniformSpace.Completion.mapRingEquiv (wabsE.{w, v} e w)
    (continuous_wabsE.{w, v} e w) (continuous_wabsE_symm.{w, v} e w)).trans (InfinitePlace.Completion.equiv _).symm)

/-- **`cE` is compatible with `k₀ → k`.** -/
theorem cE_alg (a : k₀) :
    cE.{w, v} e w (algebraMap k₀ (infEquiv.{w, v} e w).Completion a) = algebraMap k w.Completion (e a) := by
  apply InfinitePlace.Completion.ext
  change UniformSpace.Completion.mapRingHom (wabsE.{w, v} e w).toRingHom (continuous_wabsE.{w, v} e w)
    ((WithAbs.toAbs _ a : WithAbs (infEquiv.{w, v} e w).1) : UniformSpace.Completion _) =
      ((WithAbs.toAbs _ (e a) : WithAbs w.1) : UniformSpace.Completion _)
  exact UniformSpace.Completion.mapRingHom_coe (f := (wabsE.{w, v} e w).toRingHom) (continuous_wabsE.{w, v} e w) _

end Inf

end SAVUniv
