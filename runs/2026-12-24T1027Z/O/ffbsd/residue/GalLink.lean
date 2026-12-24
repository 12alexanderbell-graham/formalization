import Closure.FFBSDResidue

/-!
# Reader B's local Galois group against OpenAI's, with inertia and Frobenius matched

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route pieces (c) and (d) of
`../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md`.

General part (any fields, Mathlib only): for `F ⊂ L ⊂ E` with `L/F` Galois (reader B: `L = F^{sep}`) and `E/F`
normal, and a field `K'` between `F` and `E` that `F` maps ONTO (OpenAI's `v.K`, reached from reader B's `D.Kv x`
through `FFBSDCurve.psiEquiv`):

* `gal_up`: every `g : Gal(L/F)` extends to some `σ : Gal(E/K')` (`AlgEquiv.liftNormal`);
* `gal_down`: every `σ : Gal(E/K')` restricts to some `g : Gal(L/F)` (`AlgEquiv.restrictNormal`).

Instance (reader B's place `x`, OpenAI's `v = vOf D x`, `Ω = AlgebraicClosure v.K`):

* `iota x : Lx D x →ₐ[D.Kv x] Ω` (Mathlib's `IsAlgClosed.lift`, `D.Kv x` acting on `Ω` through `psi`);
* `iota_integral`: reader B's integral elements (`InB`) go to integral elements over OpenAI's `v.Ô`;
* **`up`**: for every `g : Gx D x` there is `σ : Gal v.K` with `σ ∘ ι = ι ∘ g`, and then
  `IsInertia D x g ↔ inertia σ` and `IsGeomFrob D x g ↔ geomFrob v.q σ`;
* **`down`**: for every `σ : Gal v.K` there is `g : Gx D x` with the same relation and equivalences;
* **`exists_geomFrob_iff`**: reader B has a geometric Frobenius at `x` iff OpenAI has one at `v`.
-/

open Polynomial OAI.AlgebraicGeometry.FunctionFieldBSD LocalPoly

noncomputable section

namespace FFBSDGalLink

section General

variable {F K' L E : Type*} [Field F] [Field K'] [Field L] [Field E]
  [Algebra F K'] [Algebra K' E] [Algebra F E] [IsScalarTower F K' E]
  [Algebra F L] [Algebra L E] [IsScalarTower F L E]

/-- An `F`-automorphism of `E` is `K'`-linear when `F` maps onto `K'`. -/
def toK' (hs : Function.Surjective (algebraMap F K')) (τ : E ≃ₐ[F] E) : E ≃ₐ[K'] E :=
  { τ with
    commutes' := fun c => by
      obtain ⟨a, rfl⟩ := hs c
      rw [← IsScalarTower.algebraMap_apply]
      exact τ.commutes a }

theorem toK'_apply (hs : Function.Surjective (algebraMap F K')) (τ : E ≃ₐ[F] E) (e : E) :
    toK' hs τ e = τ e := rfl

/-- **Up**: every automorphism of `L/F` extends to an automorphism of `E/K'`. -/
theorem gal_up [Normal F E] (hs : Function.Surjective (algebraMap F K')) (g : L ≃ₐ[F] L) :
    ∃ σ : E ≃ₐ[K'] E, ∀ y : L, σ (algebraMap L E y) = algebraMap L E (g y) :=
  ⟨toK' hs (g.liftNormal E), fun y => by rw [toK'_apply, AlgEquiv.liftNormal_commutes]⟩

/-- **Down**: every automorphism of `E/K'` restricts to an automorphism of `L/F`. -/
theorem gal_down [Normal F L] (σ : E ≃ₐ[K'] E) :
    ∃ g : L ≃ₐ[F] L, ∀ y : L, σ (algebraMap L E y) = algebraMap L E (g y) :=
  ⟨(σ.restrictScalars F).restrictNormal L, fun y => by
    rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply]⟩

end General

open ReaderFFBSDB FFBSDCurve FFBSDResidue

variable {D : CurveData.{0}} (x : D.Place)

/-- `D.Kv x` acting on OpenAI's `v.K` through `psi`. -/
abbrev algK : Algebra (D.Kv x) (vOf D x).K := (psi x).toAlgebra

attribute [local instance] algK

/-- (`D.Kv x` acts on `AlgebraicClosure v.K` by Mathlib's instance through `algK`.) -/
example : IsScalarTower (D.Kv x) (vOf D x).K (AlgebraicClosure (vOf D x).K) := inferInstance

theorem algK_surjective : Function.Surjective (algebraMap (D.Kv x) (vOf D x).K) := psi_surjective x

instance algebraicΩ : Algebra.IsAlgebraic (D.Kv x) (AlgebraicClosure (vOf D x).K) := by
  refine ⟨fun e => (IsIntegral.isAlgebraic ?_)⟩
  obtain ⟨p, hp, he⟩ := Algebra.IsIntegral.isIntegral (R := (vOf D x).K) e
  refine ⟨p.map (psiEquiv x).symm.toRingHom, hp.map _, ?_⟩
  rw [eval₂_map]
  convert he using 2
  ext c
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply (D.Kv x) (vOf D x).K]
  change algebraMap (vOf D x).K _ (psi x ((psiEquiv x).symm c)) = _
  rw [← psiEquiv_apply, RingEquiv.apply_symm_apply]

instance normalΩ : Normal (D.Kv x) (AlgebraicClosure (vOf D x).K) :=
  haveI : IsAlgClosure (D.Kv x) (AlgebraicClosure (vOf D x).K) := ⟨inferInstance, inferInstance⟩
  inferInstance

/-- Reader B's `K_v^{sep}` inside OpenAI's `AlgebraicClosure v.K`, over `D.Kv x`. -/
def iota : Lx D x →ₐ[D.Kv x] AlgebraicClosure (vOf D x).K := IsAlgClosed.lift

/-- `Lx` acting on `Ω` through `iota`. -/
abbrev algL : Algebra (Lx D x) (AlgebraicClosure (vOf D x).K) := (iota x).toRingHom.toAlgebra

attribute [local instance] algL

instance towerL : IsScalarTower (D.Kv x) (Lx D x) (AlgebraicClosure (vOf D x).K) :=
  IsScalarTower.of_algebraMap_eq (fun a => ((iota x).commutes a).symm)

variable {x}

/-- `iota` carries reader B's integral elements to elements integral over OpenAI's `v.Ô`. -/
theorem iota_integral (y : Lx D x) (hy : InB D x y) : IsIntegral (vOf D x).Ô (iota x y) := by
  have h1 := hy.map (iota x).toRingHom
  have e : (iota x).toRingHom.comp (intHom D x) =
      (algebraMap (vOf D x).Ô (AlgebraicClosure (vOf D x).K)).comp
        ((thetaB x).comp (RingHom.id ((D.hv x).adicCompletionIntegers D.K))) := by
    ext a
    change iota x (algebraMap (D.Kv x) (Lx D x) a.1) = _
    rw [(iota x).commutes, IsScalarTower.algebraMap_apply (D.Kv x) (vOf D x).K, RingHom.comp_apply,
      IsScalarTower.algebraMap_apply (vOf D x).Ô (vOf D x).K (AlgebraicClosure (vOf D x).K)]
    exact congrArg (algebraMap (vOf D x).K (AlgebraicClosure (vOf D x).K)) (psi_integers x ⟨a.1, a.2⟩)
  rw [e] at h1
  exact h1.of_comp

theorem iota_injective : Function.Injective (iota x) := (iota x).toRingHom.injective

/-- **Up**: every `g` of reader B extends to some `σ : Gal v.K`, matching inertia and Frobenius. -/
theorem up (g : Gx D x) : ∃ σ : Gal (vOf D x).K, (∀ y, σ (iota x y) = iota x (g y)) ∧
    (IsInertia D x g ↔ inertia σ) ∧ (IsGeomFrob D x g ↔ geomFrob (vOf D x).q σ) := by
  obtain ⟨σ, hσ⟩ := gal_up (K' := (vOf D x).K) (E := AlgebraicClosure (vOf D x).K) (algK_surjective x) g
  exact ⟨σ, hσ, isInertia_iff (iota x).toRingHom iota_integral g σ hσ,
    isGeomFrob_iff (iota x).toRingHom iota_integral g σ hσ⟩

/-- **Down**: every `σ : Gal v.K` restricts to some `g` of reader B, matching inertia and Frobenius. -/
theorem down (σ : Gal (vOf D x).K) : ∃ g : Gx D x, (∀ y, σ (iota x y) = iota x (g y)) ∧
    (IsInertia D x g ↔ inertia σ) ∧ (IsGeomFrob D x g ↔ geomFrob (vOf D x).q σ) := by
  obtain ⟨g, hg⟩ := gal_down (F := D.Kv x) (L := Lx D x) σ
  exact ⟨g, hg, isInertia_iff (iota x).toRingHom iota_integral g σ hg,
    isGeomFrob_iff (iota x).toRingHom iota_integral g σ hg⟩

/-- **Reader B has a geometric Frobenius at `x` iff OpenAI has one at `v`.** -/
theorem exists_geomFrob_iff : (∃ g : Gx D x, IsGeomFrob D x g) ↔ ∃ σ : Gal (vOf D x).K, geomFrob (vOf D x).q σ := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨σ, -, -, h⟩ := up g
    exact ⟨σ, h.mp hg⟩
  · rintro ⟨σ, hσ⟩
    obtain ⟨g, -, -, h⟩ := down σ
    exact ⟨g, h.mpr hσ⟩

end FFBSDGalLink
