import Readings.FFBSDB

/-!
# P4-iii, reader side: reader B's local triviality as a coboundary in any separably closed field over `K_x`

Run 2026-12-24T0427Z, O176 FunctionFieldBSD (`runs/2026-12-24T0227Z/O/ffbsd/ROUTE.md`, piece P4-iii). Reader B's
`LocallyTrivial D AB σ x f` is relational (`∃ m ∈ A(K_x^sep), ∀ h g, σ_x ∘ g = h ∘ σ_x → ptMap σ_x (f g) = h·m − m`).
OpenAI's local condition is a coboundary in its local stalk, a separable closure `O'` of its own local field. This module
moves reader B's condition into ANY separably closed field `O'` over `K_x` (general tools, no OpenAI objects):

* `FFBSDLand.lift`, **`exists_conj`** (Mathlib only): a separable normal `Lx/Kx` embeds in any separably closed `O'` over
  `Kx`, and every automorphism of `O'` over an intermediate field `F ⊇ Kx` restricts to an automorphism `h` of `Lx`
  with `lift ∘ h = τ ∘ lift`;
* `specMap_comp`, `ptMap_comp`: functoriality of reader B's points;
* **`coboundary_of_locallyTrivial`**: for any `K`-embedding `ψ' : K_x^sep → O'`, reader B's local triviality at `x`
  gives `m' ∈ A(O')` with `ptMap (ψ' ∘ σ_x) (f g) = τ·m' − m'` for every `τ ∈ Aut(O'/K)`, `h ∈ G_{K_x}` with
  `ψ' ∘ h = τ ∘ ψ'`, and `g ∈ G_K` with `ψ' ∘ σ_x ∘ g = τ ∘ ψ' ∘ σ_x`.
-/

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory ReaderFFBSDB

noncomputable section

namespace FFBSDLand

section Field

variable {Kx F O' Lx : Type*} [Field Kx] [Field F] [Field O'] [Field Lx] [Algebra Kx F] [Algebra F O']
  [Algebra Kx O'] [IsScalarTower Kx F O'] [IsSepClosed O'] [Algebra Kx Lx] [Algebra.IsSeparable Kx Lx]

variable (Kx Lx O') in
/-- An embedding of a separable extension into a separably closed field. -/
def lift : Lx →ₐ[Kx] O' := IsSepClosed.lift

/-- **Restriction of automorphisms along `lift`.** -/
theorem exists_conj [Normal Kx Lx] (τ : O' ≃ₐ[F] O') :
    ∃ h : Lx ≃ₐ[Kx] Lx, ∀ z, lift Kx O' Lx (h z) = τ (lift Kx O' Lx z) := by
  let _ : Algebra Lx O' := (lift Kx O' Lx).toRingHom.toAlgebra
  have _ : IsScalarTower Kx Lx O' :=
    IsScalarTower.of_algebraMap_eq (fun a => ((lift Kx O' Lx).commutes a).symm)
  exact ⟨(τ.restrictScalars Kx).restrictNormal Lx,
    fun z => AlgEquiv.restrictNormal_commutes (τ.restrictScalars Kx) Lx z⟩

end Field

section Points

universe u

variable {K : Type u} [Field K] (AB : AbelianVariety K)
variable {L L' L'' : Type u} [CommRing L] [CommRing L'] [CommRing L''] [Algebra K L] [Algebra K L']
  [Algebra K L'']

theorem specMap_comp (a : L →ₐ[K] L') (b : L' →ₐ[K] L'') :
    specMap (b.comp a) = specMap b ≫ specMap a := by
  ext : 1
  simp only [specMap, Over.homMk_left, Over.comp_left]
  rw [← Spec.map_comp]
  rfl

theorem ptMap_comp (a : L →ₐ[K] L') (b : L' →ₐ[K] L'') (P : AP AB L) :
    ptMap AB (b.comp a) P = ptMap AB b (ptMap AB a P) := by
  change Additive.ofMul (specMap (b.comp a) ≫ P.toMul) = Additive.ofMul (specMap b ≫ specMap a ≫ P.toMul)
  rw [specMap_comp, Category.assoc]

theorem ptMap_congr {a b : L →ₐ[K] L'} (h : a = b) (P : AP AB L) : ptMap AB a P = ptMap AB b P := by
  subst h; rfl

end Points

/-- **Reader B's local triviality as a coboundary in any field `O'` receiving `K_x^sep`.** -/
theorem coboundary_of_locallyTrivial (D : CurveData.{0}) (AB : AbelianVariety D.K)
    (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x) (x : D.Place) (f : GK D → AP AB (Ksep D))
    {O' : Type} [Field O'] [Algebra D.K O'] (ψ' : Lx D x →ₐ[D.K] O')
    (hlt : LocallyTrivial D AB σ x f) :
    ∃ m' : AP AB O', ∀ (τ : O' ≃ₐ[D.K] O') (h : Gx D x) (g : GK D),
      (∀ z, ψ' (h z) = τ (ψ' z)) → (∀ y, ψ' (σ x (g y)) = τ (ψ' (σ x y))) →
      ptMap AB (ψ'.comp (σ x)) (f g) = ptMap AB τ.toAlgHom m' - m' := by
  obtain ⟨m, hm⟩ := hlt
  refine ⟨ptMap AB ψ' m, fun τ h g hh hg => ?_⟩
  have key : ∀ y, σ x (g y) = h (σ x y) := fun y =>
    ψ'.toRingHom.injective (by
      change ψ' (σ x (g y)) = ψ' (h (σ x y))
      rw [hg, hh])
  have e := hm h g key
  have hc : ψ'.comp (Gx.toAut D x h).toAlgHom = τ.toAlgHom.comp ψ' := AlgHom.ext fun z => hh z
  rw [ptMap_comp, e, map_sub]
  congr 1
  change ptMap AB ψ' (ptMap AB (Gx.toAut D x h).toAlgHom m) = _
  rw [← ptMap_comp, ptMap_congr AB hc, ptMap_comp]

end FFBSDLand
