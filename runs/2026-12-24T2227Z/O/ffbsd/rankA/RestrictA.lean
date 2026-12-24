import Readings.FFBSDA

/-!
# Every local Galois element restricts to a global one along reader A's local embedding (O176, piece (a5), general)

Run 2026-12-24T2227Z. For reader A's local embedding `e' : K^sep → K_v^sep` over `K` and any `τ ∈ Gal(K_v^sep/K_v)`,
some `σ ∈ Gal(K^sep/K)` satisfies `e'.Over σ τ` (**`exists_over`**): the image of `K^sep` is a normal extension of `K`
inside `K_v^sep` (`IsSepClosure.isGalois`), so `τ` maps it into itself (`AlgHom.fieldRange_of_normal`), and the
induced injective `K`-endomorphism of the algebraic extension `K^sep` is bijective (`Algebra.IsAlgebraic.algHom_bijective`).
So reader A's inertia group (restrictions of local inertia elements) is the image of the whole local inertia group.
Mathlib and reader A's definitions only, every universe.
-/

namespace FFBSDRestrictA

universe u

variable {K : Type u} [Field K]

/-- **Every `τ ∈ Gal(K_v^sep/K_v)` restricts, along reader A's local embedding, to some `σ ∈ Gal(K^sep/K)`.** -/
theorem exists_over {v : ReaderFFBSDA.Place K} (e' : ReaderFFBSDA.LocalEmb v) (τ : v.Galv) :
    ∃ σ : ReaderFFBSDA.GalK K, e'.Over σ τ := by
  letI : Algebra K v.Kvs := v.toKvs.toAlgebra
  have hfix : ∀ a : K, τ (v.toKvs a) = v.toKvs a := fun a => τ.commutes (v.toKv a)
  let f : ReaderFFBSDA.Ks K →ₐ[K] v.Kvs :=
    { e'.emb with commutes' := fun a => congrArg (fun φ => φ a) e'.hemb }
  let t : v.Kvs →ₐ[K] v.Kvs :=
    { τ.toRingEquiv.toRingHom with commutes' := fun a => hfix a }
  haveI hN : Normal K (IntermediateField.map f (⊤ : IntermediateField K (ReaderFFBSDA.Ks K))) :=
    Normal.of_algEquiv (IntermediateField.topEquiv.symm.trans (IntermediateField.equivMap ⊤ f))
  have hE := AlgHom.fieldRange_of_normal
    (t.comp (IntermediateField.map f (⊤ : IntermediateField K (ReaderFFBSDA.Ks K))).val)
  have hmem : ∀ y : ReaderFFBSDA.Ks K, ∃ z, f z = τ (f y) := by
    intro y
    have h1 : τ (f y) ∈
        (t.comp (IntermediateField.map f (⊤ : IntermediateField K (ReaderFFBSDA.Ks K))).val).fieldRange :=
      ⟨⟨f y, ⟨y, trivial, rfl⟩⟩, rfl⟩
    rw [hE] at h1
    obtain ⟨z, -, hz⟩ := h1
    exact ⟨z, hz⟩
  choose s hs using hmem
  have hinj : Function.Injective f := f.toRingHom.injective
  let sA : ReaderFFBSDA.Ks K →ₐ[K] ReaderFFBSDA.Ks K :=
    { toFun := s
      map_one' := hinj (by rw [hs, map_one, map_one])
      map_mul' := fun a b => hinj (by rw [hs, map_mul, map_mul, map_mul, hs, hs])
      map_zero' := hinj (by rw [hs, map_zero, map_zero])
      map_add' := fun a b => hinj (by rw [hs, map_add, map_add, map_add, hs, hs])
      commutes' := fun a => hinj (by rw [hs, AlgHom.commutes]; exact hfix a) }
  exact ⟨AlgEquiv.ofBijective sA (Algebra.IsAlgebraic.algHom_bijective sA), fun y => hs y⟩

end FFBSDRestrictA
