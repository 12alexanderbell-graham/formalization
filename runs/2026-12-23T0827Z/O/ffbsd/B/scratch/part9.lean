
attribute [instance] LieStr.mod

section NeronLie
variable {D : CurveData.{u}} {A : AbelianVariety D.K} (N : NeronModel D A) (x : D.Place)

/-- `a + bε ↦ φ a + φ b ε`. -/
noncomputable def dualMapHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) :
    DualNumber R →+* DualNumber S where
  toFun a := TrivSqZeroExt.inl (φ a.fst) + TrivSqZeroExt.inr (φ a.snd)
  map_one' := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp [add_add_add_comm]
  map_mul' a b := by
    ext <;> simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, mul_add, add_mul, mul_comm] <;> ring

/-- `Spec S → Spec 𝒪_{C,x} → C`. -/
noncomputable def ocStr {S : Type u} [CommRing S] (s : D.R x →+* S) : Over D.C :=
  Over.mk (Spec.map (CommRingCat.ofHom s) ≫ D.C.fromSpecStalk x.1)

/-- the structure map `Spec R → Spec R[ε]` induced by `ε ↦ 0`. -/
noncomputable def redOC : ocStr x (RingHom.id (D.R x)) ⟶ ocStr x (TrivSqZeroExt.inlHom (D.R x) (D.R x)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom (D.R x) (D.R x) (D.R x)).toRingHom)) (by
    simp only [ocStr, Over.mk_hom, ← Category.assoc, ← Spec.map_comp]
    congr 2)


/-- the generic fibre `Spec K[ε] → Spec R[ε]`, over `C`. -/
noncomputable def genOC :
    (Over.map (genMor D)).obj (specOver D.K (DualNumber D.K)) ⟶
      ocStr x (TrivSqZeroExt.inlHom (D.R x) (D.R x)) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (dualMapHom (algebraMap (D.R x) D.K)))) (by
    simp only [ocStr, genMor, Over.map_obj_hom, Over.mk_hom, ← Category.assoc, ← Spec.map_comp]
    rw [← Scheme.SpecMap_stalkSpecializes_fromSpecStalk (X := D.C) (x := genericPoint D.C) (y := x.1)
      ((genericPoint_spec D.C).specializes trivial), ← Category.assoc, ← Spec.map_comp]
    congr 2
    ext r <;> simp [dualMapHom, TrivSqZeroExt.algebraMap_eq_inl] <;> rfl)

end NeronLie
