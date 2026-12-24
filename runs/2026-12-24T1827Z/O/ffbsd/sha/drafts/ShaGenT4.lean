/-! DRAFT (run 2026-12-24T1827Z), NOT in the manifest, NOT compiled to the end: the t4 part of
`runs/2026-12-24T1827Z/O/ffbsd/sha/ShaGen.lean`. Elaborates; the KERNEL runs out of memory on `isCocycle_cocB`
(bisected: the final `rfl`, which equates `+`/`galAct` at `SeparableClosure D.K` (from `FFBSDTransA.globalEquiv_gal`)
with the same at `ReaderFFBSDB.Ksep D` (reader B's `IsCocycle`)); `gK_gal` (`globalEquiv_gal` restated at `Ksep D`)
runs out of memory the same way. Next run: retype `ksEquiv`, `galEquiv`, `globalEquiv` natively at `Ksep D`
(`runs/2026-12-24T1827Z/README.md`, next step). Append after `localE_locPush` in a copy of ShaGen.lean. -/

/-! ### Reader A's Ш into reader B's Ш (t4) -/

variable (A : ReaderFFBSDA.AbelianVariety K) (E : ∀ x : D.Place, ReaderFFBSDA.LocalEmb (w x))

/-- Reader B's local embeddings from the chosen `E x`. -/
noncomputable def sigE : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x :=
  fun x => sigmaG D e w c hc x (E x)

/-- Reader A's cocycle as a function on reader B's Galois group. -/
noncomputable def cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.GK D → ReaderFFBSDB.AP (FFBSDTransA.avB e A) (ReaderFFBSDB.Ksep D) :=
  fun g => FFBSDTransA.globalEquiv e A (z.f ((FFBSDTransA.galEquiv e).symm g))

theorem cocB_apply (z : ReaderFFBSDA.Cocycle A) (g : ReaderFFBSDB.GK D) :
    cocB D e A z g = FFBSDTransA.globalEquiv e A (z.f ((FFBSDTransA.galEquiv e).symm g)) := rfl

theorem isCocycle_cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.IsCocycle (FFBSDTransA.avB e A) (cocB D e A z) := by
  refine ⟨(z.cont.comp_continuous (continuous_galEquiv_symm e)).comp _, fun g h => ?_⟩
  rw [cocB_apply, cocB_apply, cocB_apply, map_mul, z.cocycle, map_add, FFBSDTransA.globalEquiv_gal,
    MulEquiv.apply_symm_apply]
  rfl

theorem ptMap_sepCl (x : D.Place) (σ : ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x)
    (Y : ReaderFFBSDB.AP (FFBSDTransA.avB e A) (ReaderFFBSDB.Ksep D)) :
    ReaderFFBSDB.ptMap (FFBSDTransA.avB e A) σ Y =
      ReaderFFBSDB.ptMap (L := SeparableClosure D.K) (FFBSDTransA.avB e A) σ Y := rfl

theorem locTriv_cocB (z : ReaderFFBSDA.Cocycle A) (hz : z.LocTriv) (x : D.Place) :
    ReaderFFBSDB.LocallyTrivial D (FFBSDTransA.avB e A) (sigE D e w c hc E) x (cocB D e A z) := by
  obtain ⟨m, hm⟩ := hz (w x) (E x)
  refine ⟨localE D e w c hc A x m, fun h g hg => ?_⟩
  have hover : (E x).Over ((FFBSDTransA.galEquiv e).symm g) ((galvE D w c x).symm h) := by
    intro y
    apply (kvsE D w c x).injective
    rw [← galvE_apply, MulEquiv.apply_symm_apply,
      ← sigmaG_ks D e w c hc x (E x) ((FFBSDTransA.galEquiv e).symm g y),
      ← sigmaG_ks D e w c hc x (E x) y, ← FFBSDTransA.galEquiv_apply, MulEquiv.apply_symm_apply]
    exact hg _
  have h1 := hm ((galvE D w c x).symm h) ((FFBSDTransA.galEquiv e).symm g) hover
  have h2 := localE_locPush D e w c hc A x (E x) (z.f ((FFBSDTransA.galEquiv e).symm g))
  rw [h1, map_sub, localE_gal, MulEquiv.apply_symm_apply] at h2
  rw [ptMap_sepCl]
  exact h2.symm

/-- **Reader A's Ш into reader B's Ш of `avB e A` for the local embeddings `sigmaG (E x)`.** -/
noncomputable def shaMap :
    ReaderFFBSDA.Sha A → ReaderFFBSDB.Sha D (FFBSDTransA.avB e A) (sigE D e w c hc E) :=
  Quot.lift (fun z => Quot.mk _ ⟨cocB D e A z.1, isCocycle_cocB D e A z.1,
      fun x => locTriv_cocB D e w c hc A E z.1 z.2 x⟩)
    (fun z w' ⟨m, hm⟩ => Quot.sound ⟨FFBSDTransA.globalEquiv e A m, fun g => by
      change cocB D e A z.1 g - cocB D e A w'.1 g = _
      rw [cocB_apply, cocB_apply, ← map_sub, hm, map_sub, FFBSDTransA.globalEquiv_gal,
        MulEquiv.apply_symm_apply]
      rfl⟩)

/-- **`shaMap` is injective.** -/
theorem shaMap_injective : Function.Injective (shaMap D e w c hc A E) := by
  intro a b
  induction a using Quot.ind with | mk z => ?_
  induction b using Quot.ind with | mk z' => ?_
  intro h
  obtain ⟨mB, hmB⟩ := (relB_equivalence _ _ _).eqvGen_iff.mp (Quot.eqvGen_exact h)
  refine Quot.sound ⟨(FFBSDTransA.globalEquiv e A).symm mB, fun σ => ?_⟩
  apply (FFBSDTransA.globalEquiv e A).injective
  have h2 := hmB (FFBSDTransA.galEquiv e σ)
  change cocB D e A z.1 _ - cocB D e A z'.1 _ = _ at h2
  rw [cocB_apply, cocB_apply, MulEquiv.symm_apply_apply] at h2
  rw [map_sub, map_sub, FFBSDTransA.globalEquiv_gal, AddEquiv.apply_symm_apply]
  exact h2

/-- **Reader A's Ш is finite once reader B's is**, for any reader-B curve with matching places and completions. -/
theorem finite_sha_of (hB : Finite (ReaderFFBSDB.Sha D (FFBSDTransA.avB e A) (sigE D e w c hc E))) :
    Finite (ReaderFFBSDA.Sha A) :=
  Finite.of_injective _ (shaMap_injective D e w c hc A E)

end FFBSDShaGen
