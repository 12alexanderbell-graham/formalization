import Closure.FFBSDTransA

/-!
# Reader A's local points and restrictions as reader B's, over ANY reader-B curve (row O176, general tool)

Run 2026-12-24T1827Z, piece (t3) and tools for (t4) of `runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`, stated for an arbitrary
reader-B curve `D`, a ring isomorphism `e : D.K ≃+* K`, a reader-A place `w x` of `K` at each place `x` of `D`, and
ring isomorphisms `c x : (w x).Kv ≃+* D.Kv x` compatible with `e` (`hc`). Run 1627Z's `FFBSDLocalA` built the same
objects for the concrete model `curveData (modelBase t ht hconst)`; there the one remaining statement (t3) could not be
checked: the elaborator accepts it, but the KERNEL's check of it exhausts 8 GB (with `debug.skipKernelTC` it compiles
in seconds). Here, over a variable `D`, it checks once reader B's `ptMap` is stated at `SeparableClosure D.K` (below).

* **`localE_locPush`** (t3): reader A's restriction along a local embedding `e'` is reader B's `ptMap` along
  `sigmaG e'`, through `globalEquiv` and `localE`.
* **`continuous_galEquiv_symm`**: the Galois isomorphism along a field isomorphism is continuous (Krull topologies).
* **`nonempty_localEmb`** (reader A's local embeddings exist), **`relB_equivalence`** (reader B's cohomology
  relation is an equivalence), **`ptsEquiv_push_push`** (commuting squares of ring maps move reader A's pushes to
  reader B's `ptMap`): tools for (t4), whose remaining part is `drafts/ShaGenT4.lean`.

`localE_locPush` is stated with reader B's `ptMap` at `SeparableClosure D.K` (`ReaderFFBSDB.Ksep D` unfolds to it):
stated at `Ksep D`, the compile of the same proof term was killed for memory, over a variable `D` too (run
2026-12-24T1827Z; the two types then differ only by these two spellings, `scripts/external/term_diff.lean`).
-/

namespace FFBSDShaGen

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory
open scoped Topology

universe u

/-! ### General facts -/

section General

variable {L K : Type u} [Field L] [Field K] (e : L ≃+* K)

/-- **`galEquiv⁻¹` is continuous for the Krull topologies.** -/
theorem continuous_galEquiv_symm : Continuous (FFBSDTransA.galEquiv e).symm := by
  letI := FFBSDTransA.algKs e
  refine continuous_of_continuousAt_one (FFBSDTransA.galEquiv e).symm ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hfin, hsub⟩ := (krullTopology_mem_nhds_one_iff K (ReaderFFBSDA.Ks K) s).mp hs
  haveI := hfin
  let b := Module.finBasis K E
  let U : Set (SeparableClosure L ≃ₐ[L] SeparableClosure L) :=
    ⋂ i, (MulAction.stabilizer (SeparableClosure L ≃ₐ[L] SeparableClosure L)
      (FFBSDTransA.ksEquiv e (b i : ReaderFFBSDA.Ks K)) : Set _)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : SeparableClosure L ≃ₐ[L] SeparableClosure L) ∈ U :=
    Set.mem_iInter.mpr fun i => (MulAction.stabilizer _ _).one_mem
  refine Filter.mem_map.mpr (Filter.mem_of_superset (hU.mem_nhds h1) ?_)
  intro g hg
  apply hsub
  have hb : ∀ i, (FFBSDTransA.galEquiv e).symm g (b i : ReaderFFBSDA.Ks K) = (b i : ReaderFFBSDA.Ks K) := by
    intro i
    have hi := Set.mem_iInter.mp hg i
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hi
    apply (FFBSDTransA.ksEquiv e).injective
    rw [← FFBSDTransA.galEquiv_apply, MulEquiv.apply_symm_apply, hi]
  have hlin : ((FFBSDTransA.galEquiv e).symm g).toAlgHom.toLinearMap.comp E.val.toLinearMap =
      E.val.toLinearMap :=
    b.ext fun i => hb i
  refine (mem_fixingSubgroup_iff _).mpr fun y hy => ?_
  rw [AlgEquiv.smul_def]
  exact LinearMap.congr_fun hlin ⟨y, hy⟩

/-- **Reader A's local embeddings exist.** -/
theorem nonempty_localEmb (v : ReaderFFBSDA.Place K) : Nonempty (ReaderFFBSDA.LocalEmb v) := by
  letI : Algebra K v.Kvs := v.toKvs.toAlgebra
  let f : ReaderFFBSDA.Ks K →ₐ[K] v.Kvs := IsSepClosed.lift
  exact ⟨⟨f.toRingHom, RingHom.ext fun a => f.commutes a⟩⟩

/-- **Reader B's cohomology relation is an equivalence.** -/
theorem relB_equivalence (D : ReaderFFBSDB.CurveData.{u}) (AB : ReaderFFBSDB.AbelianVariety D.K)
    (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x) :
    Equivalence (fun f f' : ReaderFFBSDB.ShaCocycles D AB σ =>
      ∃ m : ReaderFFBSDB.AP AB (ReaderFFBSDB.Ksep D), ∀ g, f.1 g - f'.1 g = ReaderFFBSDB.galAct AB g m - m) where
  refl f := ⟨0, fun g => by simp⟩
  symm := by
    rintro f f' ⟨m, hm⟩
    refine ⟨-m, fun g => ?_⟩
    rw [map_neg, show f'.1 g - f.1 g = -(f.1 g - f'.1 g) by abel, hm g]
    abel
  trans := by
    rintro f f' f'' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun g => ?_⟩
    rw [map_add, show f.1 g - f''.1 g = (f.1 g - f'.1 g) + (f'.1 g - f''.1 g) by abel, hm g, hm' g]
    abel

/-- **A commuting square of ring maps moves reader A's pushes to reader B's `ptMap`.** -/
theorem ptsEquiv_push_push (A : ReaderFFBSDA.AbelianVariety K)
    {M₀ N M M' : Type u} [CommRing M₀] [CommRing N] [CommRing M] [CommRing M'] [Algebra L M] [Algebra L M']
    (φ₀ : K →+* M₀) (χ : K →+* N) (φ : K →+* M) (ψ : K →+* M')
    (hφ : φ.comp e.toRingHom = algebraMap L M) (hψ : ψ.comp e.toRingHom = algebraMap L M')
    (j : M₀ →+* M) (hj : j.comp φ₀ = φ) (h : M₀ →+* N) (hh : h.comp φ₀ = χ)
    (j' : N →+* M') (hj' : j'.comp χ = ψ) (σ : M →ₐ[L] M') (hc : σ.toRingHom.comp j = j'.comp h)
    (P : ReaderFFBSDA.PtsAdd A φ₀) :
    FFBSDTransA.ptsEquiv e A ψ hψ (ReaderFFBSDA.push A χ ψ j' hj' (ReaderFFBSDA.push A φ₀ χ h hh P)) =
      ReaderFFBSDB.ptMap (FFBSDTransA.avB e A) σ
        (FFBSDTransA.ptsEquiv e A φ hφ (ReaderFFBSDA.push A φ₀ φ j hj P)) := by
  have hσ : σ.toRingHom.comp φ = ψ := by
    rw [← hj, ← RingHom.comp_assoc, hc, RingHom.comp_assoc, hh, hj']
  rw [← FFBSDTransA.ptsEquiv_push e A φ ψ hφ hψ σ hσ, FFBSDTransA.push_comp, FFBSDTransA.push_comp]
  congr 1
  exact FFBSDTransA.push_congr A _ _ _ _ hc.symm _ _ P

end General

/-! ### Local objects over a reader-B curve -/

variable {K : Type u} [Field K] (D : ReaderFFBSDB.CurveData.{u}) (e : D.K ≃+* K)
  (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))

/-- Reader A's `K_v^sep` is reader B's `Lx D x` (over `c x`). -/
noncomputable def kvsE (x : D.Place) :
    letI := FFBSDTransA.algKs (c x).symm
    (w x).Kvs ≃ₐ[D.Kv x] ReaderFFBSDB.Lx D x :=
  FFBSDTransA.ksEquiv (c x).symm

/-- Reader A's local Galois group is reader B's `Gx D x`. -/
noncomputable def galvE (x : D.Place) : (w x).Galv ≃* ReaderFFBSDB.Gx D x :=
  FFBSDTransA.galEquiv (c x).symm

theorem galvE_apply (x : D.Place) (τ : (w x).Galv) (y : (w x).Kvs) :
    galvE D w c x τ (kvsE D w c x y) = kvsE D w c x (τ y) :=
  FFBSDTransA.galEquiv_apply _ τ y

theorem kvsE_alg (x : D.Place) (z : (w x).Kv) :
    kvsE D w c x (algebraMap (w x).Kv (w x).Kvs z) = algebraMap (D.Kv x) (ReaderFFBSDB.Lx D x) (c x z) := by
  have h := FFBSDTransA.ksEquiv_alg (c x).symm z
  rwa [RingEquiv.symm_symm] at h

/-- `K → L_x^sep` through reader A's `K_v^sep`. -/
noncomputable abbrev phiG (x : D.Place) : K →+* ReaderFFBSDB.Lx D x :=
  letI := FFBSDTransA.algKs (c x).symm
  (kvsE D w c x).toRingEquiv.toRingHom.comp (w x).toKvs

include hc in
theorem phiG_comp (x : D.Place) : (phiG D w c x).comp e.toRingHom = algebraMap D.K (ReaderFFBSDB.Lx D x) := by
  ext b
  refine congrArg Subtype.val ?_
  change kvsE D w c x (algebraMap _ _ ((w x).toKv (e b))) = _
  rw [kvsE_alg, hc, e.symm_apply_apply]
  rfl

/-- **Reader A's `A(K_v^sep)` is reader B's `(avB e A)(L_x^sep)`.** -/
noncomputable def localE (A : ReaderFFBSDA.AbelianVariety K) (x : D.Place) :
    ReaderFFBSDA.PtsAdd A (w x).toKvs ≃+ ReaderFFBSDB.AP (FFBSDTransA.avB e A) (ReaderFFBSDB.Lx D x) :=
  letI := FFBSDTransA.algKs (c x).symm
  (FFBSDTransA.pushEquiv A (w x).toKvs (phiG D w c x) (kvsE D w c x).toRingEquiv rfl).trans
    (FFBSDTransA.ptsEquiv e A (phiG D w c x) (phiG_comp D e w c hc x))

theorem localE_apply (A : ReaderFFBSDA.AbelianVariety K) (x : D.Place) (P : ReaderFFBSDA.PtsAdd A (w x).toKvs) :
    letI := FFBSDTransA.algKs (c x).symm
    localE D e w c hc A x P = FFBSDTransA.ptsEquiv e A (phiG D w c x) (phiG_comp D e w c hc x)
      (ReaderFFBSDA.push A (w x).toKvs (phiG D w c x) (kvsE D w c x).toRingEquiv.toRingHom rfl P) :=
  rfl

theorem galLoc_eq (A : ReaderFFBSDA.AbelianVariety K) (v : ReaderFFBSDA.Place K) (τ : v.Galv)
    (P : ReaderFFBSDA.PtsAdd A v.toKvs) :
    ReaderFFBSDA.galLoc A v τ P = ReaderFFBSDA.push A _ _ τ.toRingHom
      (RingHom.ext fun y => by simp [ReaderFFBSDA.Place.toKvs]) P := rfl

theorem galAct_eq (AB : ReaderFFBSDB.AbelianVariety D.K) (x : D.Place)
    (g : ReaderFFBSDB.Lx D x ≃ₐ[D.K] ReaderFFBSDB.Lx D x)
    (Q : ReaderFFBSDB.AP AB (ReaderFFBSDB.Lx D x)) : ReaderFFBSDB.galAct AB g Q = ReaderFFBSDB.ptMap AB g.toAlgHom Q :=
  rfl

/-- **The local Galois actions agree.** -/
theorem localE_gal (A : ReaderFFBSDA.AbelianVariety K) (x : D.Place) (τ : (w x).Galv)
    (P : ReaderFFBSDA.PtsAdd A (w x).toKvs) :
    localE D e w c hc A x (ReaderFFBSDA.galLoc A (w x) τ P) =
      ReaderFFBSDB.galAct (FFBSDTransA.avB e A) (ReaderFFBSDB.Gx.toAut D x (galvE D w c x τ))
        (localE D e w c hc A x P) := by
  letI := FFBSDTransA.algKs (c x).symm
  have hτ : ((ReaderFFBSDB.Gx.toAut D x (galvE D w c x τ)).toAlgHom.toRingHom).comp (phiG D w c x) =
      phiG D w c x := by
    ext a
    refine congrArg Subtype.val ?_
    change galvE D w c x τ (kvsE D w c x ((w x).toKvs a)) = kvsE D w c x ((w x).toKvs a)
    rw [galvE_apply]
    exact congrArg (kvsE D w c x) (τ.commutes _)
  rw [localE_apply, localE_apply, galLoc_eq, galAct_eq,
    ← FFBSDTransA.ptsEquiv_push e A (phiG D w c x) (phiG D w c x) (phiG_comp D e w c hc x)
      (phiG_comp D e w c hc x) _ hτ, FFBSDTransA.push_comp, FFBSDTransA.push_comp]
  congr 1
  refine FFBSDTransA.push_congr A _ _ _ _ ?_ _ _ P
  ext y
  exact congrArg Subtype.val (galvE_apply D w c x τ y).symm

/-- **Reader B's local embedding from one of reader A's**: `L^sep ≅ K^sep → K_v^sep ≅ L_x^sep`. -/
noncomputable def sigmaG (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x)) :
    ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x :=
  letI := FFBSDTransA.algKs e
  letI := FFBSDTransA.algKs (c x).symm
  { toRingHom := (kvsE D w c x).toRingEquiv.toRingHom.comp
      (e'.emb.comp (FFBSDTransA.ksEquiv e).symm.toRingEquiv.toRingHom)
    commutes' := fun b => by
      have h1 : (FFBSDTransA.ksEquiv e).symm (algebraMap D.K (SeparableClosure D.K) b) =
          algebraMap K (ReaderFFBSDA.Ks K) (e b) :=
        (FFBSDTransA.ksEquiv e).symm.commutes b
      have h2 := congrArg (fun f => f b) (phiG_comp D e w c hc x)
      simp only [RingHom.comp_apply] at h2
      change kvsE D w c x (e'.emb ((FFBSDTransA.ksEquiv e).symm (algebraMap _ (SeparableClosure _) b))) = _
      rw [h1]
      have h3 := congrArg (fun f => f (e b)) e'.hemb
      simp only [RingHom.comp_apply] at h3
      rw [h3]
      exact h2 }

theorem sigmaG_ks (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x)) (y : ReaderFFBSDA.Ks K) :
    letI := FFBSDTransA.algKs e
    sigmaG D e w c hc x e' (FFBSDTransA.ksEquiv e y) = kvsE D w c x (e'.emb y) := by
  letI := FFBSDTransA.algKs e
  change kvsE D w c x (e'.emb ((FFBSDTransA.ksEquiv e).symm (FFBSDTransA.ksEquiv e y))) = _
  rw [AlgEquiv.symm_apply_apply]

theorem sigmaG_comp (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x)) :
    (sigmaG D e w c hc x e').toRingHom.comp
        (letI := FFBSDTransA.algKs e; (FFBSDTransA.ksEquiv e).toRingEquiv.toRingHom) =
      (letI := FFBSDTransA.algKs (c x).symm; (kvsE D w c x).toRingEquiv.toRingHom).comp e'.emb :=
  RingHom.ext fun y => sigmaG_ks D e w c hc x e' y

theorem locPush_eq (A : ReaderFFBSDA.AbelianVariety K) {v : ReaderFFBSDA.Place K} (e' : ReaderFFBSDA.LocalEmb v)
    (P : ReaderFFBSDA.MKs A) : ReaderFFBSDA.locPush A e' P = ReaderFFBSDA.push A _ _ e'.emb e'.hemb P := rfl

/-- **(t3) Reader A's restriction along a local embedding is reader B's `ptMap` along `sigmaG`.** -/
theorem localE_locPush (A : ReaderFFBSDA.AbelianVariety K) (x : D.Place) (e' : ReaderFFBSDA.LocalEmb (w x))
    (P : ReaderFFBSDA.MKs A) :
    localE D e w c hc A x (ReaderFFBSDA.locPush A e' P) =
      ReaderFFBSDB.ptMap (L := SeparableClosure D.K) (FFBSDTransA.avB e A) (sigmaG D e w c hc x e')
        (FFBSDTransA.globalEquiv e A P) := by
  rw [locPush_eq, localE_apply, FFBSDTransA.globalEquiv_apply]
  exact ptsEquiv_push_push e A (algebraMap K (ReaderFFBSDA.Ks K)) (w x).toKvs (FFBSDTransA.phiS e) (phiG D w c x)
    (FFBSDTransA.phiS_comp e) (phiG_comp D e w c hc x)
    (letI := FFBSDTransA.algKs e; (FFBSDTransA.ksEquiv e).toRingEquiv.toRingHom) rfl e'.emb e'.hemb
    (letI := FFBSDTransA.algKs (c x).symm; (kvsE D w c x).toRingEquiv.toRingHom) rfl
    (sigmaG D e w c hc x e') (sigmaG_comp D e w c hc x e') P

end FFBSDShaGen
