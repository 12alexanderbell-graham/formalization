/-! DRAFT (run 2026-12-24T1827Z), NOT in the manifest, never compiled: (t4)-(t5) over the concrete model, imports the draft `Closure.FFBSDLocPushA`. Kept for its t5 statement `FFBSDShaA.reading_ffbsd_sha_A` (reader A's Ш claim at universe 0 via `exists_sepT`, `modelBase`, `FFBSDShaB.reading_ffbsd_sha_B`), to be re-based on `FFBSDShaGen.finite_sha_of`. -/
import Closure.FFBSDLocPushA
import Closure.FFBSDShaB

/-!
# Reader A's Ш claim for FunctionFieldBSD, at universe 0 (row O176, pieces t4 and t5)

Run 2026-12-24T1827Z (`runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`, (t4), (t5)). For a global function field `K`
with constant field `k`, the model curve `D := curveData (modelBase t ht hconst)` of runs 1427Z-1627Z and one local
embedding `E x` of reader A at each place, reader A's Ш injects into reader B's Ш of `avB e A` for the local
embeddings `sigmaOf (E x)` (**`shaMap`**, **`shaMap_injective`**); reader B's Ш is finite by run 0427Z's closure
from OpenAI's frozen `TheoremA` (`FFBSDShaB.reading_ffbsd_sha_B`), so reader A's is (**`reading_ffbsd_sha_A`**).

General tools: **`FFBSDTransA.continuous_galEquiv_symm`** (the Galois isomorphism along a field isomorphism is
continuous for the Krull topologies, by finite bases and `stabilizer_isOpen_of_isIntegral`),
**`FFBSDTransA.nonempty_localEmb`** (reader A's local embeddings exist: `IsSepClosed.lift`), and
**`FFBSDTransA.relB_equivalence`** (reader B's cohomology relation is an equivalence, so equality in its `Quot` is
the relation).
-/

namespace FFBSDTransA

open scoped Topology

universe u

variable {L K : Type u} [Field L] [Field K] (e : L ≃+* K)

/-- **`galEquiv⁻¹` is continuous for the Krull topologies.** -/
theorem continuous_galEquiv_symm : Continuous (galEquiv e).symm := by
  letI := algKs e
  refine continuous_of_continuousAt_one (galEquiv e).symm ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨E, hfin, hsub⟩ := (krullTopology_mem_nhds_one_iff K (ReaderFFBSDA.Ks K) s).mp hs
  haveI := hfin
  let b := Module.finBasis K E
  let U : Set (SeparableClosure L ≃ₐ[L] SeparableClosure L) :=
    ⋂ i, (MulAction.stabilizer (SeparableClosure L ≃ₐ[L] SeparableClosure L)
      (ksEquiv e (b i : ReaderFFBSDA.Ks K)) : Set _)
  have hU : IsOpen U := isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  have h1 : (1 : SeparableClosure L ≃ₐ[L] SeparableClosure L) ∈ U :=
    Set.mem_iInter.mpr fun i => (MulAction.stabilizer _ _).one_mem
  refine Filter.mem_of_superset (hU.mem_nhds h1) ?_
  intro g hg
  apply hsub
  have hb : ∀ i, (galEquiv e).symm g (b i : ReaderFFBSDA.Ks K) = (b i : ReaderFFBSDA.Ks K) := by
    intro i
    have hi := Set.mem_iInter.mp hg i
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] at hi
    apply (ksEquiv e).injective
    rw [← galEquiv_apply, MulEquiv.apply_symm_apply, hi]
  have hlin : ((galEquiv e).symm g).toAlgHom.toLinearMap.comp E.val.toLinearMap = E.val.toLinearMap :=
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

end FFBSDTransA

namespace FFBSDLocalA

open AlgebraicGeometry CategoryTheory OAI.AlgebraicGeometry.FunctionFieldBSD FFCurveFin FFBSDCurveA IntermediateField

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K] [Algebra k K] (t : K) (ht : Transcendental k t)
  [FiniteDimensional k⟮t⟯ K] [Algebra.IsSeparable k⟮t⟯ K]
  (hconst : ∀ x : K, IsAlgebraic k x → x ∈ (algebraMap k K).range)
  (A : ReaderFFBSDA.AbelianVariety K)
  (E : ∀ x : (curveData (modelBase t ht hconst)).Place, ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x))

/-- Reader B's local embeddings from the chosen `E x`. -/
noncomputable abbrev sigE : ∀ x : (curveData (modelBase t ht hconst)).Place,
    ReaderFFBSDB.Ksep (curveData (modelBase t ht hconst)) →ₐ[(curveData (modelBase t ht hconst)).K]
      ReaderFFBSDB.Lx _ x :=
  fun x => sigmaOf t ht hconst x (E x)

/-- Reader A's cocycle as a function on reader B's Galois group. -/
noncomputable def cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.GK (curveData (modelBase t ht hconst)) →
      ReaderFFBSDB.AP (FFBSDTransA.avB (eD t ht hconst) A) (ReaderFFBSDB.Ksep (curveData (modelBase t ht hconst))) :=
  fun g => FFBSDTransA.globalEquiv (eD t ht hconst) A (z.f ((FFBSDTransA.galEquiv (eD t ht hconst)).symm g))

theorem cocB_apply (z : ReaderFFBSDA.Cocycle A) (g : ReaderFFBSDB.GK (curveData (modelBase t ht hconst))) :
    cocB t ht hconst A z g =
      FFBSDTransA.globalEquiv (eD t ht hconst) A (z.f ((FFBSDTransA.galEquiv (eD t ht hconst)).symm g)) := rfl

theorem isCocycle_cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.IsCocycle (FFBSDTransA.avB (eD t ht hconst) A) (cocB t ht hconst A z) := by
  refine ⟨(z.cont.comp_continuous (FFBSDTransA.continuous_galEquiv_symm (eD t ht hconst))).comp _, fun g h => ?_⟩
  rw [cocB_apply, cocB_apply, cocB_apply, map_mul, z.cocycle, map_add, FFBSDTransA.globalEquiv_gal,
    MulEquiv.apply_symm_apply]

theorem locTriv_cocB (z : ReaderFFBSDA.Cocycle A) (hz : z.LocTriv) (x : (curveData (modelBase t ht hconst)).Place) :
    ReaderFFBSDB.LocallyTrivial _ (FFBSDTransA.avB (eD t ht hconst) A) (sigE t ht hconst E) x
      (cocB t ht hconst A z) := by
  obtain ⟨m, hm⟩ := hz (placeOfX t ht hconst x) (E x)
  refine ⟨localEquiv t ht hconst A x m, fun h g hg => ?_⟩
  have hover : (E x).Over ((FFBSDTransA.galEquiv (eD t ht hconst)).symm g) ((galvEquiv t ht hconst x).symm h) := by
    intro y
    apply (kvsEquiv t ht hconst x).injective
    rw [← galvEquiv_apply, MulEquiv.apply_symm_apply,
      ← sigmaOf_ks t ht hconst x (E x) ((FFBSDTransA.galEquiv (eD t ht hconst)).symm g y),
      ← sigmaOf_ks t ht hconst x (E x) y, ← FFBSDTransA.galEquiv_apply, MulEquiv.apply_symm_apply]
    exact hg _
  have h1 := hm ((galvEquiv t ht hconst x).symm h) ((FFBSDTransA.galEquiv (eD t ht hconst)).symm g) hover
  change ReaderFFBSDB.ptMap _ (sigmaOf t ht hconst x (E x)) (cocB t ht hconst A z g) = _
  rw [cocB_apply, ← localEquiv_locPush, h1, map_sub, localEquiv_gal, MulEquiv.apply_symm_apply]

/-- **Reader A's Ш into reader B's Ш of `avB e A` for the local embeddings `sigmaOf (E x)`.** -/
noncomputable def shaMap :
    ReaderFFBSDA.Sha A → ReaderFFBSDB.Sha _ (FFBSDTransA.avB (eD t ht hconst) A) (sigE t ht hconst E) :=
  Quot.lift (fun z => Quot.mk _ ⟨cocB t ht hconst A z.1, isCocycle_cocB t ht hconst A z.1,
      fun x => locTriv_cocB t ht hconst A E z.1 z.2 x⟩)
    (fun z w ⟨m, hm⟩ => Quot.sound ⟨FFBSDTransA.globalEquiv (eD t ht hconst) A m, fun g => by
      change cocB t ht hconst A z.1 g - cocB t ht hconst A w.1 g = _
      rw [cocB_apply, cocB_apply, ← map_sub, hm, map_sub, FFBSDTransA.globalEquiv_gal,
        MulEquiv.apply_symm_apply]⟩)

theorem shaMap_injective : Function.Injective (shaMap t ht hconst A E) := by
  intro a b
  induction a using Quot.ind with | mk z => ?_
  induction b using Quot.ind with | mk w => ?_
  intro h
  obtain ⟨mB, hmB⟩ := (FFBSDTransA.relB_equivalence _ _ _).eqvGen_iff.mp (Quot.eqvGen_exact h)
  refine Quot.sound ⟨(FFBSDTransA.globalEquiv (eD t ht hconst) A).symm mB, fun σ => ?_⟩
  apply (FFBSDTransA.globalEquiv (eD t ht hconst) A).injective
  have h2 := hmB (FFBSDTransA.galEquiv (eD t ht hconst) σ)
  change cocB t ht hconst A z.1 _ - cocB t ht hconst A w.1 _ = _ at h2
  rw [cocB_apply, cocB_apply, MulEquiv.symm_apply_apply] at h2
  rw [map_sub, map_sub, FFBSDTransA.globalEquiv_gal, AddEquiv.apply_symm_apply, ← h2]

end FFBSDLocalA

namespace FFBSDShaA

open FFBSDLocalA FFBSDCurveA FFCurveFin

/-- **Reader A's Ш claim for FunctionFieldBSD, at universe 0, from OpenAI's frozen `TheoremA`** (through reader B's
closure `FFBSDShaB.reading_ffbsd_sha_B` on the model curve). Same statement as `ReaderFFBSDA.reading_ffbsd_sha.{0}`. -/
theorem reading_ffbsd_sha_A (Fq K : Type) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) :
    Finite (ReaderFFBSDA.Sha A) := by
  obtain ⟨t, ht, hfd, hsep⟩ := exists_sepT Fq K
  haveI := hfd
  haveI := hsep
  have E : ∀ x : (curveData (modelBase t ht hconst)).Place, ReaderFFBSDA.LocalEmb (placeOfX t ht hconst x) :=
    fun x => (FFBSDTransA.nonempty_localEmb _).some
  haveI := FFBSDShaB.reading_ffbsd_sha_B (curveData (modelBase t ht hconst))
    (FFBSDTransA.avB (eD t ht hconst) A) (sigE t ht hconst E)
  exact Finite.of_injective _ (shaMap_injective t ht hconst A E)

end FFBSDShaA
