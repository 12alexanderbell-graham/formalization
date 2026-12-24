import Closure.FFBSDShaGen

/-!
# Reader A's Ш injects into reader B's Ш, over ANY reader-B curve; kernel-cheap `appR`, `subR` (row O176, piece (t4), general tool)

Run 2026-12-24T2027Z, piece (t4) of `runs/2026-12-24T1627Z/O/ffbsd/SHA_A_ROUTE.md`. Run 1827Z's draft
(`runs/2026-12-24T1827Z/O/ffbsd/sha/drafts/ShaGenT4.lean`) and its retyping at `ReaderFFBSDB.Ksep D` (`drafts/KsepK.lean`)
elaborated, but the KERNEL ran out of memory on them. This run found the mechanism (bisection in
`runs/2026-12-24T2027Z/README.md`): Lean's kernel compares the ARGUMENTS of two applications of one constant only when
that constant has regular reducibility hints; at an `abbrev` or a structure projection (`DFunLike.coe`, `HSub.hSub`)
it unfolds both sides first (`lazy_delta_reduction_step`, `is_def_eq_core` in `src/kernel/type_checker.cpp`). So an
equation whose sides differ anywhere below such a head (an abbreviation spelling `Ksep D` / `SeparableClosure D.K`, an
instance path, or reader B's auxiliary proof `ReaderFFBSDB.GK._proof_3 D` against a freshly elaborated
`AlgebraicClosure.instIsScalarTower D.K`) is checked by unfolding down to the instances of the concrete function field
`D.C.functionField`.

So every computation here is done over an arbitrary field `L` (section `Gen`: `cocG`, `isCocycle_cocG`,
`cob_cocG`, `cob_of_cocG`), where no instance can be unfolded far; the statements over a reader-B curve are `exact`s
of them that meet at a constant with regular hints (`IsCocycle`, `cocB`), or are closed through the regular wrappers
`appR`, `subR` (general tool, below), or are proved from reader B's own terms (`eqvGen_rel`).

* **`isCocycle_cocB`**: reader A's cocycle, moved along `galEquiv` and `globalEquiv`, is a reader-B cocycle.
* **`locTriv_cocB`**: it is locally trivial at every place, for the local embeddings `sigmaG (E x)`.
* **`shaMap`**, **`shaMap_injective`**: reader A's Ш maps injectively into reader B's Ш of `avB e A`.
* **`finite_sha_of`**: reader A's Ш is finite once reader B's is.
-/

namespace FFBSDShaT4

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

/-! ### Kernel-cheap forms of application and subtraction (general tool)

The kernel compares `⇑f x` with `⇑f' x'` (and `a - b` with `a' - b'`) by reducing both sides, never argument by
argument (`DFunLike.coe` and `HSub.hSub` are projections; `is_def_eq_core` reduces an application of a projection
before `is_def_eq_app`). So two such terms that differ only in a proof (an auxiliary `ReaderFFBSDB.GK._proof_3 D`
against `AlgebraicClosure.instIsScalarTower D.K` inside an `Algebra` instance) or in an abbreviation
(`ReaderFFBSDB.Ksep D` against `SeparableClosure D.K`) are compared by unfolding everything below them. Behind the
regular constants `appR` and `subR` the kernel compares arguments, where proofs are irrelevant and abbreviations
unfold at once. Rewrite both sides with `appR_eq`/`subR_eq` (by `simp only`, so each occurrence is instantiated from
the term itself) before an `exact` across such a difference. -/

/-- `f x`, behind a constant with regular reducibility hints. -/
def appR {α β : Type*} [AddZeroClass α] [AddZeroClass β] (f : α →+ β) (x : α) : β := f x

theorem appR_eq {α β : Type*} [AddZeroClass α] [AddZeroClass β] (f : α →+ β) (x : α) : f x = appR f x := rfl

/-- `a - b`, behind a constant with regular reducibility hints. -/
def subR {α : Type*} [Sub α] (a b : α) : α := a - b

theorem subR_eq {α : Type*} [Sub α] (a b : α) : a - b = subR a b := rfl

/-! ### Over an arbitrary field `L` -/

section Gen

variable {L K : Type u} [Field L] [Field K] (e : L ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)

/-- Reader A's cocycle as a function on `Gal(L^sep/L)`, with values in reader B's points of `avB e A`. -/
noncomputable def cocG (z : ReaderFFBSDA.Cocycle A) :
    (SeparableClosure L ≃ₐ[L] SeparableClosure L) →
      ReaderFFBSDB.AP (FFBSDTransA.avB e A) (SeparableClosure L) :=
  fun g => FFBSDTransA.globalEquiv e A (z.f ((FFBSDTransA.galEquiv e).symm g))

theorem cocG_apply (z : ReaderFFBSDA.Cocycle A) (g : SeparableClosure L ≃ₐ[L] SeparableClosure L) :
    cocG e A z g = FFBSDTransA.globalEquiv e A (z.f ((FFBSDTransA.galEquiv e).symm g)) := rfl

/-- **Reader A's cocycles are reader B's cocycles** (continuity and the cocycle identity). -/
theorem isCocycle_cocG (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.IsCocycle (FFBSDTransA.avB e A) (cocG e A z) := by
  refine ⟨(z.cont.comp_continuous (FFBSDShaGen.continuous_galEquiv_symm e)).comp _, fun g h => ?_⟩
  rw [cocG_apply, cocG_apply, cocG_apply, map_mul, z.cocycle, map_add, FFBSDTransA.globalEquiv_gal,
    MulEquiv.apply_symm_apply]

/-- Reader A's coboundary relation gives reader B's. -/
theorem cob_cocG (z z' : ReaderFFBSDA.Cocycle A) (m : ReaderFFBSDA.MKs A)
    (hm : ∀ σ, z.f σ - z'.f σ = ReaderFFBSDA.galPts A σ m - m)
    (g : SeparableClosure L ≃ₐ[L] SeparableClosure L) :
    cocG e A z g - cocG e A z' g =
      ReaderFFBSDB.galAct (FFBSDTransA.avB e A) g (FFBSDTransA.globalEquiv e A m) -
        FFBSDTransA.globalEquiv e A m := by
  rw [cocG_apply, cocG_apply, ← map_sub, hm, map_sub, FFBSDTransA.globalEquiv_gal, MulEquiv.apply_symm_apply]

/-- Reader B's coboundary relation gives reader A's. -/
theorem cob_of_cocG (z z' : ReaderFFBSDA.Cocycle A)
    (mB : ReaderFFBSDB.AP (FFBSDTransA.avB e A) (SeparableClosure L))
    (h : ∀ g, cocG e A z g - cocG e A z' g = ReaderFFBSDB.galAct (FFBSDTransA.avB e A) g mB - mB)
    (σ : ReaderFFBSDA.GalK K) :
    z.f σ - z'.f σ = ReaderFFBSDA.galPts A σ ((FFBSDTransA.globalEquiv e A).symm mB) -
      (FFBSDTransA.globalEquiv e A).symm mB := by
  apply (FFBSDTransA.globalEquiv e A).injective
  have h2 := h (FFBSDTransA.galEquiv e σ)
  rw [cocG_apply, cocG_apply, MulEquiv.symm_apply_apply] at h2
  rw [map_sub, map_sub, FFBSDTransA.globalEquiv_gal, AddEquiv.apply_symm_apply]
  exact h2

end Gen

/-! ### Over a reader-B curve -/

variable {K : Type u} [Field K] (D : ReaderFFBSDB.CurveData.{u}) (e : D.K ≃+* K)
  (w : D.Place → ReaderFFBSDA.Place K) (c : ∀ x, (w x).Kv ≃+* D.Kv x)
  (hc : ∀ x (a : K), c x ((w x).toKv a) = algebraMap D.K (D.Kv x) (e.symm a))
  (A : ReaderFFBSDA.AbelianVariety K) (E : ∀ x : D.Place, ReaderFFBSDA.LocalEmb (w x))

/-- Reader B's local embeddings from the chosen `E x`. -/
noncomputable def sigE : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x :=
  fun x => FFBSDShaGen.sigmaG D e w c hc x (E x)

theorem sigE_apply (x : D.Place) : sigE D e w c hc E x = FFBSDShaGen.sigmaG D e w c hc x (E x) := rfl

/-- Reader A's cocycle as a function on reader B's Galois group `GK D`. -/
noncomputable def cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.GK D → ReaderFFBSDB.AP (FFBSDTransA.avB e A) (ReaderFFBSDB.Ksep D) :=
  cocG e A z

theorem cocB_apply (z : ReaderFFBSDA.Cocycle A) (g : ReaderFFBSDB.GK D) :
    cocB D e A z g = FFBSDTransA.globalEquiv e A (z.f ((FFBSDTransA.galEquiv e).symm g)) := rfl

theorem isCocycle_cocB (z : ReaderFFBSDA.Cocycle A) :
    ReaderFFBSDB.IsCocycle (FFBSDTransA.avB e A) (cocB D e A z) :=
  isCocycle_cocG e A z

theorem locTriv_cocB (z : ReaderFFBSDA.Cocycle A) (hz : z.LocTriv) (x : D.Place) :
    ReaderFFBSDB.LocallyTrivial D (FFBSDTransA.avB e A) (sigE D e w c hc E) x (cocB D e A z) := by
  obtain ⟨m, hm⟩ := hz (w x) (E x)
  refine ⟨FFBSDShaGen.localE D e w c hc A x m, fun h g hg => ?_⟩
  have hover : (E x).Over ((FFBSDTransA.galEquiv e).symm g) ((FFBSDShaGen.galvE D w c x).symm h) := by
    letI := FFBSDTransA.algKs (c x).symm
    intro y
    apply (FFBSDShaGen.kvsE D w c x).injective
    rw [← FFBSDShaGen.galvE_apply, MulEquiv.apply_symm_apply,
      ← FFBSDShaGen.sigmaG_ks D e w c hc x (E x) ((FFBSDTransA.galEquiv e).symm g y),
      ← FFBSDShaGen.sigmaG_ks D e w c hc x (E x) y, ← FFBSDTransA.galEquiv_apply, MulEquiv.apply_symm_apply]
    exact hg _
  have h1 := hm ((FFBSDShaGen.galvE D w c x).symm h) ((FFBSDTransA.galEquiv e).symm g) hover
  have h2 := FFBSDShaGen.localE_locPush D e w c hc A x (E x) (z.f ((FFBSDTransA.galEquiv e).symm g))
  rw [h1, map_sub, FFBSDShaGen.localE_gal, MulEquiv.apply_symm_apply] at h2
  -- Kernel cost (module docstring): `cocB` is regular and `DFunLike.coe` a projection, so the kernel would unfold
  -- `globalEquiv` before `cocB`; rewrite `cocB` away, then meet at `appR`/`subR`.
  rw [cocB_apply, sigE_apply]
  simp only [appR_eq, subR_eq] at h2 ⊢
  -- `exact h2.symm` here is killed by the kernel; the same two comparisons, made one at a time, pass.
  refine Eq.trans ?_ (h2.symm.trans ?_)
  · rfl
  · rfl

/-- Reader B's Ш relation from reader A's (proof inside `shaMap`, in reader B's own terms). -/
noncomputable def shaMap :
    ReaderFFBSDA.Sha A → ReaderFFBSDB.Sha D (FFBSDTransA.avB e A) (sigE D e w c hc E) :=
  Quot.lift (fun z => Quot.mk _ ⟨cocB D e A z.1, isCocycle_cocB D e A z.1,
      fun x => locTriv_cocB D e w c hc A E z.1 z.2 x⟩)
    (fun z z' ⟨m, hm⟩ => Quot.sound ⟨FFBSDTransA.globalEquiv e A m, fun g => by
      have h := cob_cocG e A z.1 z'.1 m hm g
      simp only [appR_eq, subR_eq] at h ⊢
      refine Eq.trans ?_ (h.trans ?_) <;> rfl⟩)

/-- A relation that is reflexive, symmetric and transitive contains its equivalence closure (stated for the
relation as it stands in the term, so that no restatement of it is compared by the kernel). -/
theorem eqvGen_rel {α : Type*} {r : α → α → Prop} (hrefl : ∀ a, r a a) (hsymm : ∀ a b, r a b → r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {a b : α} (h : Relation.EqvGen r a b) : r a b :=
  (Equivalence.eqvGen_iff ⟨hrefl, fun {x y} => hsymm x y, fun {x y z} => htrans x y z⟩).mp h

/-- **`shaMap` is injective.** -/
theorem shaMap_injective : Function.Injective (shaMap D e w c hc A E) := by
  intro a b
  induction a using Quot.ind with | mk z => ?_
  induction b using Quot.ind with | mk z' => ?_
  intro h
  refine (fun key => ?_) (eqvGen_rel ?refl ?symm ?trans (Quot.eqvGen_exact h))
  case refl =>
    intro f
    exact ⟨0, fun g => by simp⟩
  case symm =>
    rintro f f' ⟨m, hm⟩
    refine ⟨-m, fun g => ?_⟩
    rw [map_neg, show f'.1 g - f.1 g = -(f.1 g - f'.1 g) by abel, hm g]
    abel
  case trans =>
    rintro f f' f'' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun g => ?_⟩
    rw [map_add, show f.1 g - f''.1 g = (f.1 g - f'.1 g) + (f'.1 g - f''.1 g) by abel, hm g, hm' g]
    abel
  obtain ⟨mB, hmB⟩ := key
  refine Quot.sound ⟨(FFBSDTransA.globalEquiv e A).symm mB, cob_of_cocG e A z.1 z'.1 mB (fun g => ?_)⟩
  have h := hmB g
  simp only [appR_eq, subR_eq] at h ⊢
  refine Eq.trans ?_ (h.trans ?_) <;> rfl

/-- **Reader A's Ш is finite once reader B's is**, for any reader-B curve with matching places and completions. -/
theorem finite_sha_of (hB : Finite (ReaderFFBSDB.Sha D (FFBSDTransA.avB e A) (sigE D e w c hc E))) :
    Finite (ReaderFFBSDA.Sha A) :=
  Finite.of_injective _ (shaMap_injective D e w c hc A E)

end FFBSDShaT4
