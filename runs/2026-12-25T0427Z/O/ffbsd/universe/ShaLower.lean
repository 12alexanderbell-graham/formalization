import Closure.FFUnivComplLower

/-!
# Reader A's Ш across universes: `Sha A` injects into `Sha (lowerAV e A)` (row O176, piece (v4c))

Run 2026-12-25T0427Z, piece (v4c) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`, in the pattern of run 2027Z's
`FFBSDShaT4` (reader A to reader B within one universe). For `e : K₀ ≃+* K` (`K₀ : Type v`, `K : Type (max v w)`) and
reader A's abelian variety `A` over `K`:
* `mksEquiv`, `locEquiv`: global and local points of `lowerAV e A` and of `A` (`ptsKs`, `ptsEquivLower`), with the
  Galois actions (`galPts_mksEquiv`, `galLoc_locEquiv`) and the restriction maps (`locPush_locEquiv`);
* `cocLower`: a cocycle of `A` gives one of `lowerAV e A` (`z ↦ mksEquiv⁻¹ ∘ z ∘ galEquivU⁻¹`), locally trivial when `z`
  is (`locTriv_cocLower`, through `placeEquivU`, `localEmbU`, `localEmbU_over`);
* **`shaLower`**, **`shaLower_injective`**, **`finite_sha_of_lower`**: `Finite (Sha (lowerAV e A)) → Finite (Sha A)`.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj

namespace FFUniv

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K) (A : ReaderFFBSDA.AbelianVariety K)

/-- Global points `(lowerAV e A)(K₀^sep) ≅ A(K^sep)`. -/
noncomputable def mksEquiv : ReaderFFBSDA.MKs (lowerAV.{w, v} e A) ≃+ ReaderFFBSDA.MKs A :=
  MulEquiv.toAdditive (ptsKs.{w, v} e A)

theorem galPts_mksEquiv (σ : ReaderFFBSDA.GalK K) (P : ReaderFFBSDA.MKs (lowerAV.{w, v} e A)) :
    ReaderFFBSDA.galPts A σ (mksEquiv.{w, v} e A P) =
      mksEquiv.{w, v} e A (ReaderFFBSDA.galPts (lowerAV.{w, v} e A) (galEquivU.{w, v} e σ) P) := by
  apply Additive.toMul.injective
  exact (ptsKs_galPts.{w, v} e A σ (Additive.toMul P)).symm

theorem mksEquiv_galPts (σ₀ : ReaderFFBSDA.GalK K₀) (P : ReaderFFBSDA.MKs (lowerAV.{w, v} e A)) :
    mksEquiv.{w, v} e A (ReaderFFBSDA.galPts (lowerAV.{w, v} e A) σ₀ P) =
      ReaderFFBSDA.galPts A ((galEquivU.{w, v} e).symm σ₀) (mksEquiv.{w, v} e A P) := by
  rw [galPts_mksEquiv, MulEquiv.apply_symm_apply]

variable (v : ReaderFFBSDA.Place K)

theorem toKvs_comp : v.toKvs.comp e.toRingHom = (kvsEquivU.{w, v} e v).toRingHom.comp (placeEquivU.{w, v} e v).toKvs :=
  RingHom.ext fun a => (kvsEquivU_toKvs.{w, v} e v a).symm

/-- Local points at corresponding places. -/
noncomputable def locEquiv :
    ReaderFFBSDA.PtsAdd (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v).toKvs ≃+ ReaderFFBSDA.PtsAdd A v.toKvs :=
  MulEquiv.toAdditive (ptsEquivLower.{w, v} e A (kvsEquivU.{w, v} e v) _ _ (toKvs_comp.{w, v} e v))

theorem locPush_locEquiv (E : ReaderFFBSDA.LocalEmb (placeEquivU.{w, v} e v))
    (P : ReaderFFBSDA.MKs (lowerAV.{w, v} e A)) :
    ReaderFFBSDA.locPush A (localEmbU.{w, v} e v E) (mksEquiv.{w, v} e A P) =
      locEquiv.{w, v} e A v (ReaderFFBSDA.locPush (lowerAV.{w, v} e A) E P) := by
  apply Additive.toMul.injective
  exact (ptsEquivLower_ptsMap.{w, v} e A (ksEquivU.{w, v} e) _ _ (ksEquivU_comp.{w, v} e) (kvsEquivU.{w, v} e v) _ _
    (toKvs_comp.{w, v} e v) E.emb (localEmbU.{w, v} e v E).emb
    (RingHom.ext fun x => localEmbU_emb.{w, v} e v E x) E.hemb (localEmbU.{w, v} e v E).hemb
    (Additive.toMul P)).symm

theorem galLoc_locEquiv (τ : v.Galv) (P : ReaderFFBSDA.PtsAdd (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v).toKvs) :
    ReaderFFBSDA.galLoc A v τ (locEquiv.{w, v} e A v P) =
      locEquiv.{w, v} e A v (ReaderFFBSDA.galLoc (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v)
        (galvEquivU.{w, v} e v τ) P) := by
  apply Additive.toMul.injective
  exact (ptsEquivLower_ptsMap.{w, v} e A (kvsEquivU.{w, v} e v) _ _ (toKvs_comp.{w, v} e v) (kvsEquivU.{w, v} e v) _ _
    (toKvs_comp.{w, v} e v) (galvEquivU.{w, v} e v τ).toRingHom τ.toRingHom
    (RingHom.ext fun x => (galvEquivU_apply.{w, v} e v τ x).symm) _ _ (Additive.toMul P)).symm

/-- **A cocycle of `A` gives one of the lowered abelian variety.** -/
noncomputable def cocLower (z : ReaderFFBSDA.Cocycle A) : ReaderFFBSDA.Cocycle (lowerAV.{w, v} e A) where
  f σ₀ := (mksEquiv.{w, v} e A).symm (z.f ((galEquivU.{w, v} e).symm σ₀))
  cont := (z.cont.comp_continuous (continuous_galEquivU_symm.{w, v} e)).comp _
  cocycle σ₀ τ₀ := by
    apply (mksEquiv.{w, v} e A).injective
    rw [map_add, mksEquiv_galPts, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      map_mul, z.cocycle]

theorem locTriv_cocLower (z : ReaderFFBSDA.Cocycle A) (hz : z.LocTriv) : (cocLower.{w, v} e A z).LocTriv := by
  intro v₀ E₀
  obtain ⟨v, rfl⟩ := (placeEquivU.{w, v} e).surjective v₀
  obtain ⟨m, hm⟩ := hz v (localEmbU.{w, v} e v E₀)
  refine ⟨(locEquiv.{w, v} e A v).symm m, fun τ₀ σ₀ hO => ?_⟩
  apply (locEquiv.{w, v} e A v).injective
  have key := galLoc_locEquiv.{w, v} e A v ((galvEquivU.{w, v} e v).symm τ₀) ((locEquiv.{w, v} e A v).symm m)
  rw [MulEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at key
  have hO' : (localEmbU.{w, v} e v E₀).Over ((galEquivU.{w, v} e).symm σ₀) ((galvEquivU.{w, v} e v).symm τ₀) := by
    rw [localEmbU_over, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
    exact hO
  have hz' : mksEquiv.{w, v} e A ((cocLower.{w, v} e A z).f σ₀) = z.f ((galEquivU.{w, v} e).symm σ₀) :=
    AddEquiv.apply_symm_apply _ _
  calc locEquiv.{w, v} e A v (ReaderFFBSDA.locPush (lowerAV.{w, v} e A) E₀ ((cocLower.{w, v} e A z).f σ₀))
      = ReaderFFBSDA.locPush A (localEmbU.{w, v} e v E₀) (mksEquiv.{w, v} e A ((cocLower.{w, v} e A z).f σ₀)) :=
        (locPush_locEquiv.{w, v} e A v E₀ _).symm
    _ = ReaderFFBSDA.locPush A (localEmbU.{w, v} e v E₀) (z.f ((galEquivU.{w, v} e).symm σ₀)) := by rw [hz']
    _ = ReaderFFBSDA.galLoc A v ((galvEquivU.{w, v} e v).symm τ₀) m - m := hm _ _ hO'
    _ = locEquiv.{w, v} e A v (ReaderFFBSDA.galLoc (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v) τ₀
          ((locEquiv.{w, v} e A v).symm m)) - m := by rw [key]
    _ = locEquiv.{w, v} e A v (ReaderFFBSDA.galLoc (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v) τ₀
          ((locEquiv.{w, v} e A v).symm m) - (locEquiv.{w, v} e A v).symm m) := by
        have hs := map_sub (locEquiv.{w, v} e A v) (ReaderFFBSDA.galLoc (lowerAV.{w, v} e A) (placeEquivU.{w, v} e v) τ₀
          ((locEquiv.{w, v} e A v).symm m)) ((locEquiv.{w, v} e A v).symm m)
        rw [AddEquiv.apply_symm_apply] at hs
        exact hs.symm

/-- **The map `Sha A → Sha (lowerAV e A)`.** -/
noncomputable def shaLower : ReaderFFBSDA.Sha A → ReaderFFBSDA.Sha (lowerAV.{w, v} e A) :=
  Quot.lift (fun z => Quot.mk _ ⟨cocLower.{w, v} e A z.1, locTriv_cocLower.{w, v} e A z.1 z.2⟩)
    (fun z z' ⟨m, hm⟩ => Quot.sound ⟨(mksEquiv.{w, v} e A).symm m, fun σ₀ => by
      apply (mksEquiv.{w, v} e A).injective
      change mksEquiv.{w, v} e A ((mksEquiv.{w, v} e A).symm (z.1.f ((galEquivU.{w, v} e).symm σ₀)) -
        (mksEquiv.{w, v} e A).symm (z'.1.f ((galEquivU.{w, v} e).symm σ₀))) = _
      rw [map_sub, map_sub, mksEquiv_galPts, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
        AddEquiv.apply_symm_apply, hm]⟩)

/-- A relation that is reflexive, symmetric and transitive contains its equivalence closure. -/
theorem eqvGen_rel' {α : Type*} {r : α → α → Prop} (hrefl : ∀ a, r a a) (hsymm : ∀ a b, r a b → r b a)
    (htrans : ∀ a b c, r a b → r b c → r a c) {a b : α} (h : Relation.EqvGen r a b) : r a b :=
  (Equivalence.eqvGen_iff ⟨hrefl, fun {x y} => hsymm x y, fun {x y z} => htrans x y z⟩).mp h

/-- **`shaLower` is injective.** -/
theorem shaLower_injective : Function.Injective (shaLower.{w, v} e A) := by
  intro a b
  induction a using Quot.ind with | mk z => ?_
  induction b using Quot.ind with | mk z' => ?_
  intro h
  refine (fun key => ?_) (eqvGen_rel' ?refl ?symm ?trans (Quot.eqvGen_exact h))
  case refl =>
    intro f
    exact ⟨0, fun g => by simp⟩
  case symm =>
    rintro f f' ⟨m, hm⟩
    refine ⟨-m, fun g => ?_⟩
    rw [map_neg, show f'.1.f g - f.1.f g = -(f.1.f g - f'.1.f g) by abel, hm g]
    abel
  case trans =>
    rintro f f' f'' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', fun g => ?_⟩
    rw [map_add, show f.1.f g - f''.1.f g = (f.1.f g - f'.1.f g) + (f'.1.f g - f''.1.f g) by abel, hm g, hm' g]
    abel
  obtain ⟨m₀, hm₀⟩ := key
  refine Quot.sound ⟨mksEquiv.{w, v} e A m₀, fun σ => ?_⟩
  have h1 := hm₀ (galEquivU.{w, v} e σ)
  change (mksEquiv.{w, v} e A).symm (z.1.f ((galEquivU.{w, v} e).symm (galEquivU.{w, v} e σ))) -
    (mksEquiv.{w, v} e A).symm (z'.1.f ((galEquivU.{w, v} e).symm (galEquivU.{w, v} e σ))) = _ at h1
  rw [MulEquiv.symm_apply_apply] at h1
  have h2 := congrArg (mksEquiv.{w, v} e A) h1
  rw [map_sub, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, ← galPts_mksEquiv] at h2
  exact h2

/-- **Reader A's Ш over `K` is finite once that of the lowered abelian variety over `K₀` is.** -/
theorem finite_sha_of_lower (h : Finite (ReaderFFBSDA.Sha (lowerAV.{w, v} e A))) : Finite (ReaderFFBSDA.Sha A) :=
  Finite.of_injective _ (shaLower_injective.{w, v} e A)

end FFUniv
