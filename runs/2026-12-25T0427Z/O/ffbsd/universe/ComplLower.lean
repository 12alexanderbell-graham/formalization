import Closure.FFUnivPlaceLower

/-!
# Reader A's completions across universes (row O176; the continuity lemma is a general tool)

Run 2026-12-25T0427Z, piece (v4b)(i) of `runs/2026-12-25T0027Z/O/ffbsd/UNIVERSE_ROUTE.md`. Mathlib only.
* `continuous_of_valued_eq`: a ring isomorphism between valued rings (same value monoid) that preserves the valuation is
  continuous (Mathlib's `Valued.hasBasis_nhds_zero` with `exists_div_eq_of_unit`, as in its
  `Valuation.IsEquiv.uniformContinuous_equiv`; no cross-ring form in Mathlib at the pin);
* **`kvEquivU e v : (placeEquivU e v).Kv ≃+* v.Kv`**, the completions of `K₀` and `K` at corresponding places
  (`UniformSpace.Completion.mapRingEquiv`), compatible with `toKv` (**`kvEquivU_toKv`**);
* `kvsEquivU`, `galvEquivU` (separable closures and local Galois groups of the completions); **`localEmbU`**: reader A's
  local embedding at the place of `K₀` gives one at the place of `K`, with **`localEmbU_over`** (`LocalEmb.Over` along
  `galEquivU` and `galvEquivU`).
-/

universe w v

open Valuation

namespace FFUniv

/-- **A valuation-preserving ring isomorphism of valued rings is continuous.** -/
theorem continuous_of_valued_eq {R S : Type*} [Ring R] [Ring S] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    [Valued R Γ₀] [Valued S Γ₀] (f : R ≃+* S) (hf : ∀ x, Valued.v (f x) = Valued.v x) : Continuous f := by
  refine continuous_of_continuousAt_zero f ?_
  simp_rw [ContinuousAt, map_zero, (Valued.hasBasis_nhds_zero R Γ₀).tendsto_iff (Valued.hasBasis_nhds_zero S Γ₀),
    true_and, forall_const]
  intro γ
  obtain ⟨r, s, hr₀, hs₀, hr⟩ := exists_div_eq_of_unit (Valued.v : Valuation S Γ₀) γ
  have hr' : 0 < (Valued.v : Valuation R Γ₀) (f.symm r) := by rw [← hf, f.apply_symm_apply]; exact hr₀
  have hs' : 0 < (Valued.v : Valuation R Γ₀) (f.symm s) := by rw [← hf, f.apply_symm_apply]; exact hs₀
  refine ⟨Units.mk0 ((Valued.v : Valuation R Γ₀).restrict (f.symm r) /
    (Valued.v : Valuation R Γ₀).restrict (f.symm s))
    (div_ne_zero ((restrict_pos_iff _ _).mpr hr').ne' ((restrict_pos_iff _ _).mpr hs').ne'), ?_⟩
  intro x hx
  simp only [Set.mem_ofPred_eq, Units.val_mk0] at hx ⊢
  rw [lt_div_iff₀ ((restrict_pos_iff _ _).mpr hs'), ← map_mul, restrict_lt_iff] at hx
  rw [← hr, lt_div_iff₀ ((restrict_pos_iff _ _).mpr hs₀), ← map_mul, restrict_lt_iff]
  calc (Valued.v : Valuation S Γ₀) (f x * s) = (Valued.v : Valuation R Γ₀) (x * f.symm s) := by
        rw [← hf (x * f.symm s), map_mul f, f.apply_symm_apply]
    _ < (Valued.v : Valuation R Γ₀) (f.symm r) := hx
    _ = (Valued.v : Valuation S Γ₀) r := by rw [← hf (f.symm r), f.apply_symm_apply]

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K) (v : ReaderFFBSDA.Place K)

/-- `K₀` and `K` with the corresponding valuations. -/
def withValEquivU : WithVal (placeEquivU.{w, v} e v).1 ≃+* WithVal v.1 :=
  (WithVal.equiv (placeEquivU.{w, v} e v).1).trans (e.trans (WithVal.equiv v.1).symm)

theorem valued_withValEquivU (x : WithVal (placeEquivU.{w, v} e v).1) :
    Valued.v (withValEquivU.{w, v} e v x) = Valued.v x := rfl

/-- **The completions of `K₀` and `K` at corresponding places.** -/
noncomputable def kvEquivU : (placeEquivU.{w, v} e v).Kv ≃+* v.Kv :=
  UniformSpace.Completion.mapRingEquiv (withValEquivU.{w, v} e v)
    (continuous_of_valued_eq _ (valued_withValEquivU.{w, v} e v))
    (continuous_of_valued_eq (withValEquivU.{w, v} e v).symm (fun y => by
      rw [← valued_withValEquivU.{w, v} e v, RingEquiv.apply_symm_apply]))

/-- **`kvEquivU` is compatible with `K₀ → K₀_v` and `K → K_v`.** -/
theorem kvEquivU_toKv (a : K₀) : kvEquivU.{w, v} e v ((placeEquivU.{w, v} e v).toKv a) = v.toKv (e a) := by
  have hc := continuous_of_valued_eq _ (valued_withValEquivU.{w, v} e v)
  change UniformSpace.Completion.mapRingHom (withValEquivU.{w, v} e v).toRingHom hc
    (((WithVal.equiv (placeEquivU.{w, v} e v).1).symm a : WithVal _) : UniformSpace.Completion _) = _
  exact (UniformSpace.Completion.mapRingHom_coe (f := (withValEquivU.{w, v} e v).toRingHom) hc _).trans rfl

/-- **`K₀_v^sep ≅ K_v^sep` over `kvEquivU`.** -/
noncomputable def kvsEquivU : (placeEquivU.{w, v} e v).Kvs ≃+* v.Kvs := ksEquivU.{w, v} (kvEquivU.{w, v} e v)

theorem kvsEquivU_toKvs (a : K₀) : kvsEquivU.{w, v} e v ((placeEquivU.{w, v} e v).toKvs a) = v.toKvs (e a) := by
  change ksEquivU.{w, v} (kvEquivU.{w, v} e v) (algebraMap _ _ ((placeEquivU.{w, v} e v).toKv a)) =
    algebraMap _ _ (v.toKv (e a))
  rw [ksEquivU_alg, kvEquivU_toKv]

/-- **Local Galois groups along `kvEquivU`.** -/
noncomputable def galvEquivU : v.Galv ≃* (placeEquivU.{w, v} e v).Galv := galEquivU.{w, v} (kvEquivU.{w, v} e v)

theorem galvEquivU_apply (τ : v.Galv) (x : (placeEquivU.{w, v} e v).Kvs) :
    kvsEquivU.{w, v} e v (galvEquivU.{w, v} e v τ x) = τ (kvsEquivU.{w, v} e v x) :=
  galEquivU_apply.{w, v} (kvEquivU.{w, v} e v) τ x

/-- **A local embedding of `K₀^sep` at the place of `K₀` gives one of `K^sep` at the place of `K`.** -/
noncomputable def localEmbU (E : ReaderFFBSDA.LocalEmb (placeEquivU.{w, v} e v)) : ReaderFFBSDA.LocalEmb v where
  emb := (kvsEquivU.{w, v} e v).toRingHom.comp (E.emb.comp (ksEquivU.{w, v} e).symm.toRingHom)
  hemb := RingHom.ext fun a => by
    have h1 : (ksEquivU.{w, v} e).symm (algebraMap K (ReaderFFBSDA.Ks K) a) =
        algebraMap K₀ (ReaderFFBSDA.Ks K₀) (e.symm a) := by
      rw [RingEquiv.symm_apply_eq, ksEquivU_alg, RingEquiv.apply_symm_apply]
    have h2 := congrArg (fun f => f (e.symm a)) E.hemb
    simp only [RingHom.comp_apply] at h2
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1, h2, kvsEquivU_toKvs,
      RingEquiv.apply_symm_apply]

theorem localEmbU_emb (E : ReaderFFBSDA.LocalEmb (placeEquivU.{w, v} e v)) (x : ReaderFFBSDA.Ks K₀) :
    (localEmbU.{w, v} e v E).emb (ksEquivU.{w, v} e x) = kvsEquivU.{w, v} e v (E.emb x) := by
  simp [localEmbU]

/-- **`Over` along the transports.** -/
theorem localEmbU_over (E : ReaderFFBSDA.LocalEmb (placeEquivU.{w, v} e v)) (σ : ReaderFFBSDA.GalK K)
    (τ : v.Galv) : (localEmbU.{w, v} e v E).Over σ τ ↔ E.Over (galEquivU.{w, v} e σ) (galvEquivU.{w, v} e v τ) := by
  constructor
  · intro h x
    apply (kvsEquivU.{w, v} e v).injective
    rw [galvEquivU_apply, ← localEmbU_emb, ← localEmbU_emb, galEquivU_apply]
    exact h _
  · intro h y
    obtain ⟨x, rfl⟩ := (ksEquivU.{w, v} e).surjective y
    rw [← galEquivU_apply, localEmbU_emb, localEmbU_emb, h x, galvEquivU_apply]

end FFUniv
