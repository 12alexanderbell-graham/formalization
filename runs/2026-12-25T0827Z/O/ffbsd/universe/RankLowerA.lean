import Closure.FFUnivComplLower

/-!
# Reader A's L-function and rank across universes (row O176; the linear-algebra lemma is a general tool)

Run 2026-12-25T0827Z, reader A's rank claim at every universe (STATE step 2 of run 0627Z). For `e : K₀ ≃+* K` with
`K₀ : Type v`, `K : Type (max v w)` and reader A's abelian variety `A` over `K`, along `FFUniv.lowerAV e A`:

* `kvEquivU_le_one`: the completions' isomorphism `kvEquivU` preserves valuation `≤ 1` (density, clopen unit ball);
* `int_iffU`, `max_iffU`, `inertia_iffU`, **`frob_iffU`**: reader A's integrality, maximal ideal, local inertia and
  geometric Frobenius on `K_v^sep` move along `kvsEquivU`, `galvEquivU`; `card_placeEquivU`: `#k(v)` is unchanged;
* `localEmbD`, `localEmbD_over`, **`lowerChoice`**: a local choice of reader A at `v` gives one at `placeEquivU e v`;
  **`lowerFamily`** does it for a whole family (`Equiv.piCongrLeft`);
* `tateEquiv`, `tateEquiv_galTate`, `h1Equiv`, `h1Equiv_galH1`: reader A's Tate module and `H¹` with their Galois
  actions, along `ptsKs`;
* `localPoly_congr` (general): the `dite` of reader A's `localPolyQl` is invariant under a linear isomorphism that
  conjugates the endomorphisms and matches the subspaces;
* **`localPolyQl_lower`**, `localPolyZ_lower`, **`lfun_lower`** (reader A's `Lfun` of the lowered variety with the
  lowered family IS reader A's `Lfun`), `hint_lower`, **`rankAK_lower`**, `ringChar_eq`.
-/

universe w v

open CategoryTheory Limits AlgebraicGeometry MonObj Polynomial

namespace FFUniv

/-- **General: reader A's local-polynomial `dite` is invariant under conjugation by a linear isomorphism.** -/
theorem localPoly_congr {R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (H : M ≃ₗ[R] N) (F₀ : M →ₗ[R] M) (F : N →ₗ[R] N) (hF : ∀ x, H (F₀ x) = F (H x))
    (W₀ : Submodule R M) (W : Submodule R N) (hW : ∀ x, x ∈ W₀ ↔ H x ∈ W) :
    (open Classical in
      if h : (∀ x ∈ W₀, F₀ x ∈ W₀) ∧ FiniteDimensional R W₀ then
        haveI := h.2; (LinearMap.charpoly (F₀.restrict h.1)).reverse else 1) =
    (open Classical in
      if h : (∀ x ∈ W, F x ∈ W) ∧ FiniteDimensional R W then
        haveI := h.2; (LinearMap.charpoly (F.restrict h.1)).reverse else 1) := by
  have hmap : W₀.map (H : M →ₗ[R] N) = W := by
    ext y
    rw [Submodule.mem_map_equiv, hW, LinearEquiv.apply_symm_apply]
  let eW : W₀ ≃ₗ[R] W := H.ofSubmodules W₀ W hmap
  have hinv : (∀ x ∈ W₀, F₀ x ∈ W₀) ↔ (∀ x ∈ W, F x ∈ W) := by
    constructor
    · intro h y hy
      have hy' : H.symm y ∈ W₀ := by rw [hW, LinearEquiv.apply_symm_apply]; exact hy
      have := (hW _).mp (h _ hy')
      rwa [hF, LinearEquiv.apply_symm_apply] at this
    · intro h x hx
      rw [hW, hF]
      exact h _ ((hW x).mp hx)
  have hfd : FiniteDimensional R W₀ ↔ FiniteDimensional R W :=
    ⟨fun _ => LinearEquiv.finiteDimensional eW, fun _ => LinearEquiv.finiteDimensional eW.symm⟩
  by_cases h : (∀ x ∈ W₀, F₀ x ∈ W₀) ∧ FiniteDimensional R W₀
  · have h' : (∀ x ∈ W, F x ∈ W) ∧ FiniteDimensional R W := ⟨hinv.mp h.1, hfd.mp h.2⟩
    rw [dif_pos h, dif_pos h']
    haveI := h.2
    haveI := h'.2
    congr 1
    rw [← eW.charpoly_conj (F₀.restrict h.1)]
    congr 1
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [LinearEquiv.conj_apply]
    change H (F₀ (H.symm y.1)) = F y.1
    rw [hF, LinearEquiv.apply_symm_apply]
  · have h' : ¬ ((∀ x ∈ W, F x ∈ W) ∧ FiniteDimensional R W) := fun h' => h ⟨hinv.mpr h'.1, hfd.mpr h'.2⟩
    rw [dif_neg h, dif_neg h']

section Local

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K) (v : ReaderFFBSDA.Place K)

theorem continuous_kvEquivU : Continuous (kvEquivU.{w, v} e v) := by
  have hc := continuous_of_valued_eq _ (valued_withValEquivU.{w, v} e v)
  change Continuous (fun z => UniformSpace.Completion.mapRingHom (withValEquivU.{w, v} e v).toRingHom hc z)
  exact UniformSpace.Completion.continuous_map

/-- **`kvEquivU` preserves valuation `≤ 1`.** -/
theorem kvEquivU_le_one (z : (placeEquivU.{w, v} e v).Kv) :
    Valued.v (kvEquivU.{w, v} e v z) ≤ 1 ↔ Valued.v z ≤ 1 := by
  have hφ := continuous_kvEquivU.{w, v} e v
  have hB := Valued.isClopen_integer (placeEquivU.{w, v} e v).Kv
  have hB' := Valued.isClopen_integer v.Kv
  have hS : IsClosed {z : (placeEquivU.{w, v} e v).Kv | Valued.v (kvEquivU.{w, v} e v z) ≤ 1 ↔ Valued.v z ≤ 1} := by
    have hset : {z : (placeEquivU.{w, v} e v).Kv | Valued.v (kvEquivU.{w, v} e v z) ≤ 1 ↔ Valued.v z ≤ 1} =
        ((kvEquivU.{w, v} e v) ⁻¹' ((Valued.v : Valuation v.Kv _).integer : Set v.Kv) ∩
            ((Valued.v : Valuation (placeEquivU.{w, v} e v).Kv _).integer : Set (placeEquivU.{w, v} e v).Kv)) ∪
          (((kvEquivU.{w, v} e v) ⁻¹' ((Valued.v : Valuation v.Kv _).integer : Set v.Kv))ᶜ ∩
            ((Valued.v : Valuation (placeEquivU.{w, v} e v).Kv _).integer : Set (placeEquivU.{w, v} e v).Kv)ᶜ) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        SetLike.mem_coe, Valuation.mem_integer_iff]
      tauto
    rw [hset]
    exact ((hB'.isClosed.preimage hφ).inter hB.isClosed).union
      ((hB'.isOpen.preimage hφ).isClosed_compl.inter hB.isOpen.isClosed_compl)
  refine UniformSpace.Completion.induction_on z hS fun a => ?_
  have hc := continuous_of_valued_eq _ (valued_withValEquivU.{w, v} e v)
  have h1 : kvEquivU.{w, v} e v (a : (placeEquivU.{w, v} e v).Kv) =
      ((withValEquivU.{w, v} e v a : WithVal v.1) : v.Kv) :=
    UniformSpace.Completion.mapRingHom_coe (f := (withValEquivU.{w, v} e v).toRingHom) hc a
  show Valued.v (kvEquivU.{w, v} e v (a : (placeEquivU.{w, v} e v).Kv)) ≤ 1 ↔
    Valued.v (a : (placeEquivU.{w, v} e v).Kv) ≤ 1
  rw [h1, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply, valued_withValEquivU]

theorem kvsEquivU_alg (z : (placeEquivU.{w, v} e v).Kv) :
    kvsEquivU.{w, v} e v (algebraMap _ (placeEquivU.{w, v} e v).Kvs z) =
      algebraMap v.Kv v.Kvs (kvEquivU.{w, v} e v z) :=
  ksEquivU_alg.{w, v} (kvEquivU.{w, v} e v) z

theorem aeval_kvsEquivU (y : (placeEquivU.{w, v} e v).Kvs) (P : Polynomial (placeEquivU.{w, v} e v).Kv) :
    kvsEquivU.{w, v} e v (aeval y P) = aeval (kvsEquivU.{w, v} e v y) (P.map (kvEquivU.{w, v} e v).toRingHom) := by
  rw [aeval_def, aeval_def, eval₂_map]
  have h := Polynomial.hom_eval₂ P (algebraMap _ (placeEquivU.{w, v} e v).Kvs) (kvsEquivU.{w, v} e v).toRingHom y
  have hc : (kvsEquivU.{w, v} e v).toRingHom.comp (algebraMap _ (placeEquivU.{w, v} e v).Kvs) =
      (algebraMap v.Kv v.Kvs).comp (kvEquivU.{w, v} e v).toRingHom :=
    RingHom.ext fun z => kvsEquivU_alg.{w, v} e v z
  rw [hc] at h
  exact h

/-- **Reader A's integrality on `K_v^sep` moves along `kvsEquivU`.** -/
theorem int_iffU (y : (placeEquivU.{w, v} e v).Kvs) :
    (placeEquivU.{w, v} e v).IsIntegralKvs y ↔ v.IsIntegralKvs (kvsEquivU.{w, v} e v y) := by
  constructor
  · rintro ⟨P, hm, hc, h0⟩
    refine ⟨P.map (kvEquivU.{w, v} e v).toRingHom, hm.map _, fun n => ?_, ?_⟩
    · rw [coeff_map]
      exact (kvEquivU_le_one.{w, v} e v _).mpr (hc n)
    · rw [← aeval_kvsEquivU, h0, map_zero]
  · rintro ⟨P, hm, hc, h0⟩
    refine ⟨P.map (kvEquivU.{w, v} e v).symm.toRingHom, hm.map _, fun n => ?_, ?_⟩
    · rw [coeff_map, ← kvEquivU_le_one.{w, v} e v]
      have : kvEquivU.{w, v} e v ((kvEquivU.{w, v} e v).symm.toRingHom (P.coeff n)) = P.coeff n :=
        RingEquiv.apply_symm_apply _ _
      rw [this]
      exact hc n
    · apply (kvsEquivU.{w, v} e v).injective
      rw [aeval_kvsEquivU, map_zero, Polynomial.map_map, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingEquiv.comp_symm, Polynomial.map_id]
      exact h0

theorem max_iffU (y : (placeEquivU.{w, v} e v).Kvs) :
    (placeEquivU.{w, v} e v).IsMaxKvs y ↔ v.IsMaxKvs (kvsEquivU.{w, v} e v y) := by
  unfold ReaderFFBSDA.Place.IsMaxKvs
  rw [int_iffU.{w, v} e v, int_iffU.{w, v} e v, map_inv₀, map_eq_zero_iff _ (kvsEquivU.{w, v} e v).injective]

/-- Reader A's valuation rings at corresponding places, along `e`. -/
def vsEquivU : (placeEquivU.{w, v} e v).1.valuationSubring ≃+* v.1.valuationSubring where
  toFun a := ⟨e a.1, by
    rw [Valuation.mem_valuationSubring_iff]
    exact (Valuation.mem_valuationSubring_iff _ _).mp a.2⟩
  invFun b := ⟨e.symm b.1, by
    rw [Valuation.mem_valuationSubring_iff, placeEquivU_apply, RingEquiv.apply_symm_apply]
    exact (Valuation.mem_valuationSubring_iff _ _).mp b.2⟩
  left_inv a := Subtype.ext (RingEquiv.symm_apply_apply _ _)
  right_inv b := Subtype.ext (RingEquiv.apply_symm_apply _ _)
  map_mul' a b := Subtype.ext (map_mul e a.1 b.1)
  map_add' a b := Subtype.ext (map_add e a.1 b.1)

/-- **`#k(v)` is unchanged along `placeEquivU`.** -/
theorem card_placeEquivU : (placeEquivU.{w, v} e v).card = v.card :=
  Nat.card_congr (IsLocalRing.ResidueField.mapEquiv (vsEquivU.{w, v} e v)).toEquiv

/-- **Reader A's local inertia moves along `galvEquivU`.** -/
theorem inertia_iffU (τ : v.Galv) :
    ReaderFFBSDA.IsInertiaLoc (placeEquivU.{w, v} e v) (galvEquivU.{w, v} e v τ) ↔ ReaderFFBSDA.IsInertiaLoc v τ := by
  unfold ReaderFFBSDA.IsInertiaLoc
  constructor
  · intro h z hz
    obtain ⟨y, rfl⟩ := (kvsEquivU.{w, v} e v).surjective z
    rw [← galvEquivU_apply, ← map_sub, ← max_iffU]
    exact h y ((int_iffU.{w, v} e v y).mpr hz)
  · intro h y hy
    rw [max_iffU, map_sub, galvEquivU_apply]
    exact h _ ((int_iffU.{w, v} e v y).mp hy)

/-- **Reader A's local geometric Frobenius moves along `galvEquivU`.** -/
theorem frob_iffU (τ : v.Galv) :
    ReaderFFBSDA.IsGeomFrobLoc (placeEquivU.{w, v} e v) (galvEquivU.{w, v} e v τ) ↔ ReaderFFBSDA.IsGeomFrobLoc v τ := by
  unfold ReaderFFBSDA.IsGeomFrobLoc
  rw [card_placeEquivU]
  constructor
  · intro h z hz
    obtain ⟨y, rfl⟩ := (kvsEquivU.{w, v} e v).surjective z
    rw [← galvEquivU_apply, ← map_pow, ← map_sub, ← max_iffU]
    exact h y ((int_iffU.{w, v} e v y).mpr hz)
  · intro h y hy
    rw [max_iffU, map_sub, map_pow, galvEquivU_apply]
    exact h _ ((int_iffU.{w, v} e v y).mp hy)

/-- **A local embedding at `v` gives one at `placeEquivU e v`.** -/
noncomputable def localEmbD (E : ReaderFFBSDA.LocalEmb v) : ReaderFFBSDA.LocalEmb (placeEquivU.{w, v} e v) where
  emb := (kvsEquivU.{w, v} e v).symm.toRingHom.comp (E.emb.comp (ksEquivU.{w, v} e).toRingHom)
  hemb := RingHom.ext fun a => by
    have h2 := congrArg (fun f => f (e a)) E.hemb
    simp only [RingHom.comp_apply] at h2
    change (kvsEquivU.{w, v} e v).symm (E.emb (ksEquivU.{w, v} e (algebraMap K₀ (ReaderFFBSDA.Ks K₀) a))) =
      (placeEquivU.{w, v} e v).toKvs a
    rw [ksEquivU_alg, h2, RingEquiv.symm_apply_eq, kvsEquivU_toKvs]

theorem localEmbD_emb (E : ReaderFFBSDA.LocalEmb v) (x : ReaderFFBSDA.Ks K₀) :
    (localEmbD.{w, v} e v E).emb x = (kvsEquivU.{w, v} e v).symm (E.emb (ksEquivU.{w, v} e x)) := rfl

/-- **`Over` along the transports.** -/
theorem localEmbD_over (E : ReaderFFBSDA.LocalEmb v) (σ : ReaderFFBSDA.GalK K) (τ : v.Galv) :
    (localEmbD.{w, v} e v E).Over (galEquivU.{w, v} e σ) (galvEquivU.{w, v} e v τ) ↔ E.Over σ τ := by
  unfold ReaderFFBSDA.LocalEmb.Over
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := (ksEquivU.{w, v} e).surjective y
    have hx := h x
    rw [localEmbD_emb, localEmbD_emb, galEquivU_apply] at hx
    have hx' := congrArg (kvsEquivU.{w, v} e v) hx
    rw [RingEquiv.apply_symm_apply, galvEquivU_apply, RingEquiv.apply_symm_apply] at hx'
    exact hx'
  · intro h x
    rw [localEmbD_emb, localEmbD_emb, galEquivU_apply, h, RingEquiv.symm_apply_eq, galvEquivU_apply,
      RingEquiv.apply_symm_apply]

/-- **A local choice of reader A at `v` gives one at `placeEquivU e v`.** -/
noncomputable def lowerChoice (c : ReaderFFBSDA.LocalChoice v) : ReaderFFBSDA.LocalChoice (placeEquivU.{w, v} e v) where
  toLocalEmb := localEmbD.{w, v} e v c.toLocalEmb
  frob := galEquivU.{w, v} e c.frob
  hfrob := by
    obtain ⟨τ, hO, hF⟩ := c.hfrob
    exact ⟨galvEquivU.{w, v} e v τ, (localEmbD_over.{w, v} e v _ _ _).mpr hO, (frob_iffU.{w, v} e v τ).mpr hF⟩

theorem mem_inertia_lower (E : ReaderFFBSDA.LocalEmb v) (σ : ReaderFFBSDA.GalK K) :
    galEquivU.{w, v} e σ ∈ ReaderFFBSDA.inertia (localEmbD.{w, v} e v E) ↔ σ ∈ ReaderFFBSDA.inertia E := by
  constructor
  · rintro ⟨τ₀, hO, hI⟩
    obtain ⟨τ, rfl⟩ := (galvEquivU.{w, v} e v).surjective τ₀
    exact ⟨τ, (localEmbD_over.{w, v} e v E σ τ).mp hO, (inertia_iffU.{w, v} e v τ).mp hI⟩
  · rintro ⟨τ, hO, hI⟩
    exact ⟨galvEquivU.{w, v} e v τ, (localEmbD_over.{w, v} e v E σ τ).mpr hO, (inertia_iffU.{w, v} e v τ).mpr hI⟩

end Local

section Family

variable {K₀ : Type v} {K : Type (max v w)} [Field K₀] [Field K] (e : K₀ ≃+* K)

/-- **A family of local choices of reader A over `K` gives one over `K₀`.** -/
noncomputable def lowerFamily (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v) :
    ∀ v₀ : ReaderFFBSDA.Place K₀, ReaderFFBSDA.LocalChoice v₀ :=
  Equiv.piCongrLeft (fun v₀ : ReaderFFBSDA.Place K₀ => ReaderFFBSDA.LocalChoice v₀) (placeEquivU.{w, v} e)
    (fun v => lowerChoice.{w, v} e v (cf v))

theorem lowerFamily_apply (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v) (v : ReaderFFBSDA.Place K) :
    lowerFamily.{w, v} e cf (placeEquivU.{w, v} e v) = lowerChoice.{w, v} e v (cf v) :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

include e in
/-- `ℓ ≠ char` moves along `e`. -/
theorem ringChar_eq : ringChar K₀ = ringChar K := by
  have h : ∀ n : ℕ, ((n : K₀) = 0 ↔ (n : K) = 0) := fun n => by
    rw [← map_natCast e n, map_eq_zero_iff e e.injective]
  apply Nat.dvd_antisymm
  · exact (ringChar.spec K₀ _).mp ((h _).mpr (ringChar.Nat.cast_ringChar))
  · exact (ringChar.spec K _).mp ((h _).mp (ringChar.Nat.cast_ringChar))

variable (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime]

/-- A Tate-module element of reader A as the homomorphism it is (`Tate` is a `def`). -/
def tateHom {L : Type*} [Field L] {B : ReaderFFBSDA.AbelianVariety L} (t : ReaderFFBSDA.Tate ℓ B) :
    ReaderFFBSDA.QZ ℓ →+ ReaderFFBSDA.PtsAdd B (algebraMap L (ReaderFFBSDA.Ks L)) := t

/-- `ptsKs` on reader A's additive points. -/
noncomputable def ptsKsAdd :
    ReaderFFBSDA.PtsAdd (lowerAV.{w, v} e A) (algebraMap K₀ (ReaderFFBSDA.Ks K₀)) ≃+
      ReaderFFBSDA.PtsAdd A (algebraMap K (ReaderFFBSDA.Ks K)) :=
  MulEquiv.toAdditive (ptsKs.{w, v} e A)

theorem ptsKsAdd_galPts (σ : ReaderFFBSDA.GalK K)
    (P : ReaderFFBSDA.PtsAdd (lowerAV.{w, v} e A) (algebraMap K₀ (ReaderFFBSDA.Ks K₀))) :
    ptsKsAdd.{w, v} e A (ReaderFFBSDA.galPts (lowerAV.{w, v} e A) (galEquivU.{w, v} e σ) P) =
      ReaderFFBSDA.galPts A σ (ptsKsAdd.{w, v} e A P) :=
  congrArg Additive.ofMul (ptsKs_galPts.{w, v} e A σ (Additive.toMul P))

/-- **Reader A's Tate modules along `ptsKs`.** -/
noncomputable def tateEquiv : ReaderFFBSDA.Tate ℓ (lowerAV.{w, v} e A) ≃ₗ[ℤ_[ℓ]] ReaderFFBSDA.Tate ℓ A where
  toFun t := (ptsKsAdd.{w, v} e A).toAddMonoidHom.comp t
  invFun t := (ptsKsAdd.{w, v} e A).symm.toAddMonoidHom.comp t
  map_add' a b := AddMonoidHom.comp_add _ a b
  map_smul' _ _ := rfl
  left_inv t := AddMonoidHom.ext (M := ReaderFFBSDA.QZ ℓ) fun x =>
    (ptsKsAdd.{w, v} e A).symm_apply_apply (tateHom ℓ t x)
  right_inv t := AddMonoidHom.ext (M := ReaderFFBSDA.QZ ℓ) fun x =>
    (ptsKsAdd.{w, v} e A).apply_symm_apply (tateHom ℓ t x)

theorem tateEquiv_galTate (σ : ReaderFFBSDA.GalK K) (t : ReaderFFBSDA.Tate ℓ (lowerAV.{w, v} e A)) :
    tateEquiv.{w, v} e A ℓ (ReaderFFBSDA.galTate ℓ (lowerAV.{w, v} e A) (galEquivU.{w, v} e σ) t) =
      ReaderFFBSDA.galTate ℓ A σ (tateEquiv.{w, v} e A ℓ t) :=
  AddMonoidHom.ext (M := ReaderFFBSDA.QZ ℓ) fun x =>
    ptsKsAdd_galPts.{w, v} e A σ (tateHom ℓ t x)

/-- **Reader A's `H¹` along `tateEquiv`.** -/
noncomputable def h1Equiv : ReaderFFBSDA.H1 ℓ (lowerAV.{w, v} e A) ≃ₗ[ℚ_[ℓ]] ReaderFFBSDA.H1 ℓ A where
  toFun f := f ∘ₗ (tateEquiv.{w, v} e A ℓ).symm.toLinearMap
  invFun f := f ∘ₗ (tateEquiv.{w, v} e A ℓ).toLinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := LinearMap.ext fun t => by simp
  right_inv f := LinearMap.ext fun t => by simp

theorem h1Equiv_galH1 (σ : ReaderFFBSDA.GalK K) (f : ReaderFFBSDA.H1 ℓ (lowerAV.{w, v} e A)) :
    h1Equiv.{w, v} e A ℓ (ReaderFFBSDA.galH1 ℓ (lowerAV.{w, v} e A) (galEquivU.{w, v} e σ) f) =
      ReaderFFBSDA.galH1 ℓ A σ (h1Equiv.{w, v} e A ℓ f) := by
  apply LinearMap.ext
  intro t
  change f (ReaderFFBSDA.galTate ℓ (lowerAV.{w, v} e A) (galEquivU.{w, v} e σ)⁻¹ ((tateEquiv.{w, v} e A ℓ).symm t)) =
    f ((tateEquiv.{w, v} e A ℓ).symm (ReaderFFBSDA.galTate ℓ A σ⁻¹ t))
  congr 1
  rw [← map_inv (galEquivU.{w, v} e) σ, eq_comm, LinearEquiv.symm_apply_eq, tateEquiv_galTate,
    LinearEquiv.apply_symm_apply]

theorem mem_inertiaInv_lower (v : ReaderFFBSDA.Place K) (E : ReaderFFBSDA.LocalEmb v)
    (f : ReaderFFBSDA.H1 ℓ (lowerAV.{w, v} e A)) :
    f ∈ ReaderFFBSDA.inertiaInv ℓ (lowerAV.{w, v} e A) (localEmbD.{w, v} e v E) ↔
      h1Equiv.{w, v} e A ℓ f ∈ ReaderFFBSDA.inertiaInv ℓ A E := by
  simp only [ReaderFFBSDA.inertiaInv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h σ hσ
    have := h (galEquivU.{w, v} e σ) ((mem_inertia_lower.{w, v} e v E σ).mpr hσ)
    rw [← h1Equiv_galH1, this]
  · intro h σ₀ hσ₀
    obtain ⟨σ, rfl⟩ := (galEquivU.{w, v} e).surjective σ₀
    apply (h1Equiv.{w, v} e A ℓ).injective
    rw [h1Equiv_galH1]
    exact h σ ((mem_inertia_lower.{w, v} e v E σ).mp hσ₀)

/-- **Reader A's `localPolyQl` of the lowered variety at the lowered choice is reader A's `localPolyQl`.** -/
theorem localPolyQl_lower (v : ReaderFFBSDA.Place K) (c : ReaderFFBSDA.LocalChoice v) :
    ReaderFFBSDA.localPolyQl ℓ (lowerAV.{w, v} e A) (lowerChoice.{w, v} e v c) = ReaderFFBSDA.localPolyQl ℓ A c := by
  unfold ReaderFFBSDA.localPolyQl
  exact localPoly_congr (h1Equiv.{w, v} e A ℓ) _ _ (h1Equiv_galH1.{w, v} e A ℓ c.frob) _ _
    (mem_inertiaInv_lower.{w, v} e A ℓ v c.toLocalEmb)

theorem localPolyZ_lower (v : ReaderFFBSDA.Place K) (c : ReaderFFBSDA.LocalChoice v) :
    ReaderFFBSDA.localPolyZ ℓ (lowerAV.{w, v} e A) (lowerChoice.{w, v} e v c) = ReaderFFBSDA.localPolyZ ℓ A c := by
  unfold ReaderFFBSDA.localPolyZ
  rw [localPolyQl_lower]

/-- **Reader A's L-function of the lowered variety, with the lowered family, IS reader A's L-function.** -/
theorem lfun_lower (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v) (s : ℂ) :
    ReaderFFBSDA.Lfun ℓ (lowerAV.{w, v} e A) (lowerFamily.{w, v} e cf) s = ReaderFFBSDA.Lfun ℓ A cf s := by
  unfold ReaderFFBSDA.Lfun
  rw [← (placeEquivU.{w, v} e).tprod_eq]
  refine tprod_congr fun v => ?_
  rw [lowerFamily_apply, localPolyZ_lower, card_placeEquivU]

/-- Reader A's integrality hypothesis moves to the lowered family. -/
theorem hint_lower (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v)) :
    ∀ v₀, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) =
      ReaderFFBSDA.localPolyQl ℓ (lowerAV.{w, v} e A) (lowerFamily.{w, v} e cf v₀) := by
  intro v₀
  obtain ⟨v, rfl⟩ := (placeEquivU.{w, v} e).surjective v₀
  rw [lowerFamily_apply, localPolyQl_lower]
  exact hint v

/-- **Reader A's `rank_ℤ A(K)` is unchanged by lowering.** -/
theorem rankAK_lower : ReaderFFBSDA.rankAK (lowerAV.{w, v} e A) = ReaderFFBSDA.rankAK A := by
  unfold ReaderFFBSDA.rankAK
  exact (MulEquiv.toAdditive (ptsEquivLower.{w, v} e A e (RingHom.id K₀) (RingHom.id K) rfl)).toIntLinearEquiv.finrank_eq

end Family

end FFUniv
