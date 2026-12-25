import Closure.FFUnivShaLowerB
import Closure.FFUnivRankLowerA

/-!
# Reader B's L-function and rank across universes (row O176; the first three lemmas are general tools)

Run 2026-12-25T0827Z, reader B's rank claim at every universe (STATE step 2 of run 0627Z). For reader B's curve
`D : CurveData.{u}`, its lowering `FFUniv.lowerCurve D : CurveData.{0}` (run 0627Z) and `FFUniv.lowerAVB D A`:

* `mapRingEquiv_le_one` (general): a completion isomorphism along a valuation-preserving ring isomorphism preserves
  valuation `≤ 1`; `isIntegralElem_congr` (general): `RingHom.IsIntegralElem` moves along compatible isomorphisms;
  `localPoly_congrB` (general): reader B's local-polynomial `dite` is invariant under a conjugating linear isomorphism;
* `kvB_le_one`, `intIso`, `inB_lower`, `inMax_lower`, `qv_lower`, `inertia_lower`, **`frob_lower`**: reader B's
  integrality, maximal ideal, `q_x`, inertia and geometric Frobenius move along `lxB`, `gxB`;
* `tgB` (Tate groups along `locB`, Galois-equivariant), **`lowerTate`** (a `TateData` of `A` at `x` gives one of the
  lowered variety at `x₀`, on `Fin n → ℚ_ℓ`), `dual_lower`, `contra_lower`, `mem_inv_lower`, **`localPoly_lowerTate`**;
* **`lfun_lowerB`**: reader B's `LFun` of the lowered data IS reader B's `LFun`; **`rank_lowerB`**: `rank_ℤ A(K)` along
  the lowering (as cardinals across universes).
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonObj Polynomial

namespace FFUniv

/-- **General: a completion isomorphism along a valuation-preserving isomorphism preserves valuation `≤ 1`.** -/
theorem mapRingEquiv_le_one {R S : Type*} [Field R] [Field S] {v : Valuation R (WithZero (Multiplicative ℤ))}
    {w : Valuation S (WithZero (Multiplicative ℤ))}
    (f : WithVal v ≃+* WithVal w) (hf : ∀ x, Valued.v (f x) = Valued.v x) (hc : Continuous f)
    (hc' : Continuous f.symm) (z : v.Completion) :
    Valued.v (UniformSpace.Completion.mapRingEquiv f hc hc' z) ≤ 1 ↔ Valued.v z ≤ 1 := by
  have hφ : Continuous (UniformSpace.Completion.mapRingEquiv f hc hc') := by
    change Continuous (fun z => UniformSpace.Completion.mapRingHom f.toRingHom hc z)
    exact UniformSpace.Completion.continuous_map
  have hB := Valued.isClopen_integer v.Completion
  have hB' := Valued.isClopen_integer w.Completion
  have hS : IsClosed {z : v.Completion | Valued.v (UniformSpace.Completion.mapRingEquiv f hc hc' z) ≤ 1 ↔
      Valued.v z ≤ 1} := by
    have hset : {z : v.Completion | Valued.v (UniformSpace.Completion.mapRingEquiv f hc hc' z) ≤ 1 ↔
        Valued.v z ≤ 1} =
        ((UniformSpace.Completion.mapRingEquiv f hc hc') ⁻¹'
            ((Valued.v : Valuation w.Completion _).integer : Set w.Completion) ∩
            ((Valued.v : Valuation v.Completion _).integer : Set v.Completion)) ∪
          (((UniformSpace.Completion.mapRingEquiv f hc hc') ⁻¹'
            ((Valued.v : Valuation w.Completion _).integer : Set w.Completion))ᶜ ∩
            ((Valued.v : Valuation v.Completion _).integer : Set v.Completion)ᶜ) := by
      ext z
      simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
        SetLike.mem_coe, Valuation.mem_integer_iff]
      tauto
    rw [hset]
    exact ((hB'.isClosed.preimage hφ).inter hB.isClosed).union
      ((hB'.isOpen.preimage hφ).isClosed_compl.inter hB.isOpen.isClosed_compl)
  refine UniformSpace.Completion.induction_on z hS fun a => ?_
  have h1 : UniformSpace.Completion.mapRingEquiv f hc hc' (a : v.Completion) = ((f a : WithVal w) : w.Completion) :=
    UniformSpace.Completion.mapRingHom_coe (f := f.toRingHom) hc a
  show Valued.v (UniformSpace.Completion.mapRingEquiv f hc hc' (a : v.Completion)) ≤ 1 ↔
    Valued.v (a : v.Completion) ≤ 1
  rw [h1, Valued.valuedCompletion_apply, Valued.valuedCompletion_apply, hf]

/-- **General: `RingHom.IsIntegralElem` moves along compatible ring isomorphisms.** -/
theorem isIntegralElem_congr {R₀ R L₀ L : Type*} [CommRing R₀] [CommRing R] [CommRing L₀] [CommRing L]
    (f : R₀ ≃+* R) (g : L₀ ≃+* L) (i₀ : R₀ →+* L₀) (i : R →+* L) (h : ∀ a, g (i₀ a) = i (f a)) (y : L₀) :
    i₀.IsIntegralElem y ↔ i.IsIntegralElem (g y) := by
  have hc : g.toRingHom.comp i₀ = i.comp f.toRingHom := RingHom.ext h
  constructor
  · rintro ⟨p, hm, h0⟩
    refine ⟨p.map f.toRingHom, hm.map _, ?_⟩
    rw [eval₂_map, ← hc]
    have := Polynomial.hom_eval₂ p i₀ g.toRingHom y
    rw [h0, map_zero] at this
    exact this.symm
  · rintro ⟨p, hm, h0⟩
    refine ⟨p.map f.symm.toRingHom, hm.map _, ?_⟩
    apply g.injective
    have h2 : (g.toRingHom.comp i₀).comp f.symm.toRingHom = i := RingHom.ext fun a => by
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h, RingEquiv.apply_symm_apply]
    have h1 := Polynomial.hom_eval₂ (p.map f.symm.toRingHom) i₀ g.toRingHom y
    have h3 : eval₂ (g.toRingHom.comp i₀) (g y) (p.map f.symm.toRingHom) = eval₂ i (g y) p := by
      rw [eval₂_map, h2]
    rw [map_zero]
    exact h1.trans (h3.trans h0)

/-- **General: reader B's local-polynomial `dite` is invariant under conjugation by a linear isomorphism.** -/
theorem localPoly_congrB {R M N : Type*} [Field R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (H : M ≃ₗ[R] N) (F₀ : M →ₗ[R] M) (F : N →ₗ[R] N) (hF : ∀ x, H (F₀ x) = F (H x))
    (W₀ : Submodule R M) (W : Submodule R N) (hW : ∀ x, x ∈ W₀ ↔ H x ∈ W) :
    (open Classical in
      if h : ∀ x ∈ W₀, F₀ x ∈ W₀ then (LinearMap.restrict F₀ h).charpoly.reverse else 1) =
    (open Classical in
      if h : ∀ x ∈ W, F x ∈ W then (LinearMap.restrict F h).charpoly.reverse else 1) := by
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
  by_cases h : ∀ x ∈ W₀, F₀ x ∈ W₀
  · rw [dif_pos h, dif_pos (hinv.mp h)]
    congr 1
    rw [← eW.charpoly_conj (F₀.restrict h)]
    congr 1
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    rw [LinearEquiv.conj_apply]
    change H (F₀ (H.symm y.1)) = F y.1
    rw [hF, LinearEquiv.apply_symm_apply]
  · rw [dif_neg h, dif_neg (fun h' => h (hinv.mpr h'))]

/-- `q_x` along a ring isomorphism of stalks (over VARIABLE curves: instance search on a concrete lowered curve's
stalk fails, PROMPT note of run 0627Z). -/
theorem qv_congr {E : ReaderFFBSDB.CurveData.{0}} {D : ReaderFFBSDB.CurveData.{u}} (y : E.Place) (x : D.Place)
    (e : D.R x ≃+* E.R y) : E.qv y = D.qv x :=
  (Nat.card_congr (IsLocalRing.ResidueField.mapEquiv e).toEquiv).symm

section VarCurve

/-! Reader B's residue conditions along an isomorphism of completions, over VARIABLE curves. -/

variable {E : ReaderFFBSDB.CurveData.{0}} {D : ReaderFFBSDB.CurveData.{u}} (y : E.Place) (x : D.Place)
  (c : E.Kv y ≃+* D.Kv x) (hc : ∀ z, Valued.v (c z) ≤ 1 ↔ Valued.v z ≤ 1)

/-- Reader B's valuation rings of the completions, along `c`. -/
noncomputable def intIsoV :
    ((E.hv y).adicCompletionIntegers E.K).toSubring ≃+* ((D.hv x).adicCompletionIntegers D.K).toSubring where
  toFun a := ⟨c a.1, (hc a.1).mpr a.2⟩
  invFun b := ⟨c.symm b.1, by
    have h : Valued.v (c.symm b.1) ≤ 1 := by
      rw [← hc, RingEquiv.apply_symm_apply]
      exact b.2
    exact h⟩
  left_inv a := Subtype.ext (c.symm_apply_apply a.1)
  right_inv b := Subtype.ext (c.apply_symm_apply b.1)
  map_mul' a b := Subtype.ext (map_mul c a.1 b.1)
  map_add' a b := Subtype.ext (map_add c a.1 b.1)

include hc in
theorem intHom_intIsoV (a : ((E.hv y).adicCompletionIntegers E.K).toSubring) :
    ksEquivU.{u, 0} c (ReaderFFBSDB.intHom E y a) = ReaderFFBSDB.intHom D x (intIsoV y x c hc a) :=
  ksEquivU_alg.{u, 0} c a.1

include hc in
theorem inB_congr (z : ReaderFFBSDB.Lx E y) :
    ReaderFFBSDB.InB E y z ↔ ReaderFFBSDB.InB D x (ksEquivU.{u, 0} c z) :=
  isIntegralElem_congr (intIsoV y x c hc) (ksEquivU.{u, 0} c) (ReaderFFBSDB.intHom E y) (ReaderFFBSDB.intHom D x)
    (intHom_intIsoV y x c hc) z

include hc in
theorem inMax_congr (z : ReaderFFBSDB.Lx E y) :
    ReaderFFBSDB.InMax E y z ↔ ReaderFFBSDB.InMax D x (ksEquivU.{u, 0} c z) := by
  unfold ReaderFFBSDB.InMax
  rw [inB_congr y x c hc, inB_congr y x c hc, map_inv₀, map_eq_zero_iff _ (ksEquivU.{u, 0} c).injective]

include hc in
theorem inertia_congr (g : ReaderFFBSDB.Gx D x) :
    ReaderFFBSDB.IsInertia E y (galEquivU.{u, 0} c g) ↔ ReaderFFBSDB.IsInertia D x g := by
  unfold ReaderFFBSDB.IsInertia
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := (ksEquivU.{u, 0} c).surjective z
    rw [← galEquivU_apply, ← map_sub, ← inMax_congr y x c hc]
    exact h w ((inB_congr y x c hc w).mpr hz)
  · intro h w hw
    rw [inMax_congr y x c hc, map_sub, galEquivU_apply]
    exact h _ ((inB_congr y x c hc w).mp hw)

include hc in
theorem frob_congr (hq : E.qv y = D.qv x) (g : ReaderFFBSDB.Gx D x) :
    ReaderFFBSDB.IsGeomFrob E y (galEquivU.{u, 0} c g) ↔ ReaderFFBSDB.IsGeomFrob D x g := by
  unfold ReaderFFBSDB.IsGeomFrob
  rw [hq]
  constructor
  · intro h z hz
    obtain ⟨w, rfl⟩ := (ksEquivU.{u, 0} c).surjective z
    rw [← galEquivU_apply, ← map_pow, ← map_sub, ← inMax_congr y x c hc]
    exact h w ((inB_congr y x c hc w).mpr hz)
  · intro h w hw
    rw [inMax_congr y x c hc, map_sub, map_pow, galEquivU_apply]
    exact h _ ((inB_congr y x c hc w).mp hw)

end VarCurve

section TateGen

/-! A reader-B `TateData` moved along an isomorphism of Tate groups and of groups, over VARIABLE objects. -/

variable {K₀ : Type} {K : Type u} [Field K₀] [Field K] {A₀ : ReaderFFBSDB.AbelianVariety K₀}
  {A : ReaderFFBSDB.AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]
  {L₀ : Type} {L : Type u} [Field L₀] [Field L] [Algebra K₀ L₀] [Algebra K L]
  {G₀ : Type} {G : Type u} [Group G₀] [Group G] {act₀ : G₀ →* (L₀ ≃ₐ[K₀] L₀)} {act : G →* (L ≃ₐ[K] L)}
  (T : ReaderFFBSDB.TateData A ℓ L G act) (tg : ReaderFFBSDB.TateGroup A₀ ℓ L₀ ≃+ ReaderFFBSDB.TateGroup A ℓ L)
  (gam : G ≃* G₀)
  (htg : ∀ h y, tg (ReaderFFBSDB.TateGroup.act (act₀ (gam h)) y) = ReaderFFBSDB.TateGroup.act (act h) (tg y))

/-- Coordinates of `T.V`. -/
noncomputable abbrev eV : T.V ≃ₗ[ℚ_[ℓ]] (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :=
  (Module.finBasis ℚ_[ℓ] T.V).equivFun

/-- The lowered Galois representation. -/
noncomputable def rhoLow :
    G₀ →* ((Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ])) where
  toFun g := (eV T).symm.trans ((T.ρ (gam.symm g)).trans (eV T))
  map_one' := LinearEquiv.ext fun y => by
    change eV T (T.ρ (gam.symm 1) ((eV T).symm y)) = y
    rw [map_one, map_one, LinearEquiv.coe_one, id, LinearEquiv.apply_symm_apply]
  map_mul' g h := LinearEquiv.ext fun y => by
    change eV T (T.ρ (gam.symm (g * h)) ((eV T).symm y)) =
      eV T (T.ρ (gam.symm g) ((eV T).symm (eV T (T.ρ (gam.symm h) ((eV T).symm y)))))
    rw [map_mul, map_mul, LinearEquiv.mul_apply, LinearEquiv.symm_apply_apply]

theorem rhoLow_apply (g : G₀) (y : Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :
    rhoLow T gam g y = eV T (T.ρ (gam.symm g) ((eV T).symm y)) := rfl

/-- The lowered inclusion. -/
noncomputable def inclLow : ReaderFFBSDB.TateGroup A₀ ℓ L₀ →+ (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :=
  (eV T).toLinearMap.toAddMonoidHom.comp (T.incl.comp tg.toAddMonoidHom)

theorem inclLow_apply (y : ReaderFFBSDB.TateGroup A₀ ℓ L₀) : inclLow T tg y = eV T (T.incl (tg y)) := rfl

theorem range_inclLow : Set.range (inclLow T tg) = (eV T) '' Set.range T.incl := by
  change Set.range ((eV T) ∘ (T.incl ∘ tg)) = _
  rw [Set.range_comp, tg.surjective.range_comp]

theorem spans_low : Submodule.span ℚ_[ℓ] (Set.range (inclLow T tg)) = ⊤ := by
  rw [range_inclLow, ← LinearEquiv.coe_coe, Submodule.span_image, T.spans, Submodule.map_top,
    LinearEquiv.range]

theorem lattice_low : ∃ s : Finset (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]),
    letI : Module ℤ_[ℓ] (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :=
      Module.compHom _ (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
    (Set.range (inclLow T tg)) =
      (Submodule.span ℤ_[ℓ] (s : Set (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ])) :
        Set (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ])) := by
  classical
  obtain ⟨s, hs⟩ := T.lattice
  refine ⟨s.image (eV T), ?_⟩
  letI : Module ℤ_[ℓ] T.V := Module.compHom T.V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
  letI : Module ℤ_[ℓ] (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :=
    Module.compHom _ (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
  let eZ : T.V →ₗ[ℤ_[ℓ]] (Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]) :=
    { toFun := eV T
      map_add' := (eV T).map_add
      map_smul' := fun c y => (eV T).map_smul (PadicInt.Coe.ringHom c) y }
  rw [range_inclLow, hs, Finset.coe_image]
  exact (Submodule.map_coe eZ _).symm.trans (congrArg _ (Submodule.span_image eZ).symm)

include htg in
theorem inclLow_equivariant (g : G₀) (y : ReaderFFBSDB.TateGroup A₀ ℓ L₀) :
    inclLow T tg (ReaderFFBSDB.TateGroup.act (act₀ g) y) = rhoLow T gam g (inclLow T tg y) := by
  obtain ⟨h, rfl⟩ := gam.surjective g
  rw [inclLow_apply, inclLow_apply, htg, T.equivariant, rhoLow_apply, MulEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- **A reader-B `TateData` moved along `tg` and `gam`.** -/
noncomputable def lowerTateG : ReaderFFBSDB.TateData A₀ ℓ L₀ G₀ act₀ where
  V := Fin (Module.finrank ℚ_[ℓ] T.V) → ℚ_[ℓ]
  incl := inclLow T tg
  injective := (eV T).injective.comp (T.injective.comp tg.injective)
  spans := spans_low T tg
  lattice := lattice_low T tg
  ρ := rhoLow T gam
  equivariant := inclLow_equivariant T tg gam htg

/-- `H¹` of the moved data along the coordinates. -/
noncomputable abbrev h1B : (lowerTateG T tg gam htg).H1 ≃ₗ[ℚ_[ℓ]] T.H1 := (eV T).dualMap

theorem dual_lower (g : G) (f : (lowerTateG T tg gam htg).H1) :
    h1B T tg gam htg (((lowerTateG T tg gam htg).ρ (gam g)).toLinearMap.dualMap f) =
      (T.ρ g).toLinearMap.dualMap (h1B T tg gam htg f) := by
  apply LinearMap.ext
  intro y
  change f (rhoLow T gam (gam g) (eV T y)) = f (eV T (T.ρ g y))
  rw [rhoLow_apply, MulEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

theorem contra_lower (g : G) (f : (lowerTateG T tg gam htg).H1) :
    h1B T tg gam htg ((lowerTateG T tg gam htg).contra (gam g) f) = T.contra g (h1B T tg gam htg f) := by
  unfold ReaderFFBSDB.TateData.contra
  rw [← map_inv (lowerTateG T tg gam htg).ρ, ← map_inv gam g, ← map_inv T.ρ g]
  exact dual_lower T tg gam htg g⁻¹ f

theorem mem_inv_lower (P₀ : G₀ → Prop) (P : G → Prop) (hP : ∀ g, P₀ (gam g) ↔ P g)
    (f : (lowerTateG T tg gam htg).H1) :
    f ∈ (lowerTateG T tg gam htg).inv P₀ ↔ h1B T tg gam htg f ∈ T.inv P := by
  simp only [ReaderFFBSDB.TateData.inv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.id_apply, sub_eq_zero, Set.mem_setOf_eq]
  constructor
  · intro h g hg
    have := h (gam g) ((hP g).mpr hg)
    rw [← dual_lower, this]
  · intro h g₀ hg₀
    obtain ⟨g, rfl⟩ := gam.surjective g₀
    apply (h1B T tg gam htg).injective
    rw [dual_lower]
    exact h g ((hP g).mp hg₀)

/-- **Reader B's local polynomial of the moved data is reader B's local polynomial.** -/
theorem localPoly_lowerTateG (P₀ : G₀ → Prop) (P : G → Prop) (hP : ∀ g, P₀ (gam g) ↔ P g) (F : G) :
    (lowerTateG T tg gam htg).localPoly P₀ (gam F) = T.localPoly P F := by
  unfold ReaderFFBSDB.TateData.localPoly
  exact localPoly_congrB (h1B T tg gam htg) _ _ (contra_lower T tg gam htg F) _ _ (mem_inv_lower T tg gam htg P₀ P hP)

end TateGen

section Curve

variable (D : ReaderFFBSDB.CurveData.{u}) (x₀ : (lowerCurve.{u, 0} D).Place)

/-- **`kvB` preserves valuation `≤ 1`.** -/
theorem kvB_le_one (z : (lowerCurve.{u, 0} D).Kv x₀) :
    Valued.v (kvB.{u, 0} D x₀ z) ≤ 1 ↔ Valued.v z ≤ 1 :=
  mapRingEquiv_le_one (withValB.{u, 0} D x₀) (valued_withValB.{u, 0} D x₀)
    (continuous_of_valued_eq _ (valued_withValB.{u, 0} D x₀))
    (continuous_of_valued_eq (withValB.{u, 0} D x₀).symm (fun y => by
      rw [← valued_withValB.{u, 0} D x₀, RingEquiv.apply_symm_apply])) z.toCompletion

/-- **`q_x` is unchanged by lowering.** -/
theorem qv_lower : (lowerCurve.{u, 0} D).qv x₀ = D.qv (placeEquivB.{u, 0} D x₀) :=
  qv_congr x₀ (placeEquivB.{u, 0} D x₀) (stalkEquiv.{u, 0} D x₀.1)

theorem inertia_lower (g : ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀)) :
    ReaderFFBSDB.IsInertia (lowerCurve.{u, 0} D) x₀ (gxB.{u, 0} D x₀ g) ↔
      ReaderFFBSDB.IsInertia D (placeEquivB.{u, 0} D x₀) g :=
  inertia_congr x₀ (placeEquivB.{u, 0} D x₀) (kvB.{u, 0} D x₀) (kvB_le_one.{u} D x₀) g

/-- **Reader B's geometric Frobenius moves along `gxB`.** -/
theorem frob_lower (g : ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀)) :
    ReaderFFBSDB.IsGeomFrob (lowerCurve.{u, 0} D) x₀ (gxB.{u, 0} D x₀ g) ↔
      ReaderFFBSDB.IsGeomFrob D (placeEquivB.{u, 0} D x₀) g :=
  frob_congr x₀ (placeEquivB.{u, 0} D x₀) (kvB.{u, 0} D x₀) (kvB_le_one.{u} D x₀) (qv_lower.{u} D x₀) g

variable (A : ReaderFFBSDB.AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime]

/-- Reader B's Tate groups along `locB`. -/
noncomputable def tgB : ReaderFFBSDB.TateGroup (lowerAVB.{u, 0} D A) ℓ (ReaderFFBSDB.Lx (lowerCurve.{u, 0} D) x₀) ≃+
    ReaderFFBSDB.TateGroup A ℓ (ReaderFFBSDB.Lx D (placeEquivB.{u, 0} D x₀)) where
  toFun y := ⟨fun n => locB.{u, 0} D A x₀ (y.1 n), by
    obtain ⟨h0, hs⟩ := y.2
    exact ⟨by show locB.{u, 0} D A x₀ (y.1 0) = 0; rw [h0, map_zero],
      fun n => by
        show ℓ • locB.{u, 0} D A x₀ (y.1 (n + 1)) = locB.{u, 0} D A x₀ (y.1 n)
        rw [← map_nsmul, hs n]⟩⟩
  invFun y := ⟨fun n => (locB.{u, 0} D A x₀).symm (y.1 n), by
    obtain ⟨h0, hs⟩ := y.2
    exact ⟨by show (locB.{u, 0} D A x₀).symm (y.1 0) = 0; rw [h0, map_zero],
      fun n => by
        show ℓ • (locB.{u, 0} D A x₀).symm (y.1 (n + 1)) = (locB.{u, 0} D A x₀).symm (y.1 n)
        rw [← map_nsmul, hs n]⟩⟩
  left_inv y := Subtype.ext (funext fun n => (locB.{u, 0} D A x₀).symm_apply_apply (y.1 n))
  right_inv y := Subtype.ext (funext fun n => (locB.{u, 0} D A x₀).apply_symm_apply (y.1 n))
  map_add' y z := Subtype.ext (funext fun n => map_add (locB.{u, 0} D A x₀) (y.1 n) (z.1 n))

omit [Fact ℓ.Prime] in
theorem tgB_act (h : ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀))
    (y : ReaderFFBSDB.TateGroup (lowerAVB.{u, 0} D A) ℓ (ReaderFFBSDB.Lx (lowerCurve.{u, 0} D) x₀)) :
    tgB.{u} D x₀ A ℓ (ReaderFFBSDB.TateGroup.act
        (ReaderFFBSDB.Gx.toAut (lowerCurve.{u, 0} D) x₀ (gxB.{u, 0} D x₀ h)) y) =
      ReaderFFBSDB.TateGroup.act (ReaderFFBSDB.Gx.toAut D _ h) (tgB.{u} D x₀ A ℓ y) :=
  Subtype.ext (funext fun n => (galAct_locB.{u, 0} D A x₀ h (y.1 n)).symm)

/-- **A `TateData` of `A` at `x` gives one of the lowered abelian variety at `x₀`.** -/
noncomputable def lowerTate (T : ReaderFFBSDB.TateData A ℓ (ReaderFFBSDB.Lx D (placeEquivB.{u, 0} D x₀))
      (ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀)) (ReaderFFBSDB.Gx.toAut D (placeEquivB.{u, 0} D x₀))) :
    ReaderFFBSDB.TateData (lowerAVB.{u, 0} D A) ℓ (ReaderFFBSDB.Lx (lowerCurve.{u, 0} D) x₀)
      (ReaderFFBSDB.Gx (lowerCurve.{u, 0} D) x₀) (ReaderFFBSDB.Gx.toAut (lowerCurve.{u, 0} D) x₀) :=
  lowerTateG T (tgB.{u} D x₀ A ℓ) (gxB.{u, 0} D x₀) (tgB_act.{u} D x₀ A ℓ)

/-- **Reader B's local polynomial of the lowered data is reader B's local polynomial.** -/
theorem localPoly_lowerTate (T : ReaderFFBSDB.TateData A ℓ (ReaderFFBSDB.Lx D (placeEquivB.{u, 0} D x₀))
      (ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀)) (ReaderFFBSDB.Gx.toAut D (placeEquivB.{u, 0} D x₀)))
    (F : ReaderFFBSDB.Gx D (placeEquivB.{u, 0} D x₀)) :
    (lowerTate.{u} D x₀ A ℓ T).localPoly (ReaderFFBSDB.IsInertia (lowerCurve.{u, 0} D) x₀) (gxB.{u, 0} D x₀ F) =
      T.localPoly (ReaderFFBSDB.IsInertia D (placeEquivB.{u, 0} D x₀)) F :=
  localPoly_lowerTateG T (tgB.{u} D x₀ A ℓ) (gxB.{u, 0} D x₀) (tgB_act.{u} D x₀ A ℓ) _ _
    (inertia_lower.{u} D x₀) F

end Curve

section Global

variable (D : ReaderFFBSDB.CurveData.{u}) (A : ReaderFFBSDB.AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime]

/-- **Reader B's L-function of the lowered data IS reader B's L-function.** -/
theorem lfun_lowerB (T : ∀ x : D.Place, ReaderFFBSDB.TateData A ℓ (ReaderFFBSDB.Lx D x) (ReaderFFBSDB.Gx D x)
      (ReaderFFBSDB.Gx.toAut D x))
    (F : ∀ x : D.Place, ReaderFFBSDB.Gx D x) (emb : ℚ_[ℓ] →+* ℂ) (s : ℂ) :
    ReaderFFBSDB.LFun (lowerCurve.{u, 0} D) (fun x₀ => lowerTate.{u} D x₀ A ℓ (T (placeEquivB.{u, 0} D x₀)))
        (fun x₀ => gxB.{u, 0} D x₀ (F (placeEquivB.{u, 0} D x₀))) emb s =
      ReaderFFBSDB.LFun D T F emb s := by
  unfold ReaderFFBSDB.LFun
  rw [← (placeEquivB.{u, 0} D).tprod_eq]
  refine tprod_congr fun x₀ => ?_
  rw [localPoly_lowerTate, qv_lower]

/-- **`rank_ℤ A(K)` along the lowering.** -/
theorem rank_lowerB (r : ℕ) :
    Module.rank ℤ (ReaderFFBSDB.AP (lowerAVB.{u, 0} D A) (lowerCurve.{u, 0} D).K) = r ↔
      Module.rank ℤ (ReaderFFBSDB.AP A D.K) = r := by
  have hφ : (algebraMap D.K D.K).comp (ffEquiv.{u, 0} D).toRingHom =
      (ffEquiv.{u, 0} D).toRingHom.comp (algebraMap (lowerCurve.{u, 0} D).K (lowerCurve.{u, 0} D).K) := by
    ext a; simp
  let E : ReaderFFBSDB.AP (lowerAVB.{u, 0} D A) (lowerCurve.{u, 0} D).K ≃+ ReaderFFBSDB.AP A D.K :=
    MulEquiv.toAdditive (ptsEquivLower.{u, 0} (ffEquiv.{u, 0} D) (toA A) (ffEquiv.{u, 0} D) _ _ hφ)
  have hE := E.toIntLinearEquiv.lift_rank_eq
  rw [Cardinal.lift_uzero] at hE
  rw [← hE]
  constructor
  · intro h; rw [h, Cardinal.lift_natCast]
  · intro h
    have h' : Cardinal.lift.{u} (Module.rank ℤ (ReaderFFBSDB.AP (lowerAVB.{u, 0} D A) (lowerCurve.{u, 0} D).K)) =
        Cardinal.lift.{u} (r : Cardinal.{0}) := by rw [h, Cardinal.lift_natCast]
    exact Cardinal.lift_inj.mp h'

end Global

end FFUniv
