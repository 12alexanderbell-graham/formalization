import OAI.NumberTheory.Transcendence.Deep.Et.Loc

/-!
# OpenAI's strict localization at a geometric point of `Spec K` is a separable closure of `K`

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, piece P3a of `runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`. General tool:
any geometric point of any `Sp K`.

For a geometric point `x` of `Sp K` (`K` any field, any characteristic), OpenAI's strict localization `x.O`
(`Deep/Et/Loc.lean`: the direct limit of the stage rings of an arbitrary `AffineBasis` of étale neighbourhoods, chosen
by `Classical.ofNonempty`) is, with the `K`-algebra structure of its stages:

* `isField_O`: a field (each stage is étale over `K`, hence finite and reduced; the limit is reduced, integral over `K`
  and local, so its maximal ideal is its nilradical, which is zero);
* `isSeparable_O`: separable algebraic over `K` (the image of a stage is a quotient of an étale algebra by a maximal
  ideal, a finite separable field extension, Mathlib's `FormallyUnramified.isSeparable`);
* `isSepClosed_O`: separably closed (OpenAI's `StrictHenselian x.O`: the residue field is separably closed, and for a
  field the residue map is an isomorphism);
* **`isSepClosure_O`**: `IsSepClosure K x.O`;
* `val_algebraMap`: OpenAI's local map `x.val : x.O →+* x.Ω` restricted to `K` is the point's own map `K → x.Ω`
  (`Sp.pre x.hom`); so at `pt K Ω` (`hom = Sp.map (algebraMap K Ω)`) `x.val` is a `K`-embedding of a separable
  closure into `Ω`.

Only the axioms of `AffineBasis` are used, so the result holds for whatever basis the library chose.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

noncomputable section

namespace FFBSDLoc

variable {K : Type} [Field K] (x : (Sp K).GeomPt)

/-- The structure map `K → R_i` of stage `i`. -/
def phi (i : x.Idx) : K →+* x.basis.ring i := Sp.pre (x.basis.map i)

lemma spMap_phi (i : x.Idx) : Sp.map (phi x i) = x.basis.map i := Sp.map_pre _

lemma stageMap_phi {i j : x.Idx} (h : i ≤ j) : (x.stageMap i j h).comp (phi x i) = phi x j := by
  apply spMap_inj
  rw [Sp.map_comp, OverPoint.spMap_stageMap, spMap_phi, spMap_phi, x.basis.trans_map]

lemma etale_phi (i : x.Idx) : (phi x i).Etale := by
  have h : Etale (x.basis.map i) := inferInstance
  rw [← spMap_phi] at h
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp h

/-- The `K`-algebra structure of stage `i`. -/
abbrev stageAlg (i : x.Idx) : Algebra K (x.basis.ring i) := (phi x i).toAlgebra

lemma stage_etale (i : x.Idx) : letI := stageAlg x i; Algebra.Etale K (x.basis.ring i) := etale_phi x i

lemma stage_reduced (i : x.Idx) : IsReduced (x.basis.ring i) := by
  letI := stageAlg x i; haveI := stage_etale x i
  exact Algebra.FormallyUnramified.isReduced_of_field K _

lemma stage_finite (i : x.Idx) : letI := stageAlg x i; Module.Finite K (x.basis.ring i) := by
  letI := stageAlg x i; haveI := stage_etale x i
  exact Algebra.FormallyUnramified.finite_of_free K _

/-- A base index. -/
def i0 : x.Idx := Classical.ofNonempty

/-- The `K`-algebra structure of `x.O` (through any stage, `algebraMap_O`). -/
instance algO : Algebra K x.O := ((x.ofStage (i0 x)).comp (phi x (i0 x))).toAlgebra

lemma algebraMap_O (i : x.Idx) : algebraMap K x.O = (x.ofStage i).comp (phi x i) := by
  obtain ⟨j, h1, h2⟩ := exists_ge_ge (i0 x) i
  ext c
  change x.ofStage (i0 x) (phi x (i0 x) c) = x.ofStage i (phi x i c)
  rw [← x.ofStage_stageMap h1, ← x.ofStage_stageMap h2, ← RingHom.comp_apply (x.stageMap _ _ h1),
    stageMap_phi, ← RingHom.comp_apply (x.stageMap _ _ h2), stageMap_phi]

/-- `ofStage i` as a `K`-algebra map. -/
def stageHom (i : x.Idx) : letI := stageAlg x i; x.basis.ring i →ₐ[K] x.O :=
  letI := stageAlg x i
  { x.ofStage i with
    commutes' := fun c => by rw [algebraMap_O x i]; rfl }

lemma stageHom_apply (i : x.Idx) (b : x.basis.ring i) : stageHom x i b = x.ofStage i b := rfl

instance reduced_O : IsReduced x.O := by
  constructor
  rintro a ⟨n, hn⟩
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  rw [← map_pow, ← map_zero (x.ofStage i)] at hn
  obtain ⟨j, e, h⟩ := x.ofStage_eq hn
  rw [map_pow, map_zero] at h
  haveI := stage_reduced x j
  have h0 : x.stageMap i j e b = 0 := IsNilpotent.eq_zero ⟨n, h⟩
  rw [← x.ofStage_stageMap e, h0, map_zero]

theorem isIntegral_O : Algebra.IsIntegral K x.O := by
  constructor
  intro a
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  letI := stageAlg x i; haveI := stage_finite x i
  exact (Algebra.IsIntegral.isIntegral b).map (stageHom x i)

/-- **`x.O` is a field.** -/
theorem isField_O : IsField x.O := by
  haveI := isIntegral_O x
  haveI : Ring.KrullDimLE 0 x.O := Ring.KrullDimLE.mk₀ fun I hI => by
    haveI := hI
    exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap K x.O)
      (fun a => Algebra.IsIntegral.isIntegral a) I (Ideal.isMaximal_of_isPrime _)
  rw [IsLocalRing.isField_iff_maximalIdeal_eq, eq_bot_iff]
  intro a ha
  have hn : IsNilpotent a := by
    rw [← mem_nilradical, nilradical_eq_sInf, Ideal.mem_sInf]
    intro P hP
    haveI : P.IsPrime := hP
    rw [IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isPrime P)]
    exact ha
  exact (Submodule.mem_bot _).mpr (IsNilpotent.eq_zero hn)

/-- The field structure of `x.O`. -/
abbrev fieldO : Field x.O := (isField_O x).toField

/-- **`x.O` is separable over `K`.** -/
theorem isSeparable_O : letI := fieldO x; Algebra.IsSeparable K x.O := by
  letI := fieldO x
  constructor
  intro a
  obtain ⟨i, b, rfl⟩ := x.exists_ofStage a
  letI := stageAlg x i; haveI := stage_etale x i; haveI := stage_finite x i
  let f := stageHom x i
  let P := RingHom.ker f
  haveI : P.IsPrime := RingHom.ker_isPrime f
  haveI : IsArtinianRing (x.basis.ring i) := IsArtinianRing.of_finite K _
  haveI : P.IsMaximal := Ideal.isMaximal_of_isPrime P
  letI : Field (x.basis.ring i ⧸ P) := Ideal.Quotient.field P
  haveI : Algebra.IsSeparable K (x.basis.ring i ⧸ P) := Algebra.FormallyUnramified.isSeparable K _
  let g : (x.basis.ring i ⧸ P) →ₐ[K] x.O := Ideal.Quotient.liftₐ P f (fun a ha => ha)
  have hg : Function.Injective g := g.toRingHom.injective
  have := (Algebra.IsSeparable.isSeparable K (Ideal.Quotient.mk P b)).map g hg
  exact this

/-- For a field `R`, the residue map is an isomorphism. -/
def residueEquiv : x.O ≃+* IsLocalRing.ResidueField x.O :=
  RingEquiv.ofBijective (IsLocalRing.residue x.O)
    ⟨(injective_iff_map_eq_zero _).mpr fun a ha => by
        have h1 : a ∈ IsLocalRing.maximalIdeal x.O := (IsLocalRing.residue_eq_zero_iff a).mp ha
        have hb := (IsLocalRing.isField_iff_maximalIdeal_eq.mp (isField_O x))
        rw [hb] at h1
        exact (Submodule.mem_bot _).mp h1,
      Ideal.Quotient.mk_surjective⟩

/-- **`x.O` is separably closed.** -/
theorem isSepClosed_O : letI := fieldO x; IsSepClosed x.O := by
  letI := fieldO x
  exact isSepClosed_transfer (residueEquiv x)

/-- **OpenAI's strict localization at a geometric point of `Spec K` is a separable closure of `K`.** -/
theorem isSepClosure_O : letI := fieldO x; IsSepClosure K x.O := by
  letI := fieldO x
  exact ⟨isSepClosed_O x, isSeparable_O x⟩

/-- OpenAI's local map `x.val` restricted to `K` is the point's map `K → x.Ω`. -/
lemma val_algebraMap : x.val.comp (algebraMap K x.O) = Sp.pre x.hom := by
  apply spMap_inj
  rw [Sp.map_pre, algebraMap_O x (i0 x), Sp.map_comp, Sp.map_comp, spMap_phi]
  change Sp.map x.val ≫ x.proj (i0 x) ≫ x.basis.map (i0 x) = x.hom
  rw [x.proj_map, x.val_locMap]

end FFBSDLoc
