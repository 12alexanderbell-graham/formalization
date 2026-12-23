import Mathlib

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory

universe u

namespace ReaderFFBSDB


structure CurveData where
  k : Type u
  [field : Field k]
  [finite : Finite k]
  C : Scheme.{u}
  [integral : IsIntegral C]
  str : C ⟶ Spec (CommRingCat.of k)
  smooth1 : SmoothOfRelativeDimension 1 str
  proper : IsProper str
  geomInt : GeometricallyIntegral str
  dvr : ∀ x : C, IsClosed ({x} : Set C) → IsDiscreteValuationRing (C.presheaf.stalk x)

attribute [instance] CurveData.field CurveData.finite CurveData.integral

namespace CurveData
variable (D : CurveData.{u})

abbrev K : Type u := ↥D.C.functionField

abbrev Place : Type u := {x : D.C // IsClosed ({x} : Set D.C)}

instance (x : D.Place) : IsDiscreteValuationRing (D.C.presheaf.stalk x.1) := D.dvr x.1 x.2

abbrev R (x : D.Place) : Type u := ↥(D.C.presheaf.stalk x.1)

noncomputable def hv (x : D.Place) : IsDedekindDomain.HeightOneSpectrum (D.R x) :=
  IsDiscreteValuationRing.maximalIdeal (D.R x)

abbrev Kv (x : D.Place) : Type u := (D.hv x).adicCompletion D.K

noncomputable abbrev qv (x : D.Place) : ℕ := Nat.card (IsLocalRing.ResidueField (D.R x))

noncomputable abbrev q : ℕ := Nat.card D.k

end CurveData


structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (CommRingCat.of K))
  [grp : GrpObj X]
  proper : IsProper X.hom
  geomInt : GeometricallyIntegral X.hom

attribute [instance] AbelianVariety.grp

section Points
variable {K : Type u} [Field K]

noncomputable abbrev specOver (K : Type u) [Field K] (L : Type u) [CommRing L] [Algebra K L] :
    Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L)))

theorem AbelianVariety.isComm (A : AbelianVariety K) : IsCommMonObj A.X :=
  haveI := A.proper
  haveI := A.geomInt
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

instance (A : AbelianVariety K) : IsCommMonObj A.X := A.isComm

/-- `A(L)` as an additive commutative group. -/
abbrev AP (A : AbelianVariety K) (L : Type u) [CommRing L] [Algebra K L] : Type u :=
  Additive (specOver K L ⟶ A.X)

variable {L L' : Type u} [CommRing L] [CommRing L'] [Algebra K L] [Algebra K L']

noncomputable def specMap (σ : L →ₐ[K] L') : specOver K L' ⟶ specOver K L :=
  Over.homMk (Spec.map (CommRingCat.ofHom σ.toRingHom)) (by
    simp only [Over.mk_hom, ← Spec.map_comp]
    congr 1
    ext x
    simp)

noncomputable def ptMap (A : AbelianVariety K) (σ : L →ₐ[K] L') : AP A L →+ AP A L' where
  toFun P := Additive.ofMul (specMap σ ≫ P.toMul)
  map_zero' := by
    show Additive.ofMul (specMap σ ≫ (1 : specOver K L ⟶ A.X)) = 0
    rw [MonObj.comp_one]; rfl
  map_add' P Q := by
    show Additive.ofMul (specMap σ ≫ (P.toMul * Q.toMul)) = _
    rw [MonObj.comp_mul]; rfl

end Points

section Galois
variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- Action of `g ∈ Aut(L/K)` on `A(L)`: `P ↦ P ∘ Spec g`. -/
noncomputable def galAct {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    AP A L →+ AP A L :=
  ptMap A g.toAlgHom

/-- A continuous (= locally constant, `A(L)` discrete) 1-cocycle of `Aut(L/K)` in `A(L)`. -/
def IsCocycle {L : Type u} [Field L] [Algebra K L] (f : (L ≃ₐ[K] L) → AP A L) : Prop :=
  IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + galAct A g (f h)

/-- `lim_n A(L)[ℓⁿ]` along multiplication by `ℓ`, as a subgroup of sequences. -/
def TateGroup (ℓ : ℕ) (L : Type u) [Field L] [Algebra K L] : AddSubgroup (ℕ → AP A L) where
  carrier := {x | x 0 = 0 ∧ ∀ n, ℓ • x (n + 1) = x n}
  zero_mem' := ⟨rfl, fun n => by simp⟩
  add_mem' := by
    rintro x y ⟨hx0, hx⟩ ⟨hy0, hy⟩
    refine ⟨by simp [hx0, hy0], fun n => ?_⟩
    simp [smul_add, hx n, hy n]
  neg_mem' := by
    rintro x ⟨hx0, hx⟩
    refine ⟨by simp [hx0], fun n => ?_⟩
    simp [hx n]

variable {A}

noncomputable def TateGroup.act {ℓ : ℕ} {L : Type u} [Field L] [Algebra K L] (g : L ≃ₐ[K] L) :
    TateGroup A ℓ L →+ TateGroup A ℓ L :=
  AddMonoidHom.mk' (fun x => ⟨fun n => galAct A g (x.1 n), by
      refine ⟨?_, fun n => ?_⟩
      · simp [x.2.1]
      · rw [← map_nsmul, x.2.2 n]⟩)
    (fun x y => by ext n; simp)

variable (A)

/-- The pinned `V_ℓ A(L)` with its `G`-action. -/
structure TateData (ℓ : ℕ) [Fact ℓ.Prime] (L : Type u) [Field L] [Algebra K L]
    (G : Type u) [Group G] (act : G →* (L ≃ₐ[K] L)) where
  V : Type u
  [acg : AddCommGroup V]
  [mod : Module ℚ_[ℓ] V]
  [fin : Module.Finite ℚ_[ℓ] V]
  incl : TateGroup A ℓ L →+ V
  injective : Function.Injective incl
  spans : Submodule.span ℚ_[ℓ] (Set.range incl) = ⊤
  lattice : ∃ s : Finset V,
    letI : Module ℤ_[ℓ] V := Module.compHom V (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
    (Set.range incl) = (Submodule.span ℤ_[ℓ] (s : Set V) : Set V)
  ρ : G →* (V ≃ₗ[ℚ_[ℓ]] V)
  equivariant : ∀ (g : G) (x : TateGroup A ℓ L), incl (TateGroup.act (act g) x) = ρ g (incl x)

attribute [instance] TateData.acg TateData.mod TateData.fin

end Galois


section LocalFactor
variable {K : Type u} [Field K] {A : AbelianVariety K} {ℓ : ℕ} [Fact ℓ.Prime]
  {L : Type u} [Field L] [Algebra K L] {G : Type u} [Group G] {act : G →* (L ≃ₐ[K] L)}

/-- `H¹(A_{K̄}, ℚ_ℓ) = Hom(V_ℓ A, ℚ_ℓ)`, with the contragredient action. -/
abbrev TateData.H1 (T : TateData A ℓ L G act) : Type u := Module.Dual ℚ_[ℓ] T.V

/-- invariants of the contragredient action under the elements satisfying `P`. -/
noncomputable def TateData.inv (T : TateData A ℓ L G act) (P : G → Prop) :
    Submodule ℚ_[ℓ] T.H1 :=
  ⨅ g ∈ {g | P g}, LinearMap.ker ((T.ρ g).toLinearMap.dualMap - LinearMap.id)

/-- the contragredient action of `g` on `H¹`: `λ ↦ λ ∘ ρ(g)⁻¹`. -/
noncomputable def TateData.contra (T : TateData A ℓ L G act) (g : G) : T.H1 →ₗ[ℚ_[ℓ]] T.H1 :=
  ((T.ρ g)⁻¹).toLinearMap.dualMap

/-- `det(1 − Fr · X | H¹(A_{K̄}, ℚ_ℓ)^{I})`, as `reverse` of the characteristic polynomial.
(The `else 1` branch is not reached: `I` is normal in `D`.) -/
noncomputable def TateData.localPoly (T : TateData A ℓ L G act) (isInertia : G → Prop) (F : G) :
    Polynomial ℚ_[ℓ] :=
  open Classical in
  if h : ∀ w ∈ T.inv isInertia, T.contra F w ∈ T.inv isInertia then
    (LinearMap.restrict (T.contra F) h).charpoly.reverse
  else 1

end LocalFactor

section Local
variable (D : CurveData.{u}) (x : D.Place)

/-- `K_v^{sep}`. -/
abbrev Lx : Type u := SeparableClosure (D.Kv x)

/-- `G_{K_v} = Gal(K_v^{sep}/K_v)`. -/
abbrev Gx : Type u := Lx D x ≃ₐ[D.Kv x] Lx D x

noncomputable instance : Algebra D.K (Lx D x) :=
  ((algebraMap (D.Kv x) (Lx D x)).comp (algebraMap D.K (D.Kv x))).toAlgebra

instance : IsScalarTower D.K (D.Kv x) (Lx D x) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

/-- `G_{K_v}` acting on `K_v^{sep}` as `K`-automorphisms. -/
noncomputable def Gx.toAut : Gx D x →* (Lx D x ≃ₐ[D.K] Lx D x) where
  toFun g := g.restrictScalars D.K
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The valuation ring of `K_v` acting on `K_v^{sep}`. -/
noncomputable def intHom : ((D.hv x).adicCompletionIntegers D.K).toSubring →+* Lx D x :=
  (algebraMap (D.Kv x) (Lx D x)).comp
    ((D.hv x).adicCompletionIntegers D.K).toSubring.subtype

/-- `y` lies in the valuation ring `B` of `K_v^{sep}` (integral over `𝒪_v`). -/
def InB (y : Lx D x) : Prop := (intHom D x).IsIntegralElem y

/-- `y` lies in the maximal ideal of `B`: `y ∈ B` and `y` is not a unit of `B`. -/
def InMax (y : Lx D x) : Prop := InB D x y ∧ (y = 0 ∨ ¬ InB D x y⁻¹)

/-- `g ∈ I_v`: `g` acts trivially on the residue field of `B`. -/
def IsInertia (g : Gx D x) : Prop := ∀ y, InB D x y → InMax D x (g y - y)

/-- `g` induces `y ↦ y^{1/q_v}` on the residue field of `B` (geometric Frobenius). -/
def IsGeomFrob (g : Gx D x) : Prop := ∀ y, InB D x y → InMax D x ((g y) ^ (D.qv x) - y)

end Local


section Global
variable (D : CurveData.{u})

/-- `K^{sep}` and `G_K = Gal(K^{sep}/K)`. -/
abbrev Ksep : Type u := SeparableClosure D.K
abbrev GK : Type u := Ksep D ≃ₐ[D.K] Ksep D

variable (A : AbelianVariety D.K) (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x)

/-- local triviality at `x` of a global cocycle. -/
def LocallyTrivial (x : D.Place) (f : GK D → AP A (Ksep D)) : Prop :=
  ∃ m : AP A (Lx D x), ∀ (h : Gx D x) (g : GK D), (∀ y, σ x (g y) = h (σ x y)) →
    ptMap A (σ x) (f g) = galAct A (Gx.toAut D x h) m - m

/-- Global cocycles that are locally trivial everywhere. -/
def ShaCocycles : Type u :=
  {f : GK D → AP A (Ksep D) // IsCocycle A f ∧ ∀ x, LocallyTrivial D A σ x f}

/-- `Ш(A/K)`: locally trivial cocycles modulo global coboundaries. -/
def Sha : Type u :=
  Quot (fun f f' : ShaCocycles D A σ => ∃ m : AP A (Ksep D), ∀ g, f.1 g - f'.1 g = galAct A g m - m)

/-- `deg v`, `q_v = q ^ deg v`. -/
noncomputable def deg (x : D.Place) : ℕ := Nat.log D.q (D.qv x)

/-- `L(D) = {f ∈ K : ord_v f ≥ -D(v) ∀ v}` for a divisor `E`. -/
def LSpace (E : D.Place →₀ ℤ) : Set D.K :=
  {f | ∀ x, (D.hv x).valuation D.K f ≤ WithZero.exp (E x)}

/-- genus: `g = max_E (deg E − ℓ(E) + 1)` (Stichtenoth, Def. 1.4.15). -/
noncomputable def genus : ℤ :=
  ⨆ E : D.Place →₀ ℤ,
    ((E.sum fun x n => (deg D x : ℤ) * n) + 1 - (Nat.log D.q (Nat.card (LSpace D E)) : ℤ))

end Global

section LFunction
variable (D : CurveData.{u}) {A : AbelianVariety D.K} {ℓ : ℕ} [Fact ℓ.Prime]

/-- The Euler product. -/
noncomputable def LFun (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) (s : ℂ) : ℂ :=
  ∏' x : D.Place,
    ((((T x).localPoly (IsInertia D x) (F x)).map emb).eval ((D.qv x : ℂ) ^ (-s)))⁻¹

end LFunction


section Neron
variable (D : CurveData.{u}) (A : AbelianVariety D.K)

/-- The generic point `Spec K → C`. -/
noncomputable def genMor : Spec (CommRingCat.of D.K) ⟶ D.C :=
  D.C.fromSpecStalk (genericPoint D.C)

noncomputable instance pullbackGrpObj {S C' : Scheme.{u}} (g : S ⟶ C') (X : Over C') [GrpObj X] :
    GrpObj ((Over.pullback g).obj X) := Functor.grpObjObj

/-- Néron model of `A` over `C`. -/
structure NeronModel where
  X : Over D.C
  [grp : GrpObj X]
  smooth : Smooth X.hom
  separated : IsSeparated X.hom
  lft : LocallyOfFiniteType X.hom
  qc : QuasiCompact X.hom
  genIso : (Over.pullback (genMor D)).obj X ≅ A.X
  [genIso_hom : IsMonHom genIso.hom]
  neron : ∀ (Y : Over D.C) [Smooth Y.hom] (φ : (Over.pullback (genMor D)).obj Y ⟶ A.X),
    ∃! ψ : Y ⟶ X, (Over.pullback (genMor D)).map ψ ≫ genIso.hom = φ

attribute [instance] NeronModel.grp NeronModel.genIso_hom

end Neron

section Tamagawa
variable {D : CurveData.{u}} {A : AbelianVariety D.K} (N : NeronModel D A)

/-- the special fibre of the Néron model at the closed point `x`. -/
noncomputable abbrev NeronModel.fibre (x : D.Place) : Scheme := N.X.hom.fiber x.1

/-- geometric special fibre `𝒜_x ×_{k(x)} \bar{k(x)}`. -/
noncomputable abbrev NeronModel.geomFibre (x : D.Place) : Scheme :=
  pullback (N.X.hom.fiberToSpecResidueField x.1)
    (Spec.map (CommRingCat.ofHom (algebraMap (D.C.residueField x.1)
      (AlgebraicClosure (D.C.residueField x.1)))))

/-- `c_x = #Φ_x(k(x))`: the number of connected components of `𝒜_x` that are geometrically
connected, i.e. the `k(x)`-rational points of the finite étale scheme `π₀(𝒜_x)`. -/
noncomputable def NeronModel.tamagawa (x : D.Place) : ℕ :=
  Nat.card {S : Set (N.fibre x) | (∃ y, S = connectedComponent y) ∧
    _root_.IsConnected ((fun z => (pullback.fst (N.X.hom.fiberToSpecResidueField x.1)
      (Spec.map (CommRingCat.ofHom (algebraMap (D.C.residueField x.1)
        (AlgebraicClosure (D.C.residueField x.1)))))) z) ⁻¹' S)}

/-- `τ(A) = ∏_v c_v`. -/
noncomputable def NeronModel.tau : ℕ := ∏ᶠ x : D.Place, N.tamagawa x

end Tamagawa

section Lie
variable {K : Type u} [Field K]

/-- `Lie A (K) = ker (A(K[ε]) → A(K))`. -/
noncomputable def LieGrp (A : AbelianVariety K) : AddSubgroup (AP A (DualNumber K)) :=
  (ptMap A (TrivSqZeroExt.fstHom K K K)).ker

/-- `a + bε ↦ a + c b ε`. -/
noncomputable def scaleAlg (c : K) : DualNumber K →ₐ[K] DualNumber K :=
  DualNumber.lift ⟨(Algebra.ofId K (DualNumber K), algebraMap K (DualNumber K) c * DualNumber.eps), by
    constructor
    · rw [_root_.mul_mul_mul_comm, DualNumber.eps_mul_eps, mul_zero]
    · intro a; exact Commute.all _ _⟩

/-- The `K`-vector space structure on `Lie A (K)`, pinned as scaling of `ε`. -/
class LieStr (A : AbelianVariety K) where
  [mod : Module K (LieGrp A)]
  smul_eq : ∀ (c : K) (P : LieGrp A),
    ((c • P : LieGrp A) : AP A (DualNumber K)) = ptMap A (scaleAlg c) (P : AP A (DualNumber K))

end Lie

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

section NeronLattice
variable {D : CurveData.{u}} {A : AbelianVariety D.K} (N : NeronModel D A) (x : D.Place)

/-- `P ∈ Lie A (K)` lies in the Néron lattice `Lie 𝒜 (𝒪_x) = ker (𝒜(𝒪_x[ε]) → 𝒜(𝒪_x))` at `x`. -/
def InNeronLat (P : AP A (DualNumber D.K)) : Prop :=
  ∃ Q : ocStr x (TrivSqZeroExt.inlHom (D.R x) (D.R x)) ⟶ N.X,
    redOC x ≫ Q = 1 ∧
    (Over.mapPullbackAdj (genMor D)).homEquiv _ _ (genOC x ≫ Q) ≫ N.genIso.hom = P.toMul

/-- the Néron lattice at `x` inside `Lie A (K)`. -/
noncomputable def neronLat [LieStr A] : AddSubgroup (LieGrp A) :=
  AddSubgroup.closure {P : LieGrp A | InNeronLat N x P.1}

/-- the reference lattice `⊕ 𝒪_x b_i` for a `K`-basis `b` of `Lie A (K)`. -/
noncomputable def refLat [LieStr A] {d : ℕ} (b : Module.Basis (Fin d) D.K (LieGrp A)) :
    AddSubgroup (LieGrp A) :=
  letI : Module (D.R x) (LieGrp A) := Module.compHom _ (algebraMap (D.R x) D.K)
  (Submodule.span (D.R x) (Set.range b)).toAddSubgroup

/-- `deg ω_A = Σ_x log_q [Λ₀ : Λ_x]` (generalized index of the Néron lattice relative to the
reference lattice); `H(A) = q ^ deg ω_A`. -/
noncomputable def degOmega [LieStr A] {d : ℕ} (b : Module.Basis (Fin d) D.K (LieGrp A)) : ℤ :=
  ∑ᶠ x : D.Place,
    ((Nat.log D.q ((neronLat N x).addSubgroupOf (refLat x b)).index : ℤ) -
      (Nat.log D.q ((refLat x b).addSubgroupOf (neronLat N x)).index : ℤ))

end NeronLattice


section Height
variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- `φ(P)` for a morphism `φ : A ⟶ B` and `P ∈ A(K)`. -/
noncomputable def ptComp {A B : AbelianVariety K} (φ : A.X ⟶ B.X) (P : AP A K) : AP B K :=
  Additive.ofMul (P.toMul ≫ φ)

/-- The dual abelian variety `B = A^∨` together with the Néron–Tate pairing
`⟨ , ⟩ : A(K) × A^∨(K) → ℝ`, as data with axioms (see the comment block). -/
structure NeronTateData (q : ℕ) where
  B : AbelianVariety K
  pair : AP A K → AP B K → ℝ
  add_left : ∀ P P' Q, pair (P + P') Q = pair P Q + pair P' Q
  add_right : ∀ P Q Q', pair P (Q + Q') = pair P Q + pair P Q'
  rat : ∀ P Q, ∃ r : ℚ, pair P Q = r * Real.log q
  nondeg_left : ∀ P, (∀ Q, pair P Q = 0) → P ∈ AddCommGroup.torsion (AP A K)
  nondeg_right : ∀ Q, (∀ P, pair P Q = 0) → Q ∈ AddCommGroup.torsion (AP B K)
  dim_eq : topologicalKrullDim B.X.left = topologicalKrullDim A.X.left
  polarization : ∃ φ : A.X ⟶ B.X, IsMonHom φ ∧ IsFinite φ.left ∧ Surjective φ.left ∧
    ∀ P, 0 ≤ pair P (ptComp φ P)

variable {A}

/-- `Reg(A) = |det ⟨P_i, Q_j⟩|` for `ℤ`-bases of `A(K)/tors` and `A^∨(K)/tors`
(lifted arbitrarily; the pairing kills torsion). -/
noncomputable def regulator {q : ℕ} (T : NeronTateData A q) {r : ℕ}
    (b₁ : Module.Basis (Fin r) ℤ (AP A K ⧸ AddCommGroup.torsion (AP A K)))
    (b₂ : Module.Basis (Fin r) ℤ (AP T.B K ⧸ AddCommGroup.torsion (AP T.B K))) : ℝ :=
  |Matrix.det (Matrix.of fun i j => T.pair (Quotient.out (b₁ i)) (Quotient.out (b₂ j)))|

end Height

section Claims

/-- `f` is a meromorphic continuation of the Euler product `L(A, s)` (convergent for `Re s > 3/2`). -/
def IsContinuation {D : CurveData.{u}} {A : AbelianVariety D.K} {ℓ : ℕ} [Fact ℓ.Prime]
    (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (F : ∀ x : D.Place, Gx D x) (emb : ℚ_[ℓ] →+* ℂ) (f : ℂ → ℂ) : Prop :=
  MeromorphicOn f Set.univ ∧ ∀ s : ℂ, 3 / 2 < s.re → f s = LFun D T F emb s

/-- (1) rank: `ord_{s=1} L(A,s) = rank A(K)` (and `A(K)` has finite rank, `L` continues). -/
theorem reading_ffbsd_rank :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ),
    ∃ (r : ℕ) (f : ℂ → ℂ), Module.rank ℤ (AP A D.K) = r ∧ IsContinuation T F emb f ∧
      meromorphicOrderAt f 1 = (r : ℤ) := by
  sorry

/-- (2) `Ш(A/K)` is finite. -/
theorem reading_ffbsd_sha :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K)
      (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x), Finite (Sha D A σ) := by
  sorry

/-- (3) leading term. -/
theorem reading_ffbsd_leading :
    ∀ (D : CurveData.{u}) (A : AbelianVariety D.K) (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ ringChar D.k →
    ∀ (T : ∀ x : D.Place, TateData A ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
      (F : ∀ x : D.Place, Gx D x), (∀ x, IsGeomFrob D x (F x)) →
    ∀ (emb : ℚ_[ℓ] →+* ℂ)
      (σ : ∀ x : D.Place, Ksep D →ₐ[D.K] Lx D x)
      (N : NeronModel D A) (NT : NeronTateData A D.q) [LieStr A]
      (r : ℕ) (b₁ : Module.Basis (Fin r) ℤ (AP A D.K ⧸ AddCommGroup.torsion (AP A D.K)))
      (b₂ : Module.Basis (Fin r) ℤ (AP NT.B D.K ⧸ AddCommGroup.torsion (AP NT.B D.K)))
      (d : ℕ) (bL : Module.Basis (Fin d) D.K (LieGrp A))
      (f : ℂ → ℂ), IsContinuation T F emb f →
    Filter.Tendsto (fun s : ℂ => f s / (s - 1) ^ r) (nhdsWithin 1 {1}ᶜ)
      (nhds (((Nat.card (Sha D A σ) : ℝ) * regulator NT b₁ b₂ * (N.tau : ℝ) *
        (D.q : ℝ) ^ (-(degOmega N bL + (d : ℤ) * (genus D - 1))) /
        ((Nat.card (AddCommGroup.torsion (AP A D.K)) : ℝ) *
          (Nat.card (AddCommGroup.torsion (AP NT.B D.K)) : ℝ)) : ℝ) : ℂ)) := by
  sorry

end Claims

end ReaderFFBSDB

/-!
# Justification of the choices (reader B)

**Global function field, curve, places.** A global function field is `D.K = k(C)` for
`D : CurveData`: `k` a finite field, `C` a smooth (relative dimension 1), proper, geometrically
integral `k`-scheme (so `k` is the constant field of `K`: it is algebraically closed in
`k(C)` by geometric integrality; `C` is the smooth projective model).  `K` is *literally*
`C.functionField` (stalk at the generic point).  Every global function field is of this form and
`(k, C)` is determined by `K` up to unique isomorphism, so quantifying over `D` quantifies over
every `K`.  `CurveData.dvr` is a redundant true fact (stalks at closed points of a regular
curve are DVRs) recorded so that Mathlib's `adicCompletion` can be used; it is not a restriction.
`q = Nat.card k`, `p = ringChar k`.  Places = closed points `x` of `C`; `R x = O_{C,x}`
(a DVR with fraction field `K`), `hv x` its maximal ideal as a `HeightOneSpectrum`,
`Kv x = (hv x).adicCompletion K` (the completion `K_v`), `qv x = #(residue field)`, `deg x` is
`log_q q_x`.  Genus: `genus D = max_E (deg E - ℓ(E) + 1)` (Stichtenoth's definition, = `dim H¹(C,O)`).

**Abelian variety, A(L), dual.** `AbelianVariety K`: a group object in `Over (Spec K)` which is
proper and geometrically integral (hence finite type, separated, commutative: Mathlib's
`isCommMonObj_of_isProper_of_geometricallyIntegral` gives an `AddCommGroup` on points).
`A(L) = AP A L = Hom_{Spec K}(Spec L, A)` for a `K`-algebra `L` (K-points: `L = K`).
`g ∈ Aut(L/K)` acts by `P ↦ P ∘ Spec g` (a left action; additive by `MonObj.comp_mul`).
The *dual* abelian variety and the Néron–Tate pairing are NOT definable from Mathlib
(no line bundles/Pic).  `NeronTateData A q` is a structure of data (an abelian variety `B`, a real
pairing) with axioms: bi-additivity, values in `ℚ·log q`, non-degeneracy modulo torsion on both
sides, `dim B = dim A`, existence of a polarisation-like isogeny `φ : A → B` (finite, surjective,
group hom) with `⟨P, φP⟩ ≥ 0`.  **These axioms do NOT pin `B` and the pairing up to the isomorphism
that matters: the normalisation (the scale of the height pairing, and `B` vs. a Frobenius twist or
another isogenous variety) is not determined, because it is the height of the Poincaré bundle and
Mathlib has no tensor product of line bundles/Weil heights.  Hence `reading_ffbsd_leading` as
written, which quantifies over every `NeronTateData`, is STRONGER than (false as stated for
rescaled pairings of) the true statement when `r ≥ 1`; for `r = 0` the pairing does not enter
(`Reg = 1`, `#A^∨(K)_tors` is the only residual dependence).**  This is the one place where my
reading is knowingly not pinned.

**ℓ-adic objects.** `TateGroup A ℓ L = lim_n A(L)[ℓⁿ]` (sequences `x_n`, `x_0 = 0`, `ℓ x_{n+1} = x_n`).
`TateData A ℓ L G act` is a structure pinning `V_ℓ A(L)` with the `G`-action: a finite-dimensional
`ℚ_ℓ`-space `V`, an additive injection `incl` of `T_ℓ` whose image is a finitely generated
`ℤ_ℓ`-lattice spanning `V`, and a `ℚ_ℓ`-linear `G`-action equivariant for `incl`.  Such `(V, incl, ρ)`
is unique up to unique isomorphism over `T_ℓ` (a lattice's `ℤ_ℓ`-structure is recovered from its
group structure by completeness; I checked the char. polynomials are unambiguous because they are
determined mod `ℓⁿ` by the abelian-group structure of `T/ℓⁿT`).  The local one is taken for
`L = K_v^{sep}`, `G = Gal(K_v^{sep}/K_v)` acting through `restrictScalars`; torsion prime to `p` of
`A(K̄_v)` equals that of `A(K_v^{sep})` so this is `V_ℓ A` of `A_{K̄_v}`.  Taking the local Galois
group directly is the brief's `D_v ≅ Gal(K̄_v/K_v)` with the embedding `K̄ → K̄_v` already absorbed
(`V_ℓ A(K̄) ≅ V_ℓ A(K̄_v)` as `D_v`-modules), so the L-factor is independent of the embedding.
`H¹(A_{K̄}, ℚ_ℓ) = Dual V` with contragredient action `λ ↦ λ ∘ ρ(g)⁻¹`.  Inertia `I_v ⊂ G_{K_v}`:
`g` with `g y - y ∈ 𝔪_B` for all `y ∈ B`, `B` the integral closure of `𝒪_v` in `K_v^{sep}` (the
valuation ring); `IsGeomFrob g`: `(g y)^{q_v} - y ∈ 𝔪_B` for `y ∈ B` (induces `y ↦ y^{1/q_v}`).
`localPoly = reverse (charpoly (Fr | H¹^{I_v})) = det(1 - Fr·X | H¹^{I_v})` (junk `1` only if `Fr`
did not preserve the invariants, which cannot happen since `I_v ⊴ G_{K_v}`).  The Frobenius lift
`F x` is universally quantified (the factor does not depend on it).
`L(A,s) = LFun`: the Euler product `∏'_v (L_v(q_v^{-s}))⁻¹` over all closed points, with the coefficients
transported along an arbitrary field embedding `emb : ℚ_ℓ → ℂ` (universally quantified; the
coefficients are integers independent of `ℓ`, so nothing depends on `emb`).  The product converges
for `Re s > 3/2`; `ord_{s=1}` and the leading coefficient are those of the meromorphic continuation
`f` (`IsContinuation`: meromorphic on `ℂ`, equal to the product on `Re s > 3/2`; unique by the
identity theorem).  In claim 1 the continuation is asserted to exist (`∃ f`), in claim 3 it is a
universally quantified hypothesis (any two agree).  The variable is `s`, `(s-1)^r` as in the brief.

**Ш.** Cohomology is Galois cohomology of `G_K = Aut(K^{sep}/K)` (Krull topology) with coefficients
in the discrete module `A(K^{sep})` (the separable closure is the correct choice; with `A(K̄)` the
`p`-part can differ).  `Ш` = (continuous = locally constant) cocycles `G_K → A(K^{sep})` that are
locally trivial at every place `x` (`LocallyTrivial`: after restriction along
`G_{K_x} → G_K` determined by the embedding `σ x : K^{sep} → K_x^{sep}` -- stated relationally: for
all `h, g` with `σ(g y) = h (σ y)` -- and pushforward `A(K^{sep}) → A(K_x^{sep})`, the cocycle is
a coboundary of some `m ∈ A(K_x^{sep})`), modulo global coboundaries.  The class set of locally
trivial cocycles is exactly the kernel `ker(H¹(K,A) → ∏_v H¹(K_v,A))`.  The family of embeddings `σ` is
universally quantified (changing it conjugates the local conditions).  `Nat.card` of an infinite type
is `0`, but claim 2 asserts `Finite`, and claim 3's right-hand side would then be `0`, contradicting a
nonzero leading term, so no junk makes the claims trivially true.

**Néron model, `c_v`, `τ`.** `NeronModel D A`: `X : Over C` a group object, smooth, separated, finite
type over `C`, with an iso of group objects of its generic fibre `(genMor)^*X ≅ A` and the Néron
mapping property for every smooth `C`-scheme `Y` (existence and uniqueness of the extension).  This pins
`X` up to unique isomorphism, so `τ` is independent of the choice.  `c_x` = number of connected
components of the special fibre `𝒜_x` that are geometrically connected (components whose preimage in
`𝒜_x ×_{k(x)} \bar{k(x)}` is connected) = `#Φ_x(k(x))`; `τ = ∏ᶠ_x c_x` (`1` for almost all `x`).

**ω_A, H(A), Lie.** `LieGrp A = ker(A(K[ε]) → A(K))`; `LieStr A` pins its `K`-vector space structure as
scaling of `ε` (a class: the tangent space *is* a vector space, `smul_eq` determines it).  The Néron
lattice `Lie 𝒜(𝒪_x) = ker(𝒜(𝒪_x[ε]) → 𝒜(𝒪_x))` is `neronLat N x` (`InNeronLat`: the `K[ε]`-point
extends to an `𝒪_x[ε]`-point of `𝒜` reducing to the identity).  For a `K`-basis `bL` of `Lie A`,
`degOmega N bL = Σ_x (log_q [Λ₀:Λ₀∩Λ_x] - log_q [Λ_x:Λ₀∩Λ_x]) = deg ω_A` where `Λ₀ = ⊕ 𝒪_x b_i`
(it is `deg (det Lie 𝒜)⁻¹`, independent of `bL` by the product formula) and `H(A) = q^{deg ω_A}`.  I use the
brief's second form of the formula, `q^{χ(C, Lie 𝒜)} = (H(A) q^{d(g-1)})⁻¹` (Riemann–Roch), with `d`
the length of the basis `bL` (`= dim A`).

**Regulator.** `regulator NT b₁ b₂ = |det ⟨P_i,Q_j⟩|` for `ℤ`-bases of `A(K)/tors`, `A^∨(K)/tors`
(each of length `r`; lifts chosen arbitrarily, the pairing kills torsion).  `Reg(A) = (log q)^r Reg_q`
is already included since the pairing is the real-valued height (values in `ℚ log q`).

**Quantifiers.** All claims are universal in `D` (every global function field), `A`, `ℓ` prime
`≠ p`, and every auxiliary choice (`TateData` family `T`, Frobenius lifts `F`, `emb`, embeddings
`σ`, Néron model `N`, `NeronTateData NT`, `LieStr`, bases `b₁ b₂ bL`, continuation `f`).  Claim 1 states
existence of `r` with `rank_ℤ A(K) = r` (so finite generation is asserted; cardinal `Module.rank`, no
`finrank` junk) and `ord = r`; claim 3 takes `r` and bases of `A(K)/tors`, `A^∨(K)/tors` of that length.
`ℓ = p` excluded by `ℓ ≠ ringChar D.k`.  Junk risks: `tprod` is `1` off its convergence region (not used:
only `Re s > 3/2`); `finprod` junk `1` if infinite support (theory: finite support); `iSup` in `genus`
(theory: bounded); `Nat.log` of a non-power (theory: exact powers of `q`); an empty set of places is
impossible (`C` is a curve).  The three claims cannot be trivially true: claim 1 asserts existence of a
meromorphic continuation and an exact order; claim 3 asserts convergence of a quotient to an explicit
positive number.
-/
