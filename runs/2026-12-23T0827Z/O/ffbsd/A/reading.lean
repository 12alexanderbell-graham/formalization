import Mathlib

/-!
# Blind reading A (Opus): `FunctionFieldBSD`

The Birch–Swinnerton-Dyer conjecture for abelian varieties over global function fields, in full
(rank part, finiteness of Ш, leading-term formula), written from the textbook definitions with
Mathlib's general notions only.  Every object is either *defined* from Mathlib, or is a structure
whose axioms are Mathlib-expressible and pin the object up to the (unique) isomorphism relevant to
the claim (the curve `C` and the Néron model `𝒩`).  See the comment block at the end of the file
for the justification of every choice and every junk value.
-/

open CategoryTheory AlgebraicGeometry Limits

universe u

noncomputable section

namespace ReaderFFBSDA

open scoped MonObj

/-! ### The global function field: places, residue fields, completions, Galois groups -/

/-- The places of `K`: normalized discrete valuations `v : K → ℤᵐ⁰` (surjective, i.e. `v(π) = e^{-1}`
for a uniformizer).  For a global function field these are exactly the nontrivial valuations
trivial on `𝔽_q`, each counted once. -/
def Place (K : Type u) [Field K] : Type u :=
  {v : Valuation K (WithZero (Multiplicative ℤ)) // Function.Surjective v}

variable {K : Type u} [Field K]

/-- `k(v)`, the residue field of the valuation ring of `v` -/
abbrev Place.resField (v : Place K) : Type u :=
  IsLocalRing.ResidueField v.1.valuationSubring

/-- `q_v = #k(v)` -/
def Place.card (v : Place K) : ℕ := Nat.card v.resField

/-- `K_v`, the completion of `K` at `v` -/
abbrev Place.Kv (v : Place K) : Type u := v.1.Completion

def Place.toKv (v : Place K) : K →+* v.Kv :=
  (UniformSpace.Completion.coeRingHom).comp (WithVal.equiv v.1).symm.toRingHom

/-- `K_v^sep` -/
abbrev Place.Kvs (v : Place K) : Type u := SeparableClosure v.Kv

def Place.toKvs (v : Place K) : K →+* v.Kvs :=
  (algebraMap v.Kv v.Kvs).comp v.toKv

/-- `Gal(K_v^sep/K_v)` -/
abbrev Place.Galv (v : Place K) : Type u := v.Kvs ≃ₐ[v.Kv] v.Kvs

/-- `x` lies in the valuation ring `O'` of `K_v^sep` (the integral closure of `O_v`) -/
def Place.IsIntegralKvs (v : Place K) (x : v.Kvs) : Prop :=
  ∃ P : Polynomial v.Kv, P.Monic ∧ (∀ i, Valued.v (P.coeff i) ≤ 1) ∧ Polynomial.aeval x P = 0

/-- `x` lies in the maximal ideal of the valuation ring `O'` of `K_v^sep` -/
def Place.IsMaxKvs (v : Place K) (x : v.Kvs) : Prop :=
  v.IsIntegralKvs x ∧ (x = 0 ∨ ¬ v.IsIntegralKvs x⁻¹)

/-- `K^sep` -/
abbrev Ks (K : Type u) [Field K] : Type u := SeparableClosure K
/-- `Gal(K^sep/K)`, with Mathlib's Krull topology -/
abbrev GalK (K : Type u) [Field K] : Type u := Ks K ≃ₐ[K] Ks K

/-- an embedding `K^sep → K_v^sep` over `K` -/
structure LocalEmb (v : Place K) where
  emb : Ks K →+* v.Kvs
  hemb : emb.comp (algebraMap K (Ks K)) = v.toKvs

/-- `τ ∈ Gal(K_v^sep/K_v)` restricts (through the embedding) to `σ ∈ Gal(K^sep/K)`; the `σ` arising
this way form the decomposition group `D_v` -/
def LocalEmb.Over {v : Place K} (e : LocalEmb v) (σ : GalK K) (τ : v.Galv) : Prop :=
  ∀ x : Ks K, e.emb (σ x) = τ (e.emb x)

/-- `τ` acts trivially on the residue field of `K_v^sep` -/
def IsInertiaLoc (v : Place K) (τ : v.Galv) : Prop :=
  ∀ x : v.Kvs, v.IsIntegralKvs x → v.IsMaxKvs (τ x - x)

/-- `τ` induces `x ↦ x^{1/q_v}` on the residue field of `K_v^sep` (geometric Frobenius) -/
def IsGeomFrobLoc (v : Place K) (τ : v.Galv) : Prop :=
  ∀ x : v.Kvs, v.IsIntegralKvs x → v.IsMaxKvs ((τ x) ^ v.card - x)

/-- the inertia group `I_v ⊆ D_v ⊆ Gal(K^sep/K)` -/
def inertia {v : Place K} (e : LocalEmb v) : Set (GalK K) :=
  {σ | ∃ τ : v.Galv, e.Over σ τ ∧ IsInertiaLoc v τ}

/-- the auxiliary choices at `v`: an embedding `K^sep → K_v^sep` and a geometric Frobenius
`Fr_v ∈ D_v` -/
structure LocalChoice (v : Place K) extends LocalEmb v where
  frob : GalK K
  hfrob : ∃ τ : v.Galv, toLocalEmb.Over frob τ ∧ IsGeomFrobLoc v τ

/-! ### Abelian varieties and their points -/

/-- An abelian variety over `K`: a group object in `K`-schemes, proper (hence separated and of finite
type) and geometrically integral.  The fields `integral`, `noeth` are consequences of the others
(recorded as instances only for `Scheme.ord`). -/
structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (.of K))
  [grp : GrpObj X]
  [proper : IsProper X.hom]
  [geomInt : GeometricallyIntegral X.hom]
  [integral : IsIntegral X.left]
  [noeth : IsLocallyNoetherian X.left]

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.geomInt
  AbelianVariety.integral AbelianVariety.noeth

/-- commutativity (a theorem in Mathlib) -/
instance (A : AbelianVariety K) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def ptsObj {L : Type u} [CommRing L] (φ : K →+* L) : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom φ))

/-- `A(L)` for a `K`-algebra `φ : K → L` -/
abbrev Pts (A : AbelianVariety K) {L : Type u} [CommRing L] (φ : K →+* L) : Type u :=
  ptsObj φ ⟶ A.X

abbrev PtsAdd (A : AbelianVariety K) {L : Type u} [CommRing L] (φ : K →+* L) : Type u :=
  Additive (Pts A φ)

def ptsMap {L L' : Type u} [CommRing L] [CommRing L'] (φ : K →+* L) (ψ : K →+* L')
    (h : L →+* L') (hh : h.comp φ = ψ) : ptsObj ψ ⟶ ptsObj φ :=
  Over.homMk (Spec.map (CommRingCat.ofHom h)) (by
    simp only [ptsObj, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hh])

/-- functoriality of points in the algebra -/
def push (A : AbelianVariety K) {L L' : Type u} [CommRing L] [CommRing L'] (φ : K →+* L)
    (ψ : K →+* L') (h : L →+* L') (hh : h.comp φ = ψ) : PtsAdd A φ →+ PtsAdd A ψ where
  toFun P := Additive.ofMul (ptsMap φ ψ h hh ≫ (Additive.toMul P : Pts A φ))
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' _ _ := congrArg Additive.ofMul (MonObj.comp_mul _ _ _)


/-! ### Galois action on points -/

/-- the action of `σ ∈ Gal(K^sep/K)` on `A(K^sep)` -/
def galPts (A : AbelianVariety K) (σ : GalK K) :
    PtsAdd A (algebraMap K (Ks K)) →+ PtsAdd A (algebraMap K (Ks K)) :=
  push A _ _ σ.toRingHom (RingHom.ext fun x => σ.commutes x)

/-! ### Tate module and `H¹(A_{K^sep}, ℚ_ℓ)` -/

section Tate
variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `ℚ_ℓ/ℤ_ℓ` -/
abbrev QZ : Type := ℚ_[ℓ] ⧸ LinearMap.range (Algebra.linearMap ℤ_[ℓ] ℚ_[ℓ])

/-- `T_ℓ A = Hom(ℚ_ℓ/ℤ_ℓ, A(K^sep))` -/
def Tate (A : AbelianVariety K) : Type u := QZ ℓ →+ PtsAdd A (algebraMap K (Ks K))

instance (A : AbelianVariety K) : AddCommGroup (Tate ℓ A) :=
  inferInstanceAs (AddCommGroup (QZ ℓ →+ PtsAdd A (algebraMap K (Ks K))))

instance (A : AbelianVariety K) : Module ℤ_[ℓ] (Tate ℓ A) :=
  Module.compHom (R := ℤ_[ℓ]ᵈᵐᵃ) (QZ ℓ →+ PtsAdd A (algebraMap K (Ks K)))
    ((RingEquiv.toOpposite ℤ_[ℓ]).toRingHom : ℤ_[ℓ] →+* ℤ_[ℓ]ᵐᵒᵖ)

/-- the Galois action on the Tate module -/
def galTate (A : AbelianVariety K) (σ : GalK K) : Tate ℓ A →ₗ[ℤ_[ℓ]] Tate ℓ A where
  toFun t := (galPts A σ).comp t
  map_add' a b := AddMonoidHom.comp_add (galPts A σ) a b
  map_smul' _ _ := rfl

/-- `H¹(A_{K^sep}, ℚ_ℓ) = Hom_{ℤ_ℓ}(T_ℓ A, ℚ_ℓ)` -/
abbrev H1 (A : AbelianVariety K) : Type u := Tate ℓ A →ₗ[ℤ_[ℓ]] ℚ_[ℓ]

/-- contragredient action -/
def galH1 (A : AbelianVariety K) (σ : GalK K) : H1 ℓ A →ₗ[ℚ_[ℓ]] H1 ℓ A where
  toFun f := f ∘ₗ galTate ℓ A σ⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Tate

/-! ### Local factors and the L-function -/

section Lfun
variable (ℓ : ℕ) [Fact ℓ.Prime] (A : AbelianVariety K)

/-- `H¹(A_{K^sep}, ℚ_ℓ)^{I_v}` -/
def inertiaInv {v : Place K} (e : LocalEmb v) : Submodule ℚ_[ℓ] (H1 ℓ A) :=
  ⨅ σ ∈ inertia e, LinearMap.ker (galH1 ℓ A σ - LinearMap.id)

open Classical in
/-- `det(1 - Fr_v T | H¹^{I_v})` over `ℚ_ℓ` -/
def localPolyQl {v : Place K} (c : LocalChoice v) : Polynomial ℚ_[ℓ] :=
  if h : (∀ w ∈ inertiaInv ℓ A c.toLocalEmb, galH1 ℓ A c.frob w ∈ inertiaInv ℓ A c.toLocalEmb) ∧
      FiniteDimensional ℚ_[ℓ] (inertiaInv ℓ A c.toLocalEmb) then
    haveI := h.2
    (LinearMap.charpoly ((galH1 ℓ A c.frob).restrict h.1)).reverse
  else 1

open Classical in
/-- the same polynomial, as a polynomial with integer coefficients -/
def localPolyZ {v : Place K} (c : LocalChoice v) : Polynomial ℤ :=
  if h : ∃ P : Polynomial ℤ, P.map (Int.castRingHom ℚ_[ℓ]) = localPolyQl ℓ A c then h.choose
  else 1

/-- `L(A, s) = ∏_v L_v(A, q_v^{-s})^{-1}` -/
def Lfun (c : ∀ v : Place K, LocalChoice v) (s : ℂ) : ℂ :=
  ∏' v : Place K,
    (((localPolyZ ℓ A (c v)).map (Int.castRingHom ℂ)).eval ((v.card : ℂ) ^ (-s)))⁻¹

end Lfun

/-! ### Tate–Shafarevich group -/

section Sha
variable (A : AbelianVariety K)

/-- the discrete `Gal(K^sep/K)`-module `A(K^sep)` -/
abbrev MKs : Type u := PtsAdd A (algebraMap K (Ks K))

/-- the action of `Gal(K_v^sep/K_v)` on `A(K_v^sep)` -/
def galLoc (v : Place K) (τ : v.Galv) : PtsAdd A v.toKvs →+ PtsAdd A v.toKvs :=
  push A _ _ τ.toRingHom (RingHom.ext fun x => by simp [Place.toKvs])

/-- `A(K^sep) → A(K_v^sep)` along the chosen embedding -/
def locPush {v : Place K} (e : LocalEmb v) : MKs A →+ PtsAdd A v.toKvs :=
  push A _ _ e.emb e.hemb

/-- continuous (= locally constant) 1-cocycles `Gal(K^sep/K) → A(K^sep)` -/
structure Cocycle where
  f : GalK K → MKs A
  cont : IsLocallyConstant f
  cocycle : ∀ σ τ : GalK K, f (σ * τ) = f σ + galPts A σ (f τ)

/-- the restriction to every place is a coboundary, in `H¹(K_v, A)` -/
def Cocycle.LocTriv {A : AbelianVariety K} (z : Cocycle A) : Prop :=
  ∀ (v : Place K) (e : LocalEmb v), ∃ m : PtsAdd A v.toKvs,
    ∀ (τ : v.Galv) (σ : GalK K), e.Over σ τ → locPush A e (z.f σ) = galLoc A v τ m - m

/-- `Ш(A/K) = ker(H¹(K, A) → ∏_v H¹(K_v, A))`: locally trivial cocycles modulo global
coboundaries -/
def Sha : Type u :=
  Quot (fun z w : {z : Cocycle A // z.LocTriv} =>
    ∃ m : MKs A, ∀ σ : GalK K, z.1.f σ - w.1.f σ = galPts A σ m - m)

/-- sanity: `Ш` is inhabited (the zero cocycle), so `Finite (Sha A)` is not vacuous -/
instance : Nonempty (Sha A) :=
  ⟨Quot.mk _ ⟨⟨fun _ => 0, IsLocallyConstant.const 0, fun σ _ => by simp⟩,
    fun _ _ => ⟨0, fun _ _ _ => by simp⟩⟩⟩

end Sha

/-! ### The curve `C` -/

/-- the smooth projective curve `C/𝔽_q` with function field `K`: integral, proper and smooth over
`𝔽_q`, with an `𝔽_q`-isomorphism `𝔽_q(C) ≅ K`.  Unique up to unique isomorphism. -/
structure SmoothCurve (Fq K : Type u) [Field Fq] [Field K] [Algebra Fq K] where
  C : Scheme.{u}
  str : C ⟶ Spec (.of Fq)
  [integral : IsIntegral C]
  [proper : IsProper str]
  [smooth : Smooth str]
  ff : C.functionField ≃+* K
  compat : ∀ c : Fq, ff ((C.presheaf.germ ⊤ (genericPoint C) trivial).hom
    (str.appTop.hom ((Scheme.ΓSpecIso (.of Fq)).inv.hom c))) = algebraMap Fq K c

attribute [instance] SmoothCurve.integral SmoothCurve.proper SmoothCurve.smooth

variable {Fq : Type u} [Field Fq] [Algebra Fq K]

/-- `Spec K → C`, the generic point -/
def SmoothCurve.eta (Cc : SmoothCurve Fq K) : Spec (.of K) ⟶ Cc.C :=
  Spec.map (CommRingCat.ofHom (Cc.ff : Cc.C.functionField →+* K)) ≫
    Cc.C.fromSpecStalk (genericPoint Cc.C)

/-- The Néron model `𝒩 → C` of `A`: smooth, separated, of finite type, a group object over `C`, with
generic fibre `A` (a pullback square along `Spec K → C`, compatible with the group laws), and the
Néron mapping property for all smooth `C`-schemes.  Unique up to unique isomorphism. -/
structure NeronModel (Cc : SmoothCurve Fq K) (A : AbelianVariety K) where
  N : Over Cc.C
  [smooth : Smooth N.hom]
  [sep : IsSeparated N.hom]
  [qc : QuasiCompact N.hom]
  [lft : LocallyOfFiniteType N.hom]
  [grp : GrpObj N]
  j : A.X.left ⟶ N.left
  isPb : IsPullback j A.X.hom N.hom Cc.eta
  grpCompat : ∀ (T : Scheme.{u}) (t : T ⟶ Spec (.of K)) (a b : Over.mk t ⟶ A.X),
    (a * b).left ≫ j =
      (((Over.homMk (a.left ≫ j) (by rw [Category.assoc, isPb.w, ← Category.assoc, Over.w a]; rfl) :
          Over.mk (t ≫ Cc.eta) ⟶ N) *
        (Over.homMk (b.left ≫ j) (by rw [Category.assoc, isPb.w, ← Category.assoc, Over.w b]; rfl) :
          Over.mk (t ≫ Cc.eta) ⟶ N)) : Over.mk (t ≫ Cc.eta) ⟶ N).left
  neron : ∀ (Y : Scheme.{u}) (g : Y ⟶ Cc.C), Smooth g →
    ∀ (YK : Scheme.{u}) (i : YK ⟶ Y) (gK : YK ⟶ Spec (.of K)), IsPullback i gK g Cc.eta →
    ∀ a : YK ⟶ A.X.left, a ≫ A.X.hom = gK →
    ∃! b : Y ⟶ N.left, b ≫ N.hom = g ∧ i ≫ b = a ≫ j

attribute [instance] NeronModel.smooth NeronModel.sep NeronModel.qc NeronModel.lft NeronModel.grp

section Neron
variable {Cc : SmoothCurve Fq K} {A : AbelianVariety K} (𝒩 : NeronModel Cc A)

/-- closed points (= places of `K`, for `X = C`) -/
def closedPts (X : Scheme.{u}) : Type u := {x : X // IsClosed ({x} : Set X)}

/-- `c_x = #Φ_x(k(x))`, counted as the connected components of the fibre `𝒩_x` that carry a
`k(x)`-rational point -/
def tamagawa (x : Cc.C) : ℕ :=
  Nat.card {Z : _root_.ConnectedComponents (𝒩.N.hom.base ⁻¹' {x}) //
    ∃ (s : Spec (Cc.C.residueField x) ⟶ 𝒩.N.left) (_ : s ≫ 𝒩.N.hom = Cc.C.fromSpecResidueField x)
      (y : 𝒩.N.hom.base ⁻¹' {x}),
      (y : 𝒩.N.left) = s.base (IsLocalRing.closedPoint (Cc.C.residueField x)) ∧
        _root_.ConnectedComponents.mk y = Z}

/-- `τ(A) = ∏_v c_v` -/
def tau : ℕ := ∏ᶠ x : closedPts Cc.C, tamagawa 𝒩 x.1

end Neron

/-! ### `Lie 𝒩` and `χ(C, Lie 𝒩)` (Čech, two affine opens) -/

section Lie
variable {Cc : SmoothCurve Fq K} {A : AbelianVariety K} (𝒩 : NeronModel Cc A)

variable (Fq) in
def epsMap : Spec (.of (DualNumber Fq)) ⟶ Spec (.of Fq) :=
  Spec.map (CommRingCat.ofHom (algebraMap Fq (DualNumber Fq)))

variable (Cc) in
/-- `U[ε] = U ×_{𝔽_q} 𝔽_q[ε]` -/
abbrev thick (U : Cc.C.Opens) : Scheme.{u} := pullback (U.ι ≫ Cc.str) (epsMap Fq)

variable (Cc) in
/-- `U[ε] → U → C` -/
def thickTo (U : Cc.C.Opens) : thick Cc U ⟶ Cc.C := pullback.fst _ _ ≫ U.ι

variable (Cc) in
/-- `U → U[ε]` (`ε ↦ 0`) -/
def zeroSec (U : Cc.C.Opens) : (U : Scheme.{u}) ⟶ thick Cc U :=
  pullback.lift (𝟙 _) (U.ι ≫ Cc.str ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom Fq Fq Fq).toRingHom)) (by
    rw [Category.id_comp, Category.assoc, Category.assoc, epsMap, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp,
      show ((TrivSqZeroExt.fstHom Fq Fq Fq).toRingHom.comp (algebraMap Fq (DualNumber Fq))) =
        RingHom.id Fq from RingHom.ext fun x => by simp,
      CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])

variable (Cc) in
def zeroSecOver (U : Cc.C.Opens) : Over.mk U.ι ⟶ Over.mk (thickTo Cc U) :=
  Over.homMk (zeroSec Cc U) (by
    simp only [Over.mk_hom, thickTo, zeroSec]; rw [pullback.lift_fst_assoc]; simp)

variable (Cc) in
/-- restriction `V[ε] → U[ε]` for `V ≤ U` -/
def thickMap {U V : Cc.C.Opens} (h : V ≤ U) : Over.mk (thickTo Cc V) ⟶ Over.mk (thickTo Cc U) :=
  Over.homMk (pullback.map _ _ _ _ (Cc.C.homOfLE h) (𝟙 _) (𝟙 _) (by simp) (by simp))
    (by
      simp only [Over.mk_hom, thickTo]
      rw [pullback.lift_fst_assoc, Category.assoc, Scheme.homOfLE_ι])

/-- `Lie(𝒩)(U) = ker(𝒩(U[ε]) → 𝒩(U))` -/
def LieSec (U : Cc.C.Opens) : Type u :=
  {s : Over.mk (thickTo Cc U) ⟶ 𝒩.N // zeroSecOver Cc U ≫ s = 1}

/-- `C ∖ {x}` -/
def opCompl {x : Cc.C} (hx : IsClosed ({x} : Set Cc.C)) : Cc.C.Opens := ⟨{x}ᶜ, hx.isOpen_compl⟩

/-- Čech `H⁰` for the cover `C = (C ∖ x₀) ∪ (C ∖ x₁)` -/
def LieH0 (x₀ x₁ : closedPts Cc.C) : Type u :=
  {p : LieSec 𝒩 (opCompl x₀.2) × LieSec 𝒩 (opCompl x₁.2) //
    thickMap Cc (inf_le_left : opCompl x₀.2 ⊓ opCompl x₁.2 ≤ _) ≫ p.1.1 =
      thickMap Cc (inf_le_right : opCompl x₀.2 ⊓ opCompl x₁.2 ≤ _) ≫ p.2.1}

/-- Čech `H¹` for the same cover -/
def LieH1 (x₀ x₁ : closedPts Cc.C) : Type u :=
  Quot (fun c c' : LieSec 𝒩 (opCompl x₀.2 ⊓ opCompl x₁.2) =>
    ∃ (a : LieSec 𝒩 (opCompl x₀.2)) (b : LieSec 𝒩 (opCompl x₁.2)),
      c'.1 = c.1 * (thickMap Cc (inf_le_left : opCompl x₀.2 ⊓ opCompl x₁.2 ≤ _) ≫ a.1) *
        (thickMap Cc (inf_le_right : opCompl x₀.2 ⊓ opCompl x₁.2 ≤ _) ≫ b.1)⁻¹)

/-- `q^{χ(C, Lie 𝒩)} = #H⁰ / #H¹` -/
def qChiLie (x₀ x₁ : closedPts Cc.C) : ℝ :=
  (Nat.card (LieH0 𝒩 x₀ x₁) : ℝ) / (Nat.card (LieH1 𝒩 x₀ x₁) : ℝ)

end Lie

/-! ### The dual abelian variety: `A^∨(K) = Pic⁰(A)` -/

section Dual
variable (A : AbelianVariety K)

/-- `div f` (Weil divisor of a rational function on `A`) -/
def divisor (f : A.X.left.functionField) : A.X.left → ℤ := fun z => Scheme.ord f z

/-- principal Weil divisors -/
def principalDiv : AddSubgroup (A.X.left → ℤ) :=
  AddSubgroup.closure (Set.range fun f : {f : A.X.left.functionField // f ≠ 0} => divisor A f.1)

/-- the inversion `[-1]` of `A` on points -/
def invBase (z : A.X.left) : A.X.left := (GrpObj.inv : A.X ⟶ A.X).left.base z

/-- Weil divisors `D` with `D + [-1]^* D` principal -/
def pic0Set : Set (A.X.left → ℤ) :=
  {D | (Function.support D).Finite ∧ (∀ z, D z ≠ 0 → Order.coheight z = 1) ∧
    (D + fun z => D (invBase A z)) ∈ principalDiv A}

/-- the subgroup generated by `pic0Set` (it equals `pic0Set`) -/
def pic0Div : AddSubgroup (A.X.left → ℤ) := AddSubgroup.closure (pic0Set A)

/-- `A^∨(K) = Pic⁰(A)` -/
abbrev DualPts : Type u := pic0Div A ⧸ (principalDiv A).addSubgroupOf (pic0Div A)

/-! Weil heights -/

/-- `f(P) = c` for a rational function `f` regular at the `K`-point `P` -/
def IsValueAt (f : A.X.left.functionField) (P : Pts A (RingHom.id K)) (c : K) : Prop :=
  ∃ (U : A.X.left.Opens) (hU : ⊤ ≤ P.left ⁻¹ᵁ U) (hne : Nonempty U) (s : Γ(A.X.left, U)),
    (@Scheme.germToFunctionField A.X.left _ U hne).hom s = f ∧
    (Scheme.ΓSpecIso (.of K)).hom.hom ((P.left.appLE U ⊤ hU).hom s) = c

/-- `f` is regular at the point `y` -/
def IsRegularAt (f : A.X.left.functionField) (y : A.X.left) : Prop :=
  ∃ (U : A.X.left.Opens) (_ : y ∈ U) (hne : Nonempty U) (s : Γ(A.X.left, U)),
    (@Scheme.germToFunctionField A.X.left _ U hne).hom s = f

/-- a tuple `(g_0, …, g_n)` of rational functions on `A` (a candidate map `A → ℙⁿ`) -/
structure Tuple where
  n : ℕ
  g : Fin (n + 1) → A.X.left.functionField

variable {A} in
/-- `(g_0 : … : g_n)` is a morphism `A → ℙⁿ` (nonzero entries, defined at every point) -/
def Tuple.IsBpf (t : Tuple A) : Prop :=
  (∀ i, t.g i ≠ 0) ∧ ∀ y : A.X.left, ∃ k, ∀ i, IsRegularAt A (t.g i / t.g k) y

variable {A} in
/-- `φ_t^* O(1) = - min_i div(g_i)` -/
def Tuple.E (t : Tuple A) : A.X.left → ℤ :=
  fun z => - Finset.univ.inf' Finset.univ_nonempty (fun i => Scheme.ord (t.g i) z)

variable {A} in
open Classical in
/-- the point `φ_t(P) ∈ ℙⁿ(K)` in coordinates with some `c_k = 1` -/
def Tuple.coords (t : Tuple A) (P : Pts A (RingHom.id K)) : Fin (t.n + 1) → K :=
  Classical.epsilon (fun c => ∃ k, c k = 1 ∧ ∀ i, IsValueAt A (t.g i / t.g k) P (c i))

/-- the height on `ℙⁿ(K)`, `h(x) = Σ_v log q_v · max_i (- ord_v x_i)` -/
def naiveHeight {n : ℕ} (x : Fin (n + 1) → K) : ℝ :=
  ∑ᶠ v : Place K, Real.log v.card *
    ((WithZero.log (M := ℤ) (Finset.univ.sup fun i => v.1 (x i)) : ℤ) : ℝ)

/-- a pair of tuples, to write a divisor class as `E_{t₁} - E_{t₂}` -/
structure TuplePair where
  t₁ : Tuple A
  t₂ : Tuple A

instance : Nonempty (TuplePair A) := ⟨⟨⟨0, fun _ => 1⟩, ⟨0, fun _ => 1⟩⟩⟩

open Classical in
/-- Néron–Tate pairing `⟨P, [D]⟩ = ĥ_{O(D)}(P) = lim_n (h_{t₁}(nP) - h_{t₂}(nP))/n`
where `D ~ E_{t₁} - E_{t₂}` with `t₁, t₂` base-point free. -/
def ntPairing (P : PtsAdd A (RingHom.id K)) (Q : DualPts A) : ℝ :=
  let D : A.X.left → ℤ := (Quotient.out Q : pic0Div A)
  let b := Classical.epsilon (fun b : TuplePair A =>
    b.t₁.IsBpf ∧ b.t₂.IsBpf ∧ D - (b.t₁.E - b.t₂.E) ∈ principalDiv A)
  Filter.limUnder Filter.atTop (fun n : ℕ =>
    (naiveHeight (b.t₁.coords (Additive.toMul (n • P))) -
      naiveHeight (b.t₂.coords (Additive.toMul (n • P)))) / n)

/-- `b` maps to a `ℤ`-basis of `G/G_tors` -/
def IsBasisModTors {G : Type*} [AddCommGroup G] {r : ℕ} (b : Fin r → G) : Prop :=
  (∀ c : Fin r → ℤ, ∑ i, c i • b i ∈ AddCommGroup.torsion G → c = 0) ∧
    ∀ x : G, ∃ c : Fin r → ℤ, x - ∑ i, c i • b i ∈ AddCommGroup.torsion G

/-- `|det ⟨P_i, Q_j⟩|` -/
def regulator {r : ℕ} (Pb : Fin r → PtsAdd A (RingHom.id K)) (Qb : Fin r → DualPts A) : ℝ :=
  |(Matrix.of fun i j => ntPairing A (Pb i) (Qb j)).det|

/-- `r = rank_ℤ A(K)` -/
def rankAK : ℕ := Module.finrank ℤ (PtsAdd A (RingHom.id K))

end Dual

/-! ### Rational continuation, order and leading coefficient at `s = 1` -/

/-- `s ↦ P(q^{-s}) / Q(q^{-s})` -/
def ratFn (q : ℕ) (P Q : Polynomial ℂ) (s : ℂ) : ℂ :=
  P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))

/-- `L(s) = P(q^{-s})/Q(q^{-s})` on the half plane of convergence `Re s > 3/2` -/
def IsRatContinuation (L : ℂ → ℂ) (q : ℕ) (P Q : Polynomial ℂ) : Prop :=
  Q ≠ 0 ∧ ∀ s : ℂ, 3 / 2 < s.re → Q.eval ((q : ℂ) ^ (-s)) ≠ 0 ∧ L s = ratFn q P Q s

open Filter Topology

/-! ### The three claims -/

/-- (rank) `ord_{s=1} L(A, s) = rank_ℤ A(K)`. -/
theorem reading_ffbsd_rank (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (c : ∀ v : Place K, LocalChoice v) :
    ∃ P Q : Polynomial ℂ, IsRatContinuation (Lfun ℓ A c) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ratFn (Nat.card Fq) P Q) 1 = ((rankAK A : ℕ) : ℤ) := sorry

/-- (Sha) `Ш(A/K)` is finite. -/
theorem reading_ffbsd_sha (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) :
    Finite (Sha A) := sorry

/-- (leading term) `lim_{s→1} L(A,s)/(s-1)^r = #Ш · Reg · τ · q^{χ(C, Lie 𝒩)} /
(#A(K)_tors · #A^∨(K)_tors)`. -/
theorem reading_ffbsd_leading (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (c : ∀ v : Place K, LocalChoice v)
    (Cc : SmoothCurve Fq K) (𝒩 : NeronModel Cc A)
    (x₀ x₁ : closedPts Cc.C) (hx : x₀.1 ≠ x₁.1)
    (Pb : Fin (rankAK A) → PtsAdd A (RingHom.id K)) (Qb : Fin (rankAK A) → DualPts A)
    (hPb : IsBasisModTors Pb) (hQb : IsBasisModTors Qb) :
    ∃ P Q : Polynomial ℂ, IsRatContinuation (Lfun ℓ A c) (Nat.card Fq) P Q ∧
      Tendsto (fun s => ratFn (Nat.card Fq) P Q s / (s - 1) ^ rankAK A) (𝓝[≠] 1)
        (𝓝 (((Nat.card (Sha A) : ℝ) * regulator A Pb Qb * (tau 𝒩 : ℝ) * qChiLie 𝒩 x₀ x₁ /
          ((Nat.card (AddCommGroup.torsion (PtsAdd A (RingHom.id K))) : ℝ) *
            (Nat.card (AddCommGroup.torsion (DualPts A)) : ℝ)) : ℝ) : ℂ)) := sorry

end ReaderFFBSDA

/-!
## Justification of the choices (reader A)

**Global function field.**  `K` is quantified together with a finite field `Fq`, `[FunctionField Fq K]`
(`K` finite over `𝔽_q(t)`, i.e. finitely generated of transcendence degree 1 over `𝔽_q`) and
`hconst`: `Fq` is algebraically closed in `K`, so `Fq` *is* the constant field and `q = Nat.card Fq`.
Every global function field arises this way (choose any transcendental `t`), and nothing in the
statements depends on `t`.  `p = ringChar K`.
*Places* `Place K` = surjective valuations `K → ℤᵐ⁰`.  On a function field over a finite field every
nontrivial valuation is trivial on `𝔽_q` (constants are roots of unity) and discrete of rank one; the
surjective representative of each class is unique (`v(π) = ofAdd (-1)`), so `Place K` is in bijection
with the places (= closed points of `C`).  `k(v)` = residue field of `v.valuationSubring`,
`q_v = Nat.card k(v)` (finite, `= q^{deg v}`), `K_v = v.Completion` (Mathlib's completion of
`WithVal v`, with its extended valuation `Valued.v`).  `K^sep = SeparableClosure K`,
`G_K = Gal(K^sep/K)` with Mathlib's Krull topology; same for `K_v`.
*Curve* `SmoothCurve Fq K`: an integral scheme, proper and smooth over `Spec 𝔽_q`, with an
isomorphism `𝔽_q(C) ≅ K` compatible with `𝔽_q`.  Such `C` is a regular proper curve with function field
`K` (dimension = trdeg = 1, geometrically connected by `hconst`), hence unique up to unique isomorphism;
statements quantify over all of them.  `C` is only used for the Néron model, `τ` and `χ(C, Lie)`;
the L-function and Ш use `Place K` directly.

**Abelian variety.** `AbelianVariety K`: `X : Over (Spec K)`, a `GrpObj` for Mathlib's cartesian
monoidal structure (fibre products over `Spec K`), `IsProper` (includes separated and finite type),
`GeometricallyIntegral`.  The extra instance fields `IsIntegral`, `IsLocallyNoetherian` follow from the
others (they only make `Scheme.ord` available), so they do not shrink the class.  Commutativity is
Mathlib's theorem `isCommMonObj_of_isProper_of_geometricallyIntegral`.  `A(L)` = morphisms over
`Spec K` from `Spec L`, with the group law of `Hom(-, A)`; `A(K) = Pts A (RingHom.id K)`.
*Dual.* `A^∨(K) = Pic⁰_{A/K}(K)`.  Since `A(K) ≠ ∅`, `Pic_{A/K}(K) = Pic(A)`; `A` is regular, so
`Pic(A) = Cl(A)` (Weil divisors modulo principal divisors, `Scheme.ord` at codimension-one points).
A class `L` lies in `Pic⁰` iff `[-1]^*L ⊗ L` is trivial: `[-1]^*` is `-1` on `Pic⁰` and the identity on
the torsion-free `NS(A_{K̄})` (and `Pic(A) → Pic(A_{K̄})` is injective, `Pic_{A/K}` being a scheme).
So `DualPts A` = {Weil divisors `D` with `D + [-1]^*D` principal} / principal; `[-1]^*D = D ∘ [-1]`
because `[-1]` is an involutive automorphism.  This is a definition, not an axiomatization; the group
`A^∨(K)` is what the claim uses (torsion and the height pairing).

**L-function.** `T_ℓ A := Hom_ℤ(ℚ_ℓ/ℤ_ℓ, A(K^sep))` (`= lim A[ℓⁿ]`), a `ℤ_ℓ`-module by precomposition
(Mathlib's `DomMulAct` module); `H¹(A_{K̄}, ℚ_ℓ) := Hom_{ℤ_ℓ}(T_ℓ A, ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓ A, ℚ_ℓ)`, with
`σ·f = f ∘ T_ℓ(σ⁻¹)` (contragredient).  `K^sep` vs `K̄`: for `ℓ ≠ p` the `ℓ`-power torsion is étale,
`A(K^sep)[ℓⁿ] = A(K̄)[ℓⁿ]`, and `Gal(K̄/K) = Gal(K^sep/K)`.  At `v` a `LocalChoice` is an embedding
`ι : K^sep → K_v^sep` over `K` and an element `Fr_v` of `G_K` which, through `ι`, is the restriction of a
`τ ∈ Gal(K_v^sep/K_v)` inducing `x ↦ x^{1/q_v}` on the residue field of `K_v^sep` (valuation ring =
integral closure of `O_v`, maximal ideal = non-units).  `I_v` = restrictions of the `τ` acting trivially
on that residue field.  `L_v(T) = det(1 - Fr_v T | H¹^{I_v}) = (charpoly (Fr_v|H¹^{I_v})).reverse`,
carried to `ℤ[T]` (it has integer coefficients independent of `ℓ`), then to `ℂ`;
`L(A, s) = ∏'_v L_v(q_v^{-s})^{-1}` (`tprod`, absolutely convergent for `Re s > 3/2`).  The analytic
object at `s = 1` is the rational continuation: `∃ P Q ∈ ℂ[X], Q ≠ 0`, `L(s) = P(q^{-s})/Q(q^{-s})` for
`Re s > 3/2` (Grothendieck; part of the claim, true).  The rational function `P/Q` is unique (two such
agree on `0 < |u| < q^{-3/2}`), so `ord_{s=1}` is `meromorphicOrderAt` of `s ↦ P(q^{-s})/Q(q^{-s})` at `1`
(a function of `s`; `⊤` for the zero function, never equal to a natural number), and the leading
coefficient is the limit `Tendsto (ratFn/(s-1)^r) (𝓝[≠] 1) (𝓝 RHS)`; no `lim`-junk is involved.

**Ш.** `H¹(F, A)` = continuous (= locally constant, `A(F^sep)` discrete) 1-cocycles
`f(στ) = f(σ) + σ f(τ)` modulo coboundaries `σm - m`; separable closures are used (with `K̄` the
`Gal`-invariants of `A(K̄)` would not be `A(K)` in characteristic `p`).  A cocycle is locally trivial at
`v` if for some `m ∈ A(K_v^sep)` and every `τ ∈ Gal(K_v^sep/K_v)` with restriction `σ` (through `ι`),
`ι_* f(σ) = τm - m`: this is exactly the vanishing of the restriction `H¹(K, A) → H¹(K_v, A)`; it is
required for every place and every embedding `ι` (independent of `ι` up to conjugation).
`Sha A` = locally trivial cocycles modulo global coboundaries (a `Quot` by an equivalence relation).
It is inhabited (instance above), so `Finite (Sha A)` is not vacuous.

**Néron model, `c_v`, Lie.** `NeronModel Cc A`: `N → C` smooth, separated, quasi-compact and locally of
finite type, a group object over `C`, a pullback square `A → N` over `Spec K → C` compatible with the
group laws (on all `T`-points), and the Néron mapping property for every smooth `Y → C` (with
`Y_K` any pullback).  This pins `(N, j)` up to unique isomorphism, and the group law too (it is the
unique extension of that of `A`, by the mapping property applied to `N ×_C N`).  It exists (BLR).
`c_x` = number of connected components of the fibre `N_x` (= the subspace `N.hom⁻¹{x}`) containing
the image of a `k(x)`-rational point.  By Lang's theorem (`k(x)` finite) this is `#Φ_x(k(x))`:
a component with a rational point is a translate of `N_x^0`, hence geometrically connected, i.e. a
rational point of `Φ_x`; conversely a rational point of `Φ_x` is an `N_x^0`-torsor, which has a rational
point.  `τ = ∏ᶠ_x c_x` over closed points.
`Lie 𝒩(U) = ker(𝒩(U[ε]) → 𝒩(U))` with `U[ε] = U ×_{𝔽_q} 𝔽_q[ε]` (sections of `Lie 𝒩 =
(e^*Ω¹)^∨` over `U`; the group law of `𝒩` gives the module addition).  `q^{χ(C, Lie 𝒩)}` is
`#H⁰/#H¹` (both are finite `𝔽_q`-spaces) with Čech cohomology for the cover by the two affine opens
`C ∖ x₀`, `C ∖ x₁` (`x₀ ≠ x₁` closed points; Čech for an affine cover of a separated scheme computes
coherent cohomology); `H¹` is a quotient by `c ~ c·(a|)·(b|)⁻¹`, already an equivalence relation.
This avoids `ω_A`, `H(A)` and `g`: `q^{χ(C, Lie 𝒩)} = 1/(H(A) q^{d(g-1)})` is the brief's Riemann–Roch.

**Height and regulator.** For `t = (g_0, …, g_n)` with all `g_i ≠ 0` and, at every point, some `k` with
all `g_i/g_k` regular, `φ_t = (g_0 : … : g_n) : A → ℙⁿ` is a morphism and `φ_t^* O(1) = O(E_t)`,
`E_t = -min_i div g_i`.  `h_t(P) = h(φ_t P)`, `h(x) = Σ_v log q_v · max_i(-ord_v x_i)` (the absolute
height on `ℙⁿ(K)`, well defined by the product formula; `log q_v = deg v · log q`, so heights lie in
`ℚ · log q`).  For `ξ = [D] ∈ Pic⁰(A)` written `D ~ E_{t₁} - E_{t₂}` (possible: every class is a
difference of very ample ones), `h_{t₁} - h_{t₂} = ĥ_D + O(1)` and `ĥ_D` is linear on `A(K)`, so
`⟨P, ξ⟩ := lim_n (h_{t₁}(nP) - h_{t₂}(nP))/n = ĥ_{L_ξ}(P)`, the Néron–Tate pairing for the Poincaré
bundle (`P|_{A × ξ} ≅ L_ξ`).  The choices (`Quotient.out`, `epsilon` of `t₁, t₂`, `limUnder`) are
independent mathematically.  `Reg = |det ⟨P_i, Q_j⟩|` for families that are `ℤ`-bases modulo torsion;
both bases are quantified in the leading theorem (they exist: `A(K)`, `A^∨(K)` are finitely generated
of the same rank `r`; `|det|` does not depend on them).  The `log q` convention is the brief's first
formula (`Reg` with logarithms, limit of `L(s)/(s-1)^r`).

**Quantifiers.** All three theorems: every `Fq`, `K` as above, every abelian variety `A`; rank and
leading term additionally every prime `ℓ ≠ p` and every family of local choices `c v` (embeddings and
Frobenius elements; `L` is independent of them and of `ℓ`); leading term additionally every model `C`,
every Néron model, every pair of distinct closed points, every pair of bases.  All these types are
nonempty (embeddings exist since `K_v^sep` is separably closed; geometric Frobenii exist since
`D_v → Gal(k̄_v/k_v)` is onto; `C`, `𝒩` exist; `C` has infinitely many closed points; bases exist), so
no claim is vacuous.

**Junk values.** `localPolyQl = 1` if `H¹^{I_v}` were not `Fr_v`-stable or not finite dimensional (it
always is: `I_v ⊴ D_v`, `dim ≤ 2d`); `localPolyZ = 1` if not integral (it always is); `tprod = 1` if not
multipliable (it is, for `Re s > 3/2`, and only that half plane is used); `Nat.card = 0` for infinite
`Ш`, `H¹`, fibre components or residue fields (all finite, and an infinite `Ш` would make the leading
claim assert a zero limit, i.e. it would be false, not trivially true); `finrank = 0` for a
non-finitely-generated `A(K)` (Lang–Néron: f.g.); `finprod = 1` for infinite support (`c_x = 1` for
almost all `x`); division by `0` in `qChiLie` only if `#H¹ = 0`, impossible as `H¹` is inhabited by
the class of `1`; `ℓ = p` is excluded by `hℓ`.  No pinned structure is satisfiable by every object (each
is pinned up to isomorphism) and none is unsatisfiable for an actual abelian variety.
-/
