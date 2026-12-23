import Mathlib

open CategoryTheory AlgebraicGeometry Limits

universe u

noncomputable section

namespace ReaderFFBSDA

open scoped MonObj



/-- places: normalized discrete valuations -/
def Place (K : Type u) [Field K] : Type u :=
  {v : Valuation K (WithZero (Multiplicative ℤ)) // Function.Surjective v}

variable {K : Type u} [Field K]

abbrev Place.resField (v : Place K) : Type u :=
  IsLocalRing.ResidueField v.1.valuationSubring

def Place.card (v : Place K) : ℕ := Nat.card v.resField

abbrev Place.Kv (v : Place K) : Type u := v.1.Completion

def Place.toKv (v : Place K) : K →+* v.Kv :=
  (UniformSpace.Completion.coeRingHom).comp (WithVal.equiv v.1).symm.toRingHom

abbrev Place.Kvs (v : Place K) : Type u := SeparableClosure v.Kv

def Place.toKvs (v : Place K) : K →+* v.Kvs :=
  (algebraMap v.Kv v.Kvs).comp v.toKv

abbrev Place.Galv (v : Place K) : Type u := v.Kvs ≃ₐ[v.Kv] v.Kvs

/-- valuation ring of K_v^sep: integral closure of O_v -/
def Place.IsIntegralKvs (v : Place K) (x : v.Kvs) : Prop :=
  ∃ P : Polynomial v.Kv, P.Monic ∧ (∀ i, Valued.v (P.coeff i) ≤ 1) ∧ Polynomial.aeval x P = 0

def Place.IsMaxKvs (v : Place K) (x : v.Kvs) : Prop :=
  v.IsIntegralKvs x ∧ (x = 0 ∨ ¬ v.IsIntegralKvs x⁻¹)

abbrev Ks (K : Type u) [Field K] : Type u := SeparableClosure K
abbrev GalK (K : Type u) [Field K] : Type u := Ks K ≃ₐ[K] Ks K

structure LocalEmb (v : Place K) where
  emb : Ks K →+* v.Kvs
  hemb : emb.comp (algebraMap K (Ks K)) = v.toKvs

def LocalEmb.Over {v : Place K} (e : LocalEmb v) (σ : GalK K) (τ : v.Galv) : Prop :=
  ∀ x : Ks K, e.emb (σ x) = τ (e.emb x)

def IsInertiaLoc (v : Place K) (τ : v.Galv) : Prop :=
  ∀ x : v.Kvs, v.IsIntegralKvs x → v.IsMaxKvs (τ x - x)

def IsGeomFrobLoc (v : Place K) (τ : v.Galv) : Prop :=
  ∀ x : v.Kvs, v.IsIntegralKvs x → v.IsMaxKvs ((τ x) ^ v.card - x)

def inertia {v : Place K} (e : LocalEmb v) : Set (GalK K) :=
  {σ | ∃ τ : v.Galv, e.Over σ τ ∧ IsInertiaLoc v τ}

structure LocalChoice (v : Place K) extends LocalEmb v where
  frob : GalK K
  hfrob : ∃ τ : v.Galv, toLocalEmb.Over frob τ ∧ IsGeomFrobLoc v τ

/-! abelian varieties -/

structure AbelianVariety (K : Type u) [Field K] where
  X : Over (Spec (.of K))
  [grp : GrpObj X]
  [proper : IsProper X.hom]
  [geomInt : GeometricallyIntegral X.hom]
  [integral : IsIntegral X.left]
  [noeth : IsLocallyNoetherian X.left]

attribute [instance] AbelianVariety.grp AbelianVariety.proper AbelianVariety.geomInt
  AbelianVariety.integral AbelianVariety.noeth

instance (A : AbelianVariety K) : IsCommMonObj A.X :=
  isCommMonObj_of_isProper_of_geometricallyIntegral A.X

def ptsObj {L : Type u} [CommRing L] (φ : K →+* L) : Over (Spec (.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom φ))

abbrev Pts (A : AbelianVariety K) {L : Type u} [CommRing L] (φ : K →+* L) : Type u :=
  ptsObj φ ⟶ A.X

abbrev PtsAdd (A : AbelianVariety K) {L : Type u} [CommRing L] (φ : K →+* L) : Type u :=
  Additive (Pts A φ)

def ptsMap {L L' : Type u} [CommRing L] [CommRing L'] (φ : K →+* L) (ψ : K →+* L')
    (h : L →+* L') (hh : h.comp φ = ψ) : ptsObj ψ ⟶ ptsObj φ :=
  Over.homMk (Spec.map (CommRingCat.ofHom h)) (by
    simp only [ptsObj, Over.mk_hom, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hh])

def push (A : AbelianVariety K) {L L' : Type u} [CommRing L] [CommRing L'] (φ : K →+* L)
    (ψ : K →+* L') (h : L →+* L') (hh : h.comp φ = ψ) : PtsAdd A φ →+ PtsAdd A ψ where
  toFun P := Additive.ofMul (ptsMap φ ψ h hh ≫ (Additive.toMul P : Pts A φ))
  map_zero' := congrArg Additive.ofMul (MonObj.comp_one _)
  map_add' _ _ := congrArg Additive.ofMul (MonObj.comp_mul _ _ _)

example (A : AbelianVariety K) {L : Type u} [CommRing L] (φ : K →+* L) : AddCommGroup (PtsAdd A φ) :=
  inferInstance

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

abbrev MKs : Type u := PtsAdd A (algebraMap K (Ks K))

def galLoc (v : Place K) (τ : v.Galv) : PtsAdd A v.toKvs →+ PtsAdd A v.toKvs :=
  push A _ _ τ.toRingHom (RingHom.ext fun x => by simp [Place.toKvs])

def locPush {v : Place K} (e : LocalEmb v) : MKs A →+ PtsAdd A v.toKvs :=
  push A _ _ e.emb e.hemb

structure Cocycle where
  f : GalK K → MKs A
  cont : IsLocallyConstant f
  cocycle : ∀ σ τ : GalK K, f (σ * τ) = f σ + galPts A σ (f τ)

def Cocycle.LocTriv {A : AbelianVariety K} (z : Cocycle A) : Prop :=
  ∀ (v : Place K) (e : LocalEmb v), ∃ m : PtsAdd A v.toKvs,
    ∀ (τ : v.Galv) (σ : GalK K), e.Over σ τ → locPush A e (z.f σ) = galLoc A v τ m - m

def Sha : Type u :=
  Quot (fun z w : {z : Cocycle A // z.LocTriv} =>
    ∃ m : MKs A, ∀ σ : GalK K, z.1.f σ - w.1.f σ = galPts A σ m - m)

end Sha

/-! ### The curve `C` -/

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

def closedPts (X : Scheme.{u}) : Type u := {x : X // IsClosed ({x} : Set X)}

/-- `c_x = #Φ_x(k(x))`, counted as the connected components of the fibre `𝒩_x` that carry a
`k(x)`-rational point -/
def tamagawa (x : Cc.C) : ℕ :=
  Nat.card {Z : _root_.ConnectedComponents (𝒩.N.hom.base ⁻¹' {x}) //
    ∃ (s : Spec (Cc.C.residueField x) ⟶ 𝒩.N.left) (_ : s ≫ 𝒩.N.hom = Cc.C.fromSpecResidueField x)
      (y : 𝒩.N.hom.base ⁻¹' {x}),
      (y : 𝒩.N.left) = s.base (IsLocalRing.closedPoint (Cc.C.residueField x)) ∧
        _root_.ConnectedComponents.mk y = Z}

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
def thickMap {U V : Cc.C.Opens} (h : V ≤ U) : Over.mk (thickTo Cc V) ⟶ Over.mk (thickTo Cc U) :=
  Over.homMk (pullback.map _ _ _ _ (Cc.C.homOfLE h) (𝟙 _) (𝟙 _) (by simp) (by simp))
    (by
      simp only [Over.mk_hom, thickTo]
      rw [pullback.lift_fst_assoc, Category.assoc, Scheme.homOfLE_ι])

/-- `Lie(𝒩)(U) = ker(𝒩(U[ε]) → 𝒩(U))` -/
def LieSec (U : Cc.C.Opens) : Type u :=
  {s : Over.mk (thickTo Cc U) ⟶ 𝒩.N // zeroSecOver Cc U ≫ s = 1}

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

def pic0Div : AddSubgroup (A.X.left → ℤ) := AddSubgroup.closure (pic0Set A)

/-- `A^∨(K) = Pic⁰(A)` -/
abbrev DualPts : Type u := pic0Div A ⧸ (principalDiv A).addSubgroupOf (pic0Div A)

/-! Weil heights -/

/-- `f(P) = c` for a rational function `f` regular at the `K`-point `P` -/
def IsValueAt (f : A.X.left.functionField) (P : Pts A (RingHom.id K)) (c : K) : Prop :=
  ∃ (U : A.X.left.Opens) (hU : ⊤ ≤ P.left ⁻¹ᵁ U) (hne : Nonempty U) (s : Γ(A.X.left, U)),
    (@Scheme.germToFunctionField A.X.left _ U hne).hom s = f ∧
    (Scheme.ΓSpecIso (.of K)).hom.hom ((P.left.appLE U ⊤ hU).hom s) = c

def IsRegularAt (f : A.X.left.functionField) (y : A.X.left) : Prop :=
  ∃ (U : A.X.left.Opens) (_ : y ∈ U) (hne : Nonempty U) (s : Γ(A.X.left, U)),
    (@Scheme.germToFunctionField A.X.left _ U hne).hom s = f

structure Tuple where
  n : ℕ
  g : Fin (n + 1) → A.X.left.functionField

variable {A} in
def Tuple.IsBpf (t : Tuple A) : Prop :=
  (∀ i, t.g i ≠ 0) ∧ ∀ y : A.X.left, ∃ k, ∀ i, IsRegularAt A (t.g i / t.g k) y

variable {A} in
/-- `φ_t^* O(1) = - min_i div(g_i)` -/
def Tuple.E (t : Tuple A) : A.X.left → ℤ :=
  fun z => - Finset.univ.inf' Finset.univ_nonempty (fun i => Scheme.ord (t.g i) z)

variable {A} in
open Classical in
def Tuple.coords (t : Tuple A) (P : Pts A (RingHom.id K)) : Fin (t.n + 1) → K :=
  Classical.epsilon (fun c => ∃ k, c k = 1 ∧ ∀ i, IsValueAt A (t.g i / t.g k) P (c i))

/-- the height on `ℙⁿ(K)`, `h(x) = Σ_v log q_v · max_i (- ord_v x_i)` -/
def naiveHeight {n : ℕ} (x : Fin (n + 1) → K) : ℝ :=
  ∑ᶠ v : Place K, Real.log v.card *
    ((WithZero.log (M := ℤ) (Finset.univ.sup fun i => v.1 (x i)) : ℤ) : ℝ)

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

def IsBasisModTors {G : Type*} [AddCommGroup G] {r : ℕ} (b : Fin r → G) : Prop :=
  (∀ c : Fin r → ℤ, ∑ i, c i • b i ∈ AddCommGroup.torsion G → c = 0) ∧
    ∀ x : G, ∃ c : Fin r → ℤ, x - ∑ i, c i • b i ∈ AddCommGroup.torsion G

def regulator {r : ℕ} (Pb : Fin r → PtsAdd A (RingHom.id K)) (Qb : Fin r → DualPts A) : ℝ :=
  |(Matrix.of fun i j => ntPairing A (Pb i) (Qb j)).det|

def rankAK : ℕ := Module.finrank ℤ (PtsAdd A (RingHom.id K))

end Dual

/-! ### Rational continuation, order and leading coefficient at `s = 1` -/

def ratFn (q : ℕ) (P Q : Polynomial ℂ) (s : ℂ) : ℂ :=
  P.eval ((q : ℂ) ^ (-s)) / Q.eval ((q : ℂ) ^ (-s))

def IsRatContinuation (L : ℂ → ℂ) (q : ℕ) (P Q : Polynomial ℂ) : Prop :=
  Q ≠ 0 ∧ ∀ s : ℂ, 3 / 2 < s.re → Q.eval ((q : ℂ) ^ (-s)) ≠ 0 ∧ L s = ratFn q P Q s

open Filter Topology

theorem reading_ffbsd_rank (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (c : ∀ v : Place K, LocalChoice v) :
    ∃ P Q : Polynomial ℂ, IsRatContinuation (Lfun ℓ A c) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ratFn (Nat.card Fq) P Q) 1 = ((rankAK A : ℕ) : ℤ) := sorry

theorem reading_ffbsd_sha (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : AbelianVariety K) :
    Finite (Sha A) := sorry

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
