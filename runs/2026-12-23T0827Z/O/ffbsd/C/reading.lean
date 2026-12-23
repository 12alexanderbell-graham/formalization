import Mathlib

/-!
# Reader C (Haiku): FunctionFieldBSD, the full Birch–Swinnerton-Dyer conjecture for
abelian varieties over global function fields

Pinned reading of the brief. Every definition below is written from the brief's standard
definitions; Mathlib's general notions are used where they exist. Where Mathlib has no
object (Néron models, the dual abelian variety, the Néron–Tate pairing, the curve C's
genus and degrees of line bundles, the ℓ-adic Tate module's ℤ_ℓ-structure), the object is
an explicit structure with axioms, or an opaque predicate standing for a property that
pins it. Each such point is flagged "PINNED BY" or "OPAQUE" in the comments.

The three claims are `reading_ffbsd_rank`, `reading_ffbsd_sha`, `reading_ffbsd_leading`.
Only these three carry `sorry`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial Filter Topology

noncomputable section

namespace ReaderFFBSDC

/-! ## §1. Global function fields, constant field, places, completions -/

section Fields

variable (p : ℕ) [Fact p.Prime]

/-- A global function field K of characteristic p is a field with `CharP K p`, an algebra
structure over 𝔽_p and over the rational function field 𝔽_p(x), finite over 𝔽_p(x)
(`FiniteDimensional (RatFunc (ZMod p)) K`). These are the hypotheses carried by the
quantifiers in the claims; the constant field is the algebraic closure of 𝔽_p in K. -/
def constField (K : Type) [Field K] [Algebra (ZMod p) K] : IntermediateField (ZMod p) K :=
  algebraicClosure (ZMod p) K

variable (K : Type) [Field K] [Algebra (ZMod p) K]

/-- q = #𝔽_q, the size of the constant field of K. -/
def qConst : ℕ := Nat.card (constField p K)

/-- A place of K: a discrete valuation ring O ⊆ K with fraction field K.
PINNED BY: a place of a function field is a nontrivial valuation trivial on the constant field;
for a discrete valuation with value group ℤ, trivial-on-𝔽_q is automatic (F_q^× is finite, so
v(c)=0 for c∈F_q^×, and then v(c)=0 for c∈F_q by additivity on ℤ), and the valuation ring of a
discrete valuation is a DVR with fraction field K; conversely a DVR O with fraction field K is
integrally closed and contains 𝔽_q. These DVRs are the local rings of the closed points of the
smooth projective model C of K, i.e. exactly the places. -/
def Place : Type := {O : Subring K // IsDiscreteValuationRing O ∧ IsFractionRing O K}

variable {K}

instance (v : Place K) : IsDiscreteValuationRing v.1 := v.2.1
instance (v : Place K) : IsFractionRing v.1 K := v.2.2

/-- The residue field k(v). -/
abbrev resField (v : Place K) : Type := IsLocalRing.ResidueField v.1

/-- q_v = #k(v) = q^{deg v}. -/
def qv (v : Place K) : ℕ := Nat.card (resField v)

/-- The height-one prime of the DVR of v: its maximal ideal. -/
def hs (v : Place K) : IsDedekindDomain.HeightOneSpectrum v.1 :=
  { asIdeal := IsLocalRing.maximalIdeal v.1
    isPrime := (IsLocalRing.maximalIdeal.isMaximal v.1).isPrime
    ne_bot := IsDiscreteValuationRing.not_a_field' }

/-- The completion K_v of K at v (Mathlib's adic completion). -/
abbrev compl (v : Place K) : Type := IsDedekindDomain.HeightOneSpectrum.adicCompletion K (hs v)

/-- Local data at v. An embedding ι : K̄ → K̄_v over K (the brief's "choose an embedding"), and a
valuation w on K̄_v extending the valuation of K_v. Its value group is ℚ (divisible hull of ℤ), so
the codomain is ℚᵐ⁰; the extension is pinned by its restriction to K_v: the integers and the maximal
ideal of w meet K_v in those of v. PINNED BY: K_v is complete, so the extension of the absolute
value to the algebraic closure K̄_v is unique, hence so is its valuation ring; the claims quantify
over all such (ι, w), so the choice cannot matter by the uniqueness just stated. -/
structure LocalData (v : Place K) where
  ι : AlgebraicClosure K →ₐ[K] AlgebraicClosure (compl v)
  w : Valuation (AlgebraicClosure (compl v)) (WithZero (Multiplicative ℚ))
  w_le : {x : compl v | w (algebraMap (compl v) (AlgebraicClosure (compl v)) x) ≤ 1} =
    {x : compl v | Valued.v x ≤ 1}
  w_lt : {x : compl v | w (algebraMap (compl v) (AlgebraicClosure (compl v)) x) < 1} =
    {x : compl v | Valued.v x < 1}

end Fields

/-! ## §2. Abelian varieties, their points, and the Galois action -/

section AV

/-- An abelian variety over K: a geometrically integral, proper K-scheme X with a
commutative group-object structure over K (Mathlib's `GrpObj`, `IsCommMonObj` in the
cartesian monoidal category `Over (Spec K)`). Smoothness is automatic (a geometrically
reduced group scheme of finite type is smooth). -/
structure AbVar (K : Type) [Field K] where
  X : Scheme
  f : X ⟶ Spec (CommRingCat.of K)
  isProper : IsProper f
  geomIntegral : GeometricallyIntegral f
  grp : GrpObj (Over.mk f)
  comm : IsCommMonObj (Over.mk f)

attribute [instance] AbVar.grp AbVar.comm

variable {K : Type} [Field K]

/-- The dimension d of A. -/
def dimAV (A : AbVar K) : ℕ := ((Option.getD (topologicalKrullDim A.X) 0 : ℕ∞)).toNat

/-- The L-valued points A(L) = Hom_{K}(Spec L, A) as a `Hom` set of `Over (Spec K)`.
Its CommGroup structure is Mathlib's `CategoryTheory.Hom.commGroup` from the commutative
group object structure: this is the group law of A(L). -/
abbrev Pts (A : AbVar K) (L : Type) [Field L] [Algebra K L] : Type :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K L))) ⟶ Over.mk A.f

instance (A : AbVar K) (L : Type) [Field L] [Algebra K L] : CommGroup (Pts A L) :=
  CategoryTheory.Hom.commGroup

/-- Functoriality of points along K-algebra homomorphisms φ : L → L'. Points are
contravariant in the scheme Spec L, so `x ↦ Spec(φ) ≫ x`. For φ the Galois action this is
σ·x = x ∘ Spec(σ), a left action. -/
def ptsMap (A : AbVar K) {L L' : Type} [Field L] [Field L'] [Algebra K L] [Algebra K L']
    (φ : L →ₐ[K] L') (x : Pts A L) : Pts A L' :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ x.left) (by
    rw [Category.assoc, Over.w x]
    show Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap K L)) =
      Spec.map (CommRingCat.ofHom (algebraMap K L'))
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact φ.commutes a)

end AV


/-! ## §3. Galois group, decomposition, inertia, Frobenius -/

section Galois

variable {K : Type} [Field K]

/-- An element of G_K = Aut(K̄/K) (Mathlib's `Field.absoluteGaloisGroup`, Krull topology) as
an automorphism of K̄. -/
def gal (σ : Field.absoluteGaloisGroup K) : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

variable {v : Place K}

/-- The decomposition group D_v ⊆ G_K for the embedding ι of L: σ ∈ D_v iff ι∘σ = τ∘ι for some
automorphism τ of K̄_v over K_v. -/
def decompGroup (L : LocalData v) : Set (Field.absoluteGaloisGroup K) :=
  {σ | ∃ τ : AlgebraicClosure (compl v) ≃ₐ[compl v] AlgebraicClosure (compl v),
    ∀ x, L.ι (gal σ x) = τ (L.ι x)}

/-- The inertia subgroup I_v ⊆ D_v: the σ whose τ acts trivially on the residue field of K̄_v,
i.e. w(τx − x) < 1 for every integral x (w x ≤ 1). -/
def inertiaGroup (L : LocalData v) : Set (Field.absoluteGaloisGroup K) :=
  {σ | ∃ τ : AlgebraicClosure (compl v) ≃ₐ[compl v] AlgebraicClosure (compl v),
    (∀ x, L.ι (gal σ x) = τ (L.ι x)) ∧ ∀ x, L.w x ≤ 1 → L.w (τ x - x) < 1}

/-- The geometric Frobenius elements at v: σ ∈ D_v whose τ induces x̄ ↦ x̄^{1/q_v} on the residue
field of K̄_v, i.e. w(τ(x)^{q_v} − x) < 1 for integral x. Any such σ is a Fr_v (well defined
modulo I_v). -/
def frobSet (L : LocalData v) : Set (Field.absoluteGaloisGroup K) :=
  {σ | ∃ τ : AlgebraicClosure (compl v) ≃ₐ[compl v] AlgebraicClosure (compl v),
    (∀ x, L.ι (gal σ x) = τ (L.ι x)) ∧ ∀ x, L.w x ≤ 1 → L.w (τ x ^ qv v - x) < 1}

/-- The Galois action on K̄-points: σ·x = x ∘ Spec(σ) (a left action). -/
def galPts (A : AbVar K) (σ : Field.absoluteGaloisGroup K) (x : Pts A (AlgebraicClosure K)) :
    Pts A (AlgebraicClosure K) :=
  ptsMap A (gal σ).toAlgHom x

end Galois

/-! ## §4. Continuous H¹, the Tate–Shafarevich group Ш -/

section Cohomology

variable {K : Type} [Field K]

/-- Continuous 1-cocycles G_K → A(K̄) for the left Galois action, A(K̄) discrete (topology ⊥)
and G_K with the Krull topology. -/
def Cocycle (A : AbVar K) : Type :=
  {c : Field.absoluteGaloisGroup K → Pts A (AlgebraicClosure K) //
    @Continuous (Field.absoluteGaloisGroup K) (Pts A (AlgebraicClosure K)) inferInstance ⊥ c ∧
    ∀ σ τ, c (σ * τ) = c σ * galPts A σ (c τ)}

/-- Cocycles differing by a coboundary (σ ↦ σ·m · m⁻¹). -/
def cobRel {A : AbVar K} (c c' : Cocycle A) : Prop :=
  ∃ m : Pts A (AlgebraicClosure K), ∀ σ, c'.1 σ = c.1 σ * galPts A σ m * m⁻¹

/-- H¹(K, A) = H¹(G_K, A(K̄)): the quotient of cocycles by the coboundary relation (`Quot` of a
relation, which needs no proof of being an equivalence; it generates the same identification,
since the coboundary relation is already an equivalence relation). -/
def H1 (A : AbVar K) : Type := Quot (cobRel (A := A))

/-- Local triviality of a cocycle at v: restricted to D_v and pushed to A(K̄_v) along ι, it is a
coboundary in A(K̄_v) for the action through τ. This is the kernel of H¹(K,A) → H¹(K_v,A) = H¹(D_v,
A(K̄_v)) with the brief's restriction-plus-ι maps. -/
def LocTriv {v : Place K} (L : LocalData v) {A : AbVar K} (c : Cocycle A) : Prop :=
  ∃ m : Pts A (AlgebraicClosure (compl v)), ∀ σ ∈ decompGroup L,
    ∀ τ : AlgebraicClosure (compl v) ≃ₐ[compl v] AlgebraicClosure (compl v),
      (∀ x, L.ι (gal σ x) = τ (L.ι x)) →
      ptsMap A L.ι (c.1 σ) = ptsMap A (τ.toAlgHom.restrictScalars K) m * m⁻¹

/-- Ш(A/K) = ker(H¹(K,A) → ∏_v H¹(K_v,A)). Membership is checked on every representative of the
class (local triviality is invariant under coboundaries, so this is the kernel). -/
def Sha (A : AbVar K) (loc : ∀ v : Place K, LocalData v) : Set (H1 A) :=
  {x | ∀ c : Cocycle A, Quot.mk _ c = x → ∀ v, LocTriv (loc v) c}

end Cohomology

/-! ## §5. The ℓ-adic side and the L-function -/

section Tate

variable {K : Type} [Field K]

/-- Tate sequences over K̄ for the prime ℓ: (x_n) with x_{n+1}^ℓ = x_n and x_n ∈ A[ℓ^n](K̄). -/
def TateSeq (ℓ : ℕ) (A : AbVar K) : Type :=
  {x : ℕ → Pts A (AlgebraicClosure K) // ∀ n, (x (n + 1)) ^ ℓ = x n ∧ (x n) ^ (ℓ ^ n) = 1}

/-- The ℓ-adic Tate module T_ℓ A with its Galois action, identified with lim_n A[ℓ^n](K̄).
PINNED BY: `ident` is a bijection onto the Tate sequences which is additive (pointwise group law)
and Galois-equivariant (pointwise Galois action). The ℤ_ℓ-module structure is then the unique
continuous one extending the ℤ-structure; continuity is not separately encoded (a gap). -/
structure TateMod (A : AbVar K) (ℓ : ℕ) [Fact ℓ.Prime] where
  T : Type
  [acg : AddCommGroup T]
  [modl : Module (PadicInt ℓ) T]
  act : Field.absoluteGaloisGroup K →* (T →ₗ[PadicInt ℓ] T)
  ident : T ≃ TateSeq ℓ A
  ident_add : ∀ (x y : T) (n : ℕ), (ident (x + y)).1 n = (ident x).1 n * (ident y).1 n
  ident_gal : ∀ (σ : Field.absoluteGaloisGroup K) (x : T) (n : ℕ),
    (ident (act σ x)).1 n = galPts A σ ((ident x).1 n)
  /-- V_ℓ A is finite-dimensional of dimension 2d (Tate; stated as data, a true theorem). -/
  fd : Module.Finite (Padic ℓ) (TensorProduct (PadicInt ℓ) (Padic ℓ) T)
  dim_eq : Module.finrank (Padic ℓ) (TensorProduct (PadicInt ℓ) (Padic ℓ) T) = 2 * dimAV A

attribute [instance] TateMod.acg TateMod.modl TateMod.fd

variable {ℓ : ℕ} [Fact ℓ.Prime] {A : AbVar K}

/-- V_ℓ A = T_ℓ A ⊗_{ℤ_ℓ} ℚ_ℓ. -/
abbrev VℓA (T : TateMod A ℓ) : Type := TensorProduct (PadicInt ℓ) (Padic ℓ) T.T

/-- The Galois action on V_ℓ A (base change of the action on T_ℓ A). -/
def Vact (T : TateMod A ℓ) (σ : Field.absoluteGaloisGroup K) : VℓA T →ₗ[Padic ℓ] VℓA T :=
  LinearMap.baseChange (Padic ℓ) (T.act σ)

/-- H¹(A_K̄, ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓ A, ℚ_ℓ). -/
abbrev H1ℓ (T : TateMod A ℓ) : Type := Module.Dual (Padic ℓ) (VℓA T)

/-- The contragredient Galois action on H¹(A_K̄, ℚ_ℓ). -/
def Hact (T : TateMod A ℓ) (σ : Field.absoluteGaloisGroup K) : H1ℓ T →ₗ[Padic ℓ] H1ℓ T :=
  Module.Dual.transpose (Vact T σ⁻¹)

/-- H¹^{I} for a subgroup I of G_K (the invariants). -/
def invariants (T : TateMod A ℓ) (I : Set (Field.absoluteGaloisGroup K)) :
    Submodule (Padic ℓ) (H1ℓ T) :=
  ⨅ σ ∈ I, LinearMap.ker (Hact T σ - LinearMap.id)

open Classical in
/-- The local factor det(1 − Fr·T | H¹^{I}) as a polynomial in T over ℚ_ℓ. The determinant of
(1 − T·F) on a space of dimension n equals the reverse of the characteristic polynomial, which is how
it is written. The `else 0` branch is never taken: I_v is normal in D_v, so Fr preserves H¹^{I}. -/
def localFactor (T : TateMod A ℓ) (I : Set (Field.absoluteGaloisGroup K))
    (Fr : Field.absoluteGaloisGroup K) : Polynomial (Padic ℓ) :=
  if h : ∀ x ∈ invariants T I, Hact T Fr x ∈ invariants T I then
    (LinearMap.charpoly (LinearMap.restrict (Hact T Fr) h)).reverse
  else 0

/-- The Euler factors L_v(T) are integer polynomials (the brief's claim, independent of ℓ ≠ p and of
the choices). PINNED BY: Lint v is an integer polynomial whose image in ℚ_ℓ[T] is the ℓ-adic local factor
at v for the chosen Frobenius Fr v ∈ frobSet. Integer coefficients are unique, since ℤ → ℚ_ℓ is injective. -/
def IsIntegralLocalFactor (T : TateMod A ℓ) (loc : ∀ v : Place K, LocalData v)
    (Fr : Place K → Field.absoluteGaloisGroup K) (Lint : Place K → Polynomial ℤ) : Prop :=
  (∀ v, Fr v ∈ frobSet (loc v)) ∧
    ∀ v, (Lint v).map (Int.castRingHom (Padic ℓ)) = localFactor T (inertiaGroup (loc v)) (Fr v)

/-- R is a rational function of u = q^{−s}: R(u) = P(u)/Q(u) off the zeros of Q. -/
def IsRationalInU (R : ℂ → ℂ) : Prop :=
  ∃ P Q : Polynomial ℂ, Q ≠ 0 ∧ ∀ u, Q.eval u ≠ 0 → R u = P.eval u / Q.eval u

/-- The Euler product: for Re s > 3/2, ∏_v L_v(q_v^{−s})^{−1} converges to R(q^{−s}). So R is the
rational function L(A, u) of the brief, with L(A, s) = R(q^{−s}). -/
def EulerOK (Lint : Place K → Polynomial ℤ) (R : ℂ → ℂ) (q : ℕ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re →
    HasProd (fun v : Place K =>
        (((Lint v).map (Int.castRingHom ℂ)).eval (Complex.exp (-s * ((Real.log (qv v) : ℝ) : ℂ))))⁻¹)
      (R (Complex.exp (-s * ((Real.log q : ℝ) : ℂ))))

end Tate

/-! ## §6. The curve C, the Néron model, Tamagawa numbers, χ -/

section Neron

variable (p : ℕ) [Fact p.Prime]
variable {K : Type} [Field K] [Algebra (ZMod p) K]

/-- The curve C over 𝔽_q with K = 𝔽_q(C): a smooth proper geometrically integral 𝔽_q-scheme with
generic point η : Spec K → C over 𝔽_q (η dense), and the genus. PINNED BY: the smooth projective
model of a function field is unique, and η is its generic point; `IsGenus` (opaque below) pins the
genus. -/
structure CurveModel where
  C : Scheme
  toFq : C ⟶ Spec (CommRingCat.of (constField p K))
  isProper : IsProper toFq
  smooth : Smooth toFq
  geomIntegral : GeometricallyIntegral toFq
  [irred : IrreducibleSpace C]
  eta : Spec (CommRingCat.of K) ⟶ C
  eta_over : eta ≫ toFq = Spec.map (CommRingCat.ofHom (algebraMap (constField p K) K))
  eta_dense : Dense (Set.range (fun x : (Spec (CommRingCat.of K) : Type) => eta.base x))
  genus : ℕ

/-- OPAQUE: `E.genus` is the genus g = h¹(C, O_C) of the curve (a Riemann–Roch invariant of K). -/
opaque IsGenus (E : CurveModel p (K := K)) : Prop

/-- The Néron model 𝒜 → C of A: a smooth separated group scheme of finite type over C (group
object over C), with generic fibre identified with A over K, satisfying the Néron mapping property:
every K-morphism from the generic fibre of a smooth C-scheme Y extends uniquely to a C-morphism
Y → 𝒜. PINNED BY: the Néron model is unique up to unique isomorphism (BLR, Thm 1.2/1; over a
Dedekind base, Néron models are determined by the generic fibre). `pt v` is the closed point of C
with local ring O_v (ring isomorphism), i.e. the place v placed on the curve. -/
structure NeronModel (A : AbVar K) (E : CurveModel p (K := K)) where
  𝒜 : Scheme
  π : 𝒜 ⟶ E.C
  grp : GrpObj (Over.mk π)
  smooth : Smooth π
  isSep : IsSeparated π
  finType : LocallyOfFiniteType π
  genIso : pullback π E.eta ≅ A.X
  genIso_over : genIso.hom ≫ A.f = pullback.snd π E.eta
  neron : ∀ (Y : Scheme) (g : Y ⟶ E.C), Smooth g → ∀ φ : pullback g E.eta ⟶ A.X,
    φ ≫ A.f = pullback.snd g E.eta →
    ∃! Φ : Y ⟶ 𝒜, ∃ h : Φ ≫ π = g,
      pullback.map g E.eta π E.eta Φ (𝟙 _) (𝟙 _) (by simpa using h.symm) (by simp) ≫
        genIso.hom = φ
  pt : (v : Place K) → Spec (CommRingCat.of (resField v)) ⟶ E.C
  pt_local : ∀ (v : Place K) (x0 : (Spec (CommRingCat.of (resField v)) : Type)),
    Nonempty (E.C.presheaf.stalk ((pt v).base x0) ≅ CommRingCat.of v.1)

/-- OPAQUE: `d` is deg(Lie 𝒜) on C, the degree of the Lie algebra bundle of the Néron model
(so −deg of the differential-height bundle ω_A = e^*Ω^d). Mathlib has no degree of line or
vector bundles on curves, so this is pinned as an opaque invariant of the Néron model. -/
opaque IsDegLie {A : AbVar K} {E : CurveModel p (K := K)} (N : NeronModel p A E) (d : ℤ) : Prop

end Neron

section Tamagawa

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]
variable {A : AbVar K} {E : CurveModel p (K := K)}

/-- The special fibre 𝒜_{k(v)} = 𝒜 ×_C Spec k(v). -/
def specialFibre (N : NeronModel p A E) (v : Place K) : Scheme := pullback N.π (N.pt v)

/-- The connected components of the special fibre that are defined over k(v), i.e. contain a
k(v)-rational point (Φ_v(k(v)) = the Frobenius-stable components; by Lang's theorem for the
connected smooth group 𝒜⁰ over a finite field, each such component has a k(v)-point). -/
def ratComps (N : NeronModel p A E) (v : Place K) :
    Set (_root_.ConnectedComponents (specialFibre N v : Type)) :=
  {c | ∃ s : Spec (CommRingCat.of (resField v)) ⟶ specialFibre N v,
    s ≫ pullback.snd N.π (N.pt v) = 𝟙 _ ∧
      ∃ x : (Spec (CommRingCat.of (resField v)) : Type), _root_.ConnectedComponents.mk (s.base x) = c}

/-- Tamagawa number c_v = #Φ_v(k(v)). Nat.card of a finite set (finiteness: components of the
special fibre of a group scheme of finite type over a field are finite). -/
def tamagawa (N : NeronModel p A E) (v : Place K) : ℕ := Nat.card (ratComps N v)

/-- τ(A) = ∏_v c_v. `finprod` is 1 off finite support, and c_v = 1 for almost all v (Néron). -/
def tauNum (N : NeronModel p A E) : ℕ := ∏ᶠ v : Place K, tamagawa N v

/-- χ(C, Lie 𝒜) = deg(Lie 𝒜) + d(1 − g) by Riemann–Roch on C (rank of Lie 𝒜 is d). -/
def chiLie (A : AbVar K) (E : CurveModel p (K := K)) (d : ℤ) : ℤ :=
  d + (dimAV A : ℤ) * (1 - (E.genus : ℤ))

end Tamagawa

section Dual

variable {K : Type} [Field K]

/-- OPAQUE: B = A^∨ = Pic⁰_{A/K} is the dual abelian variety (with a Poincaré bundle on A × B,
representing the functor of algebraically trivial rigidified line bundles). -/
opaque IsDual (A B : AbVar K) : Prop

/-- OPAQUE: `pair` is the Néron–Tate (canonical) height pairing A(K) × A^∨(K) → ℝ attached to the
Poincaré bundle, with the brief's normalization (values in ℚ·log q). Bilinearity is part of the type
(`→+` twice). -/
opaque IsNTPairing (A B : AbVar K) (pair : Additive (Pts A K) →+ Additive (Pts B K) →+ ℝ) : Prop

/-- P_1..P_r is a ℤ-basis of A(K)/tors (r = rank). -/
def IsZBasisModTors {A : AbVar K} {r : ℕ} (P : Fin r → Pts A K) : Prop :=
  ∃ b : Module.Basis (Fin r) ℤ (Additive (Pts A K) ⧸ Submodule.torsion ℤ (Additive (Pts A K))),
    ∀ i, b i = Submodule.Quotient.mk (Additive.ofMul (P i))

/-- Reg(A) = |det⟨P_i, Q_j⟩| for chosen bases; the brief's Reg (not divided by (log q)^r). -/
def reg {A B : AbVar K} {r : ℕ} (pair : Additive (Pts A K) →+ Additive (Pts B K) →+ ℝ)
    (P : Fin r → Pts A K) (Q : Fin r → Pts B K) : ℝ :=
  |Matrix.det (Matrix.of fun i j => pair (Additive.ofMul (P i)) (Additive.ofMul (Q j)))|

end Dual

/-! ## §7. The three claims -/

/-- Claim 1 (rank). For every global function field K, abelian variety A, prime ℓ ≠ p, and all
auxiliary choices (Tate module, local data, Frobenius lifts, integer Euler factors, rational function
R with its Euler product), A(K) is finitely generated and ord_{s=1} L(A, s) = rank_ℤ A(K). -/
theorem reading_ffbsd_rank :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p]
      [Algebra (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
      (A : AbVar K) (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : ℓ ≠ p) (T : TateMod A ℓ)
      (loc : ∀ v : Place K, LocalData v) (Fr : Place K → Field.absoluteGaloisGroup K)
      (Lint : Place K → Polynomial ℤ), IsIntegralLocalFactor T loc Fr Lint →
      ∀ R : ℂ → ℂ, IsRationalInU R → EulerOK Lint R (qConst p K) →
        Module.Finite ℤ (Additive (Pts A K)) ∧
          meromorphicOrderAt (fun s : ℂ => R (Complex.exp (-s * ((Real.log (qConst p K) : ℝ) : ℂ)))) 1
            = ((Module.finrank ℤ (Additive (Pts A K)) : ℤ) : WithTop ℤ) := by
  sorry

/-- Claim 2 (Ш). For every global function field K, abelian variety A and every choice of local
data, Ш(A/K) is finite. -/
theorem reading_ffbsd_sha :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p]
      [Algebra (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
      (A : AbVar K) (loc : ∀ v : Place K, LocalData v), (Sha A loc).Finite := by
  sorry

/-- Claim 3 (leading term). For every global function field K, abelian variety A, prime ℓ ≠ p, all
auxiliary choices, dual B with Néron–Tate pairing, curve model, Néron model, Lie degree, and bases
P, Q of A(K)/tors and B(K)/tors: lim_{s→1} L(A,s)/(s−1)^r = #Ш · Reg · τ · q^{χ} / (#A(K)_tors · #B(K)_tors)
with r = rank A(K). -/
theorem reading_ffbsd_leading :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p]
      [Algebra (RatFunc (ZMod p)) K] [FiniteDimensional (RatFunc (ZMod p)) K]
      (A : AbVar K) (ℓ : ℕ) [Fact ℓ.Prime] (_hℓ : ℓ ≠ p) (T : TateMod A ℓ)
      (loc : ∀ v : Place K, LocalData v) (Fr : Place K → Field.absoluteGaloisGroup K)
      (Lint : Place K → Polynomial ℤ), IsIntegralLocalFactor T loc Fr Lint →
      ∀ R : ℂ → ℂ, IsRationalInU R → EulerOK Lint R (qConst p K) →
      ∀ (B : AbVar K) (pair : Additive (Pts A K) →+ Additive (Pts B K) →+ ℝ),
        IsDual A B → IsNTPairing A B pair →
      ∀ (E : CurveModel p (K := K)), IsGenus p E →
      ∀ (N : NeronModel p A E) (d : ℤ), IsDegLie p N d →
      ∀ (r : ℕ), r = Module.finrank ℤ (Additive (Pts A K)) →
      ∀ (P : Fin r → Pts A K), IsZBasisModTors P →
      ∀ (Q : Fin r → Pts B K), IsZBasisModTors Q →
        Tendsto (fun s : ℂ => R (Complex.exp (-s * ((Real.log (qConst p K) : ℝ) : ℂ))) / (s - 1) ^ r)
          (𝓝[≠] 1)
          (𝓝 (((Nat.card (Sha A loc) : ℕ) : ℂ) * ((reg pair P Q : ℝ) : ℂ) * ((tauNum N : ℕ) : ℂ) *
              ((qConst p K : ℕ) : ℂ) ^ (chiLie A E d) /
              (((Nat.card (Submodule.torsion ℤ (Additive (Pts A K))) : ℕ) : ℂ) *
                ((Nat.card (Submodule.torsion ℤ (Additive (Pts B K))) : ℕ) : ℂ)))) := by
  sorry

/-!
## Justification (comment block below the code)

**Global function field and constant field.** K is any field with `CharP K p`, an algebra over
𝔽_p and over 𝔽_p(x), and `FiniteDimensional (RatFunc (ZMod p)) K`: a finite extension of 𝔽_p(x),
which is the brief's global function field. The constant field 𝔽_q is `algebraicClosure (ZMod p) K`
(algebraic closure of 𝔽_p in K) and q = `qConst p K` is its cardinality.

**Places, residue fields, completions.** A place is a DVR O ⊆ K with fraction field K (`Place K`).
Such rings are exactly the local rings of the closed points of the smooth projective model C, and
contain 𝔽_q automatically (integral closedness); the valuation is trivial on 𝔽_q since 𝔽_q^× is finite.
`resField v` = k(v), `qv v` = q_v = #k(v) = q^{deg v}. `compl v` = K_v is Mathlib's adic completion at
the height-one prime `hs v` (the maximal ideal). Empty set of places is impossible: K has places.

**Abelian variety, dual, A(K).** `AbVar K` = a proper, geometrically integral K-scheme with a
commutative `GrpObj`/`IsCommMonObj` structure in `Over (Spec K)` (Mathlib's cartesian monoidal
structure on `Over`). Smoothness is automatic. Points `Pts A L` = Hom_{Over K}(Spec L, A) with the
CommGroup structure `CategoryTheory.Hom.commGroup`, so A(L) is the group law of A. `A(K)` is
`Pts A K`; rank = `Module.finrank ℤ (Additive (Pts A K))`. The dual `A^∨` is an abelian variety B
with `IsDual A B` OPAQUE (Pic⁰_{A/K}, Poincaré bundle not in Mathlib).

**ℓ-adic side.** T_ℓA = `TateMod A ℓ`: a ℤ_ℓ-module with ℤ_ℓ-linear Galois action, identified
additively and Galois-equivariantly with lim_n A[ℓ^n](K̄) (`TateSeq`). V_ℓA = ℚ_ℓ ⊗_{ℤ_ℓ} T_ℓA
(`VℓA`), finite of dimension 2d (`fd`, `dim_eq`). H¹(A_K̄,ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓA, ℚ_ℓ) with the
contragredient action (`H1ℓ`, `Hact`). Decomposition group D_v, inertia I_v and the Frobenius set
(`decompGroup`, `inertiaGroup`, `frobSet`) are defined from an embedding ι : K̄ → K̄_v over K and a
valuation w on K̄_v; the local factor is det(1 − Fr·T | H¹^{I_v}) computed as the reverse of a
characteristic polynomial (`localFactor`). `IsIntegralLocalFactor` says the integer polynomial Lint v
maps to this local factor in ℚ_ℓ[T]. L(A,s) = R(q^{−s}) where R is a rational function of u
(`IsRationalInU`) whose Euler product `EulerOK` converges for Re s > 3/2 to ∏_v L_v(q_v^{−s})^{−1}.
ord_{s=1} is `meromorphicOrderAt` of s ↦ R(exp(−s log q)); the leading coefficient is the limit in the
third claim. (The brief's "equivalently in u" is not used; the s-form is the one stated.)

**Ш and local conditions.** H¹(K,A) = `H1 A` = continuous cocycles G_K → A(K̄) (A(K̄) discrete, G_K
with Krull topology, `Field.absoluteGaloisGroup` = Aut(K̄/K)) modulo coboundaries (`Quot`). `LocTriv`
is the local condition: restricted to D_v and pushed to A(K̄_v) along ι, the cocycle is a coboundary
for the action through τ. `Sha A loc` = classes locally trivial at all places; membership is tested on
all representatives (the condition is coboundary-invariant, so this is the kernel).

**Néron model, Tamagawa numbers, χ.** `CurveModel p K`: a smooth proper geometrically integral
𝔽_q-curve C with a dense generic point η : Spec K → C over 𝔽_q and genus `genus`, with `IsGenus`
OPAQUE. `NeronModel A E`: a smooth separated group scheme of finite type over C (`GrpObj (Over.mk π)`),
generic fibre identified with A over K (`genIso`, `genIso_over`), with the Néron mapping property for
every smooth C-scheme Y and K-morphism of generic fibres, stated with `∃!`. `pt v` is the closed
point with local ring ≅ O_v (`pt_local`). Φ_v(k(v)) is modelled by the connected components of
𝒜_{k(v)} containing a k(v)-rational point (Lang's theorem makes these the Frobenius-stable ones);
`tamagawa` = Nat.card of these, `tauNum` = finprod over places. χ(C, Lie 𝒜) = deg Lie 𝒜 + d(1 − g)
(Riemann–Roch; `chiLie`), where deg Lie 𝒜 is OPAQUE via `IsDegLie` (= −deg e^*Ω^d).

**Height pairing and regulator.** `pair : A(K) →+ A^∨(K) →+ ℝ` is bilinear by type; `IsNTPairing` is
OPAQUE (the Néron–Tate canonical height of the Poincaré bundle, normalized to take values in ℚ·log q).
`reg` = |det⟨P_i,Q_j⟩| for bases `IsZBasisModTors` of A(K)/tors and A^∨(K)/tors; this is the brief's
Reg(A) (not divided by (log q)^r). With the real-valued pairing, the (log q)^r factor is already inside.

**Quantifiers.** Every claim is ∀ over: p (prime), K (function field), A, ℓ ≠ p (ℓ prime, `_hℓ`),
the Tate module T, local data `loc v = (ι_v, w_v)` for every place, Frobenius choices `Fr v ∈ frobSet`,
integer local factors, the rational function R with its Euler product, and for leading term the dual
B, pairing, curve, Néron model, Lie degree, and bases. The statements do not depend on these choices
because each is determined up to the uniqueness stated above (Tate module up to the ℤ_ℓ-structure;
Frobenius and inertia modulo I_v; local data by completeness; Néron models up to unique iso; the Ш
definition by coboundary-invariance); the claims quantify over all of them, so any dependence would
make a claim false rather than trivially true.

**Junk values and why the claims are not trivially true.**
- Rank: claim 1 conjoins `Module.Finite ℤ (Additive (Pts A K))` (Lang–Néron), so `finrank` is not junk.
  Claim 3 takes r = finrank and relies on that theorem.
- Ш: `Nat.card` of an infinite set is 0. Claim 2 asserts finiteness, so Nat.card is not junk there; if
  Ш were infinite claim 3 would be false (RHS = 0), not vacuous.
- Torsion: `Nat.card` of the torsion subgroup; finite by Mordell–Weil over function fields.
- Tamagawa numbers and τ: components are finite; `finprod` is 1 only off finite support, and c_v = 1
  for almost all v (Néron), so τ is not junk.
- `meromorphicOrderAt` is ⊤ only for the zero function, which contradicts the Euler product (its factors
  are nonzero for Re s > 3/2). The limit in claim 3 is a genuine statement: if it does not exist the claim is false.
- `localFactor`'s else-branch 0 is never taken: I_v is normal in D_v, so Fr maps H¹^{I} into itself.
- Non-vacuity: the local-data valuation has codomain ℚᵐ⁰ (the value group of K̄_v) and is pinned by
  set equalities with the K_v-valuation, so it is inhabited. The rational function R, the integer
  factors, the Tate module and the Néron model exist by Grothendieck, Deligne and BLR; the opaque
  predicates are the only parts that Lean cannot check, and each claim is conditional on them.
- ℓ = p is excluded by `_hℓ : ℓ ≠ p`.

**Known gaps (not closed by this file).**
1. OPAQUE predicates: `IsGenus`, `IsDegLie`, `IsDual`, `IsNTPairing`. Mathlib has no curve degrees,
   Picard varieties or canonical heights; the claims are conditional on them.
2. `TateMod`: the ℤ_ℓ-module structure and continuity of the Galois action are not encoded beyond the
   additive identification with the Tate sequences.
3. `pt_local` gives the closed point's local ring only up to an abstract ring isomorphism, not compatibly
   with K; the place-to-closed-point correspondence is therefore not pinned as tightly as the brief wants.
4. The Galois action on Tate sequences and the Néron group law are taken from Mathlib's Hom-group
   structure on Over; no separate check that the Néron model's group law is the one induced from A.
5. ω_A and H(A): only χ is used (claim 3 is stated with q^{χ}); H(A) = q^{deg ω} is not formalized separately.
-/

end ReaderFFBSDC
