import Mathlib

/-!
Blind reading of the taming-implies-compatibility result on closed four-manifolds (family
taming), written from the excerpt of the paper alone. Manifolds are Mathlib manifolds modelled
on the Euclidean space of dimension four. The claims are stated as `sorry` theorems. See the
comment block at the end for every ambiguity and choice.
-/

open scoped Manifold ContDiff

namespace ReaderC

/-- The model space of real dimension four. -/
abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

section Taming

variable {X : Type*} [TopologicalSpace X] [ChartedSpace E4 X] [IsManifold 𝓘(ℝ, E4) ∞ X]

/-- A smooth vector field V: the section x ↦ V x of the tangent bundle is a smooth map
from X to the total space of the tangent bundle. -/
def IsSmoothVectorField (V : (x : X) → TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  ContMDiff 𝓘(ℝ, E4) (𝓘(ℝ, E4)).tangent ∞
    (fun x => (⟨x, V x⟩ : TangentBundle 𝓘(ℝ, E4) X))

/-- A real two-form on X: at each point, a real bilinear form on the tangent space. -/
def TwoForm (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X] : Type _ :=
  (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x →L[ℝ] ℝ

/-- A smooth real two-form: alternating at each point, and for all smooth vector fields V and W
the function x ↦ Ω_x(V x, W x) is smooth. Pairing with all global smooth vector fields is
equivalent to local smoothness, since bump functions give local smooth fields. -/
def IsSmoothTwoForm (Ω : TwoForm X) : Prop :=
  (∀ (x : X) (v w : TangentSpace 𝓘(ℝ, E4) x), Ω x v w = -Ω x w v) ∧
  ∀ (V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x),
    IsSmoothVectorField V → IsSmoothVectorField W →
      ContMDiff 𝓘(ℝ, E4) 𝓘(ℝ) ∞ (fun x => Ω x (V x) (W x))

/-- The derivative of a real function f along the vector field U at x, as a real number. -/
noncomputable def dirDeriv (f : X → ℝ) (U : (x : X) → TangentSpace 𝓘(ℝ, E4) x) (x : X) : ℝ :=
  mfderiv 𝓘(ℝ, E4) 𝓘(ℝ) f x (U x)

/-- The Cartan expression d omega (U, V, W) at x, for vector fields U, V, W, written with the
invariant formula. Derivatives of functions along vector fields are mfderiv applied to the value
of the field. Brackets are Mathlib's Lie brackets of vector fields. -/
noncomputable def dTwoForm (Ω : TwoForm X) (U V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x)
    (x : X) : ℝ :=
  dirDeriv (fun y => Ω y (V y) (W y)) U x
  - dirDeriv (fun y => Ω y (U y) (W y)) V x
  + dirDeriv (fun y => Ω y (U y) (V y)) W x
  - Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) U V x) (W x)
  + Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) U W x) (V x)
  - Ω x (VectorField.mlieBracket 𝓘(ℝ, E4) V W x) (U x)

/-- Closed: smooth, and d omega vanishes on all triples of smooth vector fields. -/
def IsClosedTwoForm (Ω : TwoForm X) : Prop :=
  IsSmoothTwoForm Ω ∧
  ∀ (U V W : (x : X) → TangentSpace 𝓘(ℝ, E4) x),
    IsSmoothVectorField U → IsSmoothVectorField V → IsSmoothVectorField W →
      ∀ x : X, dTwoForm Ω U V W x = 0

/-- Nondegenerate: at each point, the only vector pairing to zero with everything is zero. -/
def IsNondegenerate (Ω : TwoForm X) : Prop :=
  ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), (∀ w, Ω x v w = 0) → v = 0

/-- Symplectic: closed and nondegenerate. -/
def IsSymplectic (Ω : TwoForm X) : Prop :=
  IsClosedTwoForm Ω ∧ IsNondegenerate Ω

/-- A smooth almost complex structure: a fiberwise endomorphism J with J squared equal to minus
the identity, which is smooth as a map of the tangent bundle to itself covering the identity. -/
def IsSmoothAC (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) :
    Prop :=
  (∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), J x (J x v) = -v) ∧
  ContMDiff (𝓘(ℝ, E4)).tangent (𝓘(ℝ, E4)).tangent ∞
    (fun v : TangentBundle 𝓘(ℝ, E4) X =>
      (⟨v.proj, J v.proj v.snd⟩ : TangentBundle 𝓘(ℝ, E4) X))

/-- The form omega tames J: omega(v, Jv) is positive for every nonzero tangent vector v. -/
def Tames (Ω : TwoForm X)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  ∀ (x : X) (v : TangentSpace 𝓘(ℝ, E4) x), v ≠ 0 → 0 < Ω x v (J x v)

/-- The form omega is compatible with J: it tames J and is J-invariant. -/
def Compatible (Ω : TwoForm X)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Prop :=
  Tames Ω J ∧ ∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E4) x), Ω x (J x u) (J x v) = Ω x u v

/-- Theorem 1.1. A closed connected smooth real four-manifold X with a smooth almost complex
structure J tamed by a symplectic form carries a symplectic form compatible with J. -/
theorem reading_taming_thm_1_1 [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [BoundarylessManifold 𝓘(ℝ, E4) X]
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x)
    (hJ : IsSmoothAC J) (htame : ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Tames Ω J) :
    ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Compatible Ω J :=
  sorry

/-- The space of closed smooth real two-forms, with the classes map to the real vector space H
of de Rham classes. The excerpt does not define the de Rham class map; here it is a parameter. -/
abbrev ClosedForms (X : Type*) [TopologicalSpace X] [ChartedSpace E4 X]
    [IsManifold 𝓘(ℝ, E4) ∞ X] : Type _ :=
  {Ω : TwoForm X // IsClosedTwoForm Ω}

/-- The real classes K_J^t represented by J-taming symplectic forms. -/
def Kt {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ Ω : ClosedForms X, IsNondegenerate Ω.1 ∧ Tames Ω.1 J ∧ cls Ω = c}

/-- The real classes K_J^c represented by J-compatible symplectic forms. -/
def Kc {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ Ω : ClosedForms X, IsNondegenerate Ω.1 ∧ Compatible Ω.1 J ∧ cls Ω = c}

/-- The subspace H_J^-: classes represented by smooth closed real two-forms alpha with
alpha(Ju, Jv) = -alpha(u, v). The text calls it a subspace; that is not proved here. -/
def HJminus {H : Type*} [AddCommGroup H] [Module ℝ H] (cls : ClosedForms X → H)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x) : Set H :=
  {c | ∃ α : ClosedForms X,
    (∀ (x : X) (u v : TangentSpace 𝓘(ℝ, E4) x), α.1 x (J x u) (J x v) = -α.1 x u v) ∧
      cls α = c}

/-- The positive index of a bilinear form Q on a finite-dimensional real vector space H: the
largest dimension of a subspace on which Q is positive definite. -/
noncomputable def posIndex {H : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
    (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ) : ℕ :=
  sSup {k : ℕ | ∃ W : Submodule ℝ H, Module.finrank ℝ W = k ∧ ∀ w ∈ W, w ≠ 0 → 0 < Q w w}

/-- Corollary 1.2 (taming and compatible cones), as far as the excerpt defines its terms.
Here H is a finite-dimensional real vector space of classes, cls is the class map, and Q is an
arbitrary bilinear form standing in for the intersection form. The first conjunct is the
Minkowski-sum identity K_J^t = K_J^c + H_J^-. The second conjunct says that if the positive
index of Q is one then K_J^t = K_J^c. The third says that every J-taming symplectic form has a
J-compatible symplectic representative in the same class. -/
theorem reading_taming_cor_1_2 {H : Type*} [AddCommGroup H] [Module ℝ H]
    [FiniteDimensional ℝ H] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [BoundarylessManifold 𝓘(ℝ, E4) X]
    (cls : ClosedForms X → H) (Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ)
    (J : (x : X) → TangentSpace 𝓘(ℝ, E4) x →L[ℝ] TangentSpace 𝓘(ℝ, E4) x)
    (hJ : IsSmoothAC J) (htame : ∃ Ω : TwoForm X, IsSymplectic Ω ∧ Tames Ω J) :
    Kt cls J = {c | ∃ a ∈ Kc cls J, ∃ b ∈ HJminus cls J, c = a + b} ∧
      (posIndex Q = 1 → Kt cls J = Kc cls J) ∧
      (posIndex Q = 1 →
        ∀ (Ω : TwoForm X) (hΩ : IsSymplectic Ω), Tames Ω J →
          ∃ η : TwoForm X, ∃ hη : IsSymplectic η, Compatible η J ∧
            cls ⟨η, hη.1⟩ = cls ⟨Ω, hΩ.1⟩) :=
  sorry

end Taming

end ReaderC

/-
AMBIGUITIES AND CHOICES (taming)

1. Manifold. X is a Mathlib manifold with a ChartedSpace over E4 = EuclideanSpace R (Fin 4),
   with the smooth structure IsManifold of model 𝓘(R, E4) at smoothness infinity. Closed is
   formalized as compact, Hausdorff (T2), and without boundary (BoundarylessManifold). Connected
   is ConnectedSpace. Dimension four is built into the model space. Orientation is not
   formalized; the corollary says the orientation is the one induced by J, which I did not
   encode (the intersection form Q is an arbitrary parameter).

2. Smooth almost complex structure. J is a fiberwise real-linear endomorphism of the tangent
   spaces with J squared equal to minus the identity, and the global map on the tangent
   bundle, v ↦ (base point of v, J applied to the fiber vector), is C-infinity from the tangent
   bundle to itself. This is the standard smoothness of a bundle endomorphism. The text says
   only "smooth almost complex structure"; this is my reading.

3. Smooth real two-form. A two-form is a fiberwise bilinear map on tangent spaces, alternating
   by an explicit clause in IsSmoothTwoForm. Smoothness: for all smooth vector fields V and W the
   function x ↦ Ω_x(V x, W x) is C-infinity. This is equivalent to smoothness in charts
   (pairing with global fields is local by bump functions). Smoothness of a vector field is
   formalized as the section being a C-infinity map from X to its tangent bundle.

4. Closed (dΩ = 0). Mathlib has no exterior derivative on manifolds. I used the invariant
   Cartan formula, which is a standard equivalent for smooth forms: for smooth fields U, V, W,
   dΩ(U,V,W) = U Ω(V,W) - V Ω(U,W) + W Ω(U,V) - Ω([U,V],W) + Ω([U,W],V) - Ω([V,W],U).
   Derivatives of functions are mfderiv applied to the field, and brackets are Mathlib's
   mlieBracket. The closedness condition is stated for all smooth fields and smoothness is
   included in IsClosedTwoForm, so the mfderiv and mlieBracket junk values (0 for
   non-differentiable functions and for non-smooth fields) cannot make a non-smooth form closed.

5. Symplectic. Closed and nondegenerate, where nondegenerate means: for each x, a tangent vector
   with Ω_x(v, w) = 0 for all w is zero. Taming forces nondegeneracy, as the text says.

6. Taming and compatible. Taming: Ω(v, Jv) > 0 for every nonzero tangent vector v (the text
   says "for every nonzero tangent vector v"). Compatible: taming, plus Ω(Ju, Jv) = Ω(u, v).
   The text says "compatible with J if, in addition, Ω(Ju,Jv) = Ω(u,v)"; I read "in addition"
   as "taming and invariant". Compatible is used for the form in the conclusion, which is
   required to be symplectic.

7. Theorem 1.1. "Suppose J is tamed by a symplectic form" is a hypothesis of the form
   ∃ Ω symplectic and taming J. The conclusion is ∃ symplectic Ω compatible with J. The text
   says "there is a smooth symplectic form compatible with J", so smoothness is inside
   IsSymplectic.

8. Corollary 1.2, terms not defined in the excerpt. The excerpt uses (a) de Rham classes in
   H^2(X; R) (not defined here; the class map cls is a parameter, from closed smooth forms
   to a finite-dimensional real vector space H, and I did not require that cls is the de Rham
   map, that it kills exact forms, or that it is injective on cohomology), (b) the intersection
   form and its positive index b_2^+ (the excerpt does not define the intersection form; Q is
   an arbitrary bilinear form on H, and posIndex is the largest dimension of a subspace on which
   Q is positive definite; the orientation induced by J is not encoded), and (c) the Minkowski
   sum, which I wrote as the set of sums a + b with a in K_J^c and b in H_J^-.
   The excerpt does not say H is finite-dimensional; I added FiniteDimensional, which is needed
   for posIndex to be a genuine maximum rather than junk. This is an extra assumption, not
   from the excerpt.

9. posIndex junk. posIndex is sSup of a set of naturals. With FiniteDimensional H the set is
   bounded by the finite dimension and nonempty (it contains 0, from the zero subspace), so sSup
   gives the genuine maximum and no junk value arises.

10. H_J^- is called a subspace by the text. This is not proved in the formal statement; it is a
    set of classes as defined. The corollary's Minkowski identity is stated for these sets.

11. The third conjunct of the corollary. The text says: when b_2^+ = 1 every J-taming
    symplectic form has a smooth J-compatible symplectic representative with the same class in
    H^2(X; R). I used the class map cls for equality of classes. The text's "smooth" is included
    in IsSymplectic.

12. Hypothesis of the corollary. The text's corollary is about X, J satisfying the hypotheses of
    Theorem 1.1. I included hJ and htame as hypotheses of the corollary. The theorem's conclusion
    (Kc nonempty) is not stated separately; the corollary's first conjunct does not need it.
-/
