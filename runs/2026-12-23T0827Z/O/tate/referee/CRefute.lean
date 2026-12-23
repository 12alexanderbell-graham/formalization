import Mathlib

/-!
Blind reading C of the claim `TateDivisorsSurface` (target O). See the comment block below the code
for the choices made, the junk-value discussion, and the axioms that stand in for étale cohomology.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

universe u

namespace ReaderTateC

attribute [local instance] MvPolynomial.gradedAlgebra

section Surfaces

variable (k : Type u) [Field k]

/-- Standard grading on the polynomial ring k[x_0,…,x_N]: degree-n part = homogeneous polynomials of degree n. -/
abbrev polyGr (N : ℕ) : ℕ → Submodule k (MvPolynomial (Fin (N + 1)) k) :=
  fun n => MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k n

/-- ℙ^N over k, as Proj of the graded polynomial ring. -/
noncomputable abbrev ProjSpace (N : ℕ) : Scheme.{u} := Proj (polyGr k N)

/-- The degree-zero part of the polynomial ring is k (constants). -/
noncomputable def constHom (N : ℕ) : CommRingCat.of k ⟶ ↧(polyGr k N 0) :=
  CommRingCat.ofHom
    { toFun := fun c => ⟨MvPolynomial.C c, by simp⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := by intro a b; apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro a b; apply Subtype.ext; simp }

/-- Structure morphism ℙ^N_k → Spec k. -/
noncomputable def ProjSpace.toSpec (N : ℕ) : ProjSpace k N ⟶ Spec (CommRingCat.of k) :=
  Proj.toSpecZero (polyGr k N) ≫ Spec.map (constHom k N)

/-- A surface over k: a scheme X with a structure morphism f : X → Spec k that is smooth, proper,
projective (a closed immersion over k into some ℙ^N_k) and of Krull dimension 2. -/
structure IsSurface {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : Prop where
  smooth : Smooth f
  proper : IsProper f
  projective : ∃ (N : ℕ) (i : X ⟶ ProjSpace k N), IsClosedImmersion i ∧ i ≫ ProjSpace.toSpec k N = f
  dim_two : topologicalKrullDim X = 2

/-- Spec of the algebraic closure, as a map to Spec k. -/
noncomputable def algSpec : Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))

/-- X_k̄ = X ×_{Spec k} Spec k̄. -/
noncomputable def XBar {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) : Scheme.{u} :=
  pullback f (algSpec k)

/-- Galois element σ ∈ Gal(k̄/k) gives Spec σ : Spec k̄ → Spec k̄. -/
noncomputable def galSpec (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
    Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of (AlgebraicClosure k)) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

/-- The action of σ on X_k̄ through the second factor. -/
noncomputable def galAct {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) : XBar k f ⟶ XBar k f :=
  pullback.map f (algSpec k) f (algSpec k) (𝟙 X) (galSpec k σ) (𝟙 _)
    (by simp) (by
      simp only [Category.comp_id, galSpec, algSpec, ← Spec.map_comp]
      congr 1
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      simp)

end Surfaces

section Cohomology

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Abelian-group data: Pic(Y), H²(Y_et, μ_{ℓⁿ}), transition maps (x ↦ x^ℓ), Kummer boundary,
pullback maps, with the compatibilities listed. Schemes Y range over all of Scheme.{u}. -/
structure MuData where
  Pic : Scheme.{u} → Type u
  instPic : ∀ Y, AddCommGroup (Pic Y)
  H2 : Scheme.{u} → ℕ → Type u
  instH2 : ∀ Y n, AddCommGroup (H2 Y n)
  trans : ∀ Y n, H2 Y (n + 1) →+ H2 Y n
  kummer : ∀ Y n, Pic Y →+ H2 Y n
  kummer_trans : ∀ Y n (p : Pic Y), trans Y n (kummer Y (n + 1) p) = kummer Y n p
  pullPic : ∀ {X Y : Scheme.{u}}, (Y ⟶ X) → (Pic X →+ Pic Y)
  pullH2 : ∀ {X Y : Scheme.{u}}, (Y ⟶ X) → ∀ n, (H2 X n →+ H2 Y n)
  pull_trans : ∀ {X Y : Scheme.{u}} (g : Y ⟶ X) n (x : H2 X (n + 1)),
    pullH2 g n (trans X n x) = trans Y n (pullH2 g (n + 1) x)
  kummer_natural : ∀ {X Y : Scheme.{u}} (g : Y ⟶ X) n (p : Pic X),
    pullH2 g n (kummer X n p) = kummer Y n (pullPic g p)

attribute [instance] MuData.instPic MuData.instH2

/-- Compatible families (x_n) ∈ ∏_n H²(Y, μ_{ℓⁿ}) with trans(x_{n+1}) = x_n: the inverse limit,
i.e. H²(Y_et, ℤ_ℓ(1)). -/
def Z2sub (D : MuData.{u}) (Y : Scheme.{u}) : AddSubgroup (∀ n, D.H2 Y n) where
  carrier := {x | ∀ n, D.trans Y n (x (n + 1)) = x n}
  zero_mem' := by intro n; simp
  add_mem' := by intro a b ha hb n; simp [map_add, ha n, hb n]
  neg_mem' := by intro a ha n; simp [map_neg, ha n]

lemma mem_Z2sub (D : MuData.{u}) (Y : Scheme.{u}) (x : ∀ n, D.H2 Y n) :
    x ∈ Z2sub D Y ↔ ∀ n, D.trans Y n (x (n + 1)) = x n := Iff.rfl

/-- H²(Y, ℤ_ℓ(1)). -/
abbrev Z2 (D : MuData.{u}) (Y : Scheme.{u}) : Type u := Z2sub D Y

instance (D : MuData.{u}) (Y : Scheme.{u}) : AddCommGroup (Z2 D Y) :=
  inferInstanceAs (AddCommGroup (Z2sub D Y))

/-- Galois (pullback along g : X_k̄ → X_k̄) acting on H²(·, ℤ_ℓ(1)). -/
noncomputable def galZ (D : MuData.{u}) {X : Scheme.{u}} (g : X ⟶ X) : Z2 D X →+ Z2 D X where
  toFun x := ⟨fun n => D.pullH2 g n (x.1 n), by
    refine (mem_Z2sub D X _).2 (fun n => ?_)
    have h : ∀ m, D.trans X m (x.1 (m + 1)) = x.1 m := (mem_Z2sub D X x.1).1 x.2
    show D.trans X n (D.pullH2 g (n + 1) (x.1 (n + 1))) = D.pullH2 g n (x.1 n)
    rw [← D.pull_trans g n, h n]⟩
  map_zero' := by
    apply Subtype.ext; funext n
    exact map_zero (D.pullH2 g n)
  map_add' := by
    intro a b; apply Subtype.ext; funext n
    exact map_add (D.pullH2 g n) (a.1 n) (b.1 n)

/-- Cycle class on X̄ (before taking invariants): p ↦ (c₁(pullback p))_n. -/
noncomputable def cyc (D : MuData.{u}) {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    D.Pic X →+ Z2 D (XBar k f) where
  toFun p := ⟨fun n => D.kummer (XBar k f) n (D.pullPic (pullback.fst f (algSpec k)) p),
    (mem_Z2sub D _ _).2 (fun n => D.kummer_trans _ n _)⟩
  map_zero' := by
    apply Subtype.ext; funext n
    exact (congrArg (D.kummer _ n) (map_zero (D.pullPic (pullback.fst f (algSpec k))))).trans
      (map_zero (D.kummer _ n))
  map_add' := by
    intro a b; apply Subtype.ext; funext n
    exact (congrArg (D.kummer _ n) (map_add (D.pullPic (pullback.fst f (algSpec k))) a b)).trans
      (map_add (D.kummer _ n) _ _)

/-- ℤ_ℓ-linear extension (as a ℤ-linear map on Pic ⊗ ℤ_ℓ), using a ℤ_ℓ-module structure on Z2. -/
noncomputable def cycI (D : MuData.{u}) (zl : ∀ Y, Module (PadicInt ℓ) (Z2 D Y))
    {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k)) :
    TensorProduct ℤ (D.Pic X) (PadicInt ℓ) →ₗ[ℤ] Z2 D (XBar k f) :=
  letI := zl (XBar k f)
  TensorProduct.lift (LinearMap.mk₂ ℤ (fun p a => a • cyc k D f p)
    (by intro m1 m2 n; simp [map_add, smul_add])
    (by intro c m n; rw [map_zsmul, smul_comm])
    (by intro m n1 n2; simp [add_smul])
    (by intro c m n; rw [zsmul_eq_mul, mul_smul, Int.cast_smul_eq_zsmul]))

end Cohomology

/-! ## The two claims -/

/-- Rational: Pic(X) ⊗ ℚ_ℓ → H²(X_k̄, ℚ_ℓ(1))^{Gal} is surjective, for every finite field k,
every surface X over k, every prime ℓ ≠ char k. -/
theorem reading_tate_rational :
    ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
    ∀ (D : MuData.{u}) (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsSurface k f →
    ∀ y : TensorProduct ℤ (Z2 D (XBar k f)) (Padic ℓ),
      (∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
        TensorProduct.map (galZ D (galAct k f σ)).toIntLinearMap LinearMap.id y = y) →
      ∃ x : TensorProduct ℤ (D.Pic X) (Padic ℓ),
        TensorProduct.map (cyc k D f).toIntLinearMap LinearMap.id x = y := by
  sorry

/-- Integral: Pic(X) ⊗ ℤ_ℓ → H²(X_k̄, ℤ_ℓ(1))^{Gal} is surjective, for the same quantifiers. -/
theorem reading_tate_integral :
    ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime], ringChar k ≠ ℓ →
    ∀ (D : MuData.{u}) (zl : ∀ Y, Module (PadicInt ℓ) (Z2 D Y))
      (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k)), IsSurface k f →
    ∀ y : Z2 D (XBar k f),
      (∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k, galZ D (galAct k f σ) y = y) →
      ∃ x : TensorProduct ℤ (D.Pic X) (PadicInt ℓ), cycI k ℓ D zl f x = y := by
  sorry

end ReaderTateC

/-!
## Notes on the reading (reader C)

**Surface.** `IsSurface k f` for `f : X ⟶ Spec k` asks: `Smooth f` and `IsProper f` (Mathlib
`AlgebraicGeometry.Smooth`, `AlgebraicGeometry.IsProper`); projective = there is N and a closed immersion
`i : X ⟶ ProjSpace k N` with `i ≫ ProjSpace.toSpec k N = f`, where `ProjSpace k N = Proj` of the standard
graded polynomial ring over k (Mathlib has no projectivity predicate, so this is written out); dimension 2 =
`topologicalKrullDim X = 2`. Geometric connectedness/integrality is NOT required: the claim is stated for
every surface, so the literal reading includes disconnected ones (the more general reading). Surfaces exist
over every finite field (ℙ²), so the class is non-empty.

**Pic, μ, cohomology, limit, twist, ⊗ℚ_ℓ.** Mathlib has no invertible-sheaf Picard group, no étale
𝔾_m or μ_n as sheaves on the étale site (only `Sheaf.H` for abelian sheaves and the étale topology on
`Scheme`), and no ℤ_ℓ(1). Therefore these are DATA in `MuData`: `Pic Y`, `H2 Y n` (= H²(Y_et, μ_{ℓⁿ}))
as abelian groups, `trans` (x ↦ x^ℓ), `kummer` (Kummer boundary, the only pinned map), pullbacks `pullPic`,
`pullH2`. The axioms are only: transitions commute with Kummer, pullback commutes with trans, and pullback
commutes with Kummer. `Z2 D Y` (= H²(Y, ℤ_ℓ(1))) is the inverse limit, built as the subgroup of ∏ H2 Y n of
compatible families; ⊗ℚ_ℓ is `TensorProduct ℤ _ (Padic ℓ)`. The ℤ_ℓ-module structure on `Z2` is a free
parameter `zl` (integral claim only): nothing ties it to the inverse-limit structure.

**Galois action and invariants.** Gal(k̄/k) = `AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k` (equal to the
absolute Galois group for finite k, which is perfect). `galSpec σ = Spec.map σ`; `galAct f σ` is the
`pullback.map` on X_k̄ = X ×_k Spec k̄ acting on the second factor (proof obligation discharged). Its
action on H² is `galZ`, pullback along galAct. Invariants: "fixed by all σ" (equivalent to Frobenius-fixed
for finite k, by density of the Frobenius in the profinite group).

**Cycle class.** `cyc`: p ↦ (kummer X̄ n (pullback to X̄ of p))_n, a homomorphism into H²(X̄, ℤ_ℓ(1)) (not
into the invariants; invariance is a hypothesis of the claims, which is the correct direction: surjectivity
onto invariants). Rational: `TensorProduct.map (cyc).toIntLinearMap id`. Integral: `cycI`, the ℤ_ℓ-linear
extension written as `TensorProduct.lift` of (p, a) ↦ a • cyc p (ℤ-bilinear; surjectivity of this map
onto invariants is the same as ℤ_ℓ-span of cyc(Pic) containing the invariants).

**Quantifiers.** ∀ finite field k (`Type u`, `[Finite k]`), ∀ prime ℓ (`Fact ℓ.Prime`) with
`ringChar k ≠ ℓ` (so ℓ = char k is excluded by hypothesis, not by junk), ∀ data D : MuData, ∀ X, f with
`IsSurface k f`, ∀ invariant y, ∃ preimage.

**Junk values and why the claims are not trivially true — and where they are weak.**
- The claims are quantified over ALL `MuData`, so they are only as strong as the axioms. Degenerate data
  (e.g. `H2 := fun _ _ => PUnit`, or all groups zero) make invariants trivial and the claims true
  vacuously. This is the main defect of this reading: the structure does NOT pin étale cohomology, Pic or
  the Galois action to their real meanings. A faithful reading would need Milne's axioms for étale
  cohomology with Kummer sequence, Gm-cohomology = Pic, and the ℤ_ℓ-module structure of the limit.
- The invariants are not built by construction as a subgroup; they are a hypothesis on y, so no
  "invariants = whole group" trivialization arises from the formalization itself.
- `cyc` is not zero by construction (it is built from kummer); cycI is defined via `TensorProduct.lift` and
  not zero by construction.
- `Smooth`, `IsProper`, `IsClosedImmersion` and `topologicalKrullDim` are Mathlib's; the projectivity
  condition is a genuine existential over closed immersions into ℙ^N_k, so the surface class is non-empty
  and not junk.
- `topologicalKrullDim X = 2` is the Krull dimension of the underlying space; for a surface over a field
  this is the correct dimension (no junk `⊥`/`⊤` value arises since X is nonempty of dim 2).
- Mathlib notions used: `Proj`, `Proj.toSpecZero`, `Spec.map`, `pullback`, `pullback.map`,
  `AlgebraicClosure`, `AlgEquiv`, `PadicInt`, `Padic`, `TensorProduct`, `LinearMap.mk₂`, `Int.cast_smul_eq_zsmul`.
  Not opened: any Tate/Picard/CycleClass/Kummer/ElladicCohomology file.
-/

noncomputable section
namespace RefC
open ReaderTateC

def badD (ℓ : ℕ) [Fact ℓ.Prime] : MuData.{0} where
  Pic _ := PUnit
  instPic _ := inferInstance
  H2 _ _ := ULift.{0} (Padic ℓ)
  instH2 _ _ := inferInstance
  trans _ _ := AddMonoidHom.id _
  kummer _ _ := 0
  kummer_trans _ _ _ := rfl
  pullPic _ := AddMonoidHom.id _
  pullH2 _ _ := AddMonoidHom.id _
  pull_trans _ _ _ := rfl
  kummer_natural _ _ _ := rfl

variable (k : Type) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] (h : ringChar k ≠ ℓ)
  (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k)) (hX : IsSurface k f)

def one (Y : Scheme.{0}) : Z2 (badD ℓ) Y := ⟨fun _ => ULift.up (1 : Padic ℓ), fun _ => rfl⟩

def sub (Y : Scheme.{0}) : Submodule (PadicInt ℓ) (ℕ → ULift.{0} (Padic ℓ)) where
  carrier := {x | ∀ n, x (n+1) = x n}
  add_mem' ha hb n := by simp [ha n, hb n]
  zero_mem' n := rfl
  smul_mem' c x hx n := by simp [hx n]

instance zl (Y : Scheme.{0}) : Module (PadicInt ℓ) (Z2 (badD ℓ) Y) :=
  inferInstanceAs (Module (PadicInt ℓ) (sub ℓ Y))

include h hX in
theorem integral_false (H : type_of% @reading_tate_integral.{0}) : False := by
  obtain ⟨x, hx⟩ := H k ℓ h (badD ℓ) (zl ℓ) X f hX (one ℓ _) (fun σ => rfl)
  have hx0 : x = 0 := by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul p a =>
      have : p = (0 : PUnit) := rfl
      rw [this]; exact TensorProduct.zero_tmul _ _
    | add a b _ _ => exact Subsingleton.elim (α := TensorProduct ℤ PUnit (PadicInt ℓ)) _ _
  rw [hx0, map_zero] at hx
  have := congrArg (fun z : Z2 (badD ℓ) (XBar k f) => (z.1 0 : ULift (Padic ℓ)).down) hx
  exact zero_ne_one (α := Padic ℓ) this

include h hX in
theorem rational_false (H : type_of% @reading_tate_rational.{0}) : False := by
  obtain ⟨x, hx⟩ := H k ℓ h (badD ℓ) X f hX (one ℓ _ ⊗ₜ[ℤ] (1 : Padic ℓ)) (fun σ => rfl)
  have : Subsingleton (TensorProduct ℤ ((badD ℓ).Pic X) (Padic ℓ)) := by
    refine subsingleton_of_forall_eq 0 (fun x => ?_)
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul p a =>
      have : p = (0 : PUnit) := rfl
      rw [this]; exact TensorProduct.zero_tmul _ _
    | add a b ha hb => rw [ha, hb, add_zero]
  rw [Subsingleton.elim x 0, map_zero] at hx
  let φ : Z2 (badD ℓ) (XBar k f) →+ Padic ℓ :=
    { toFun := fun z => (z.1 0 : ULift (Padic ℓ)).down, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have := congrArg (TensorProduct.lift ((LinearMap.mul ℤ (Padic ℓ)).comp φ.toIntLinearMap)) hx
  rw [map_zero, TensorProduct.lift.tmul] at this
  change (0 : Padic ℓ) = 1 * 1 at this
  rw [mul_one] at this
  exact zero_ne_one this

#print axioms integral_false
#print axioms rational_false
end RefC
