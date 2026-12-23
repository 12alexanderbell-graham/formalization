import Mathlib

/-!
Blind reading C of the claim "Ш(E/ℚ) is finite for every elliptic curve E/ℚ".
All definitions are written from the textbook definition in the brief.
-/

open scoped Classical

namespace ReaderShaC

noncomputable section

variable (W : WeierstrassCurve ℚ) [W.IsElliptic]

/-- E(K̄) for a field K over ℚ: the affine nonsingular points (with 0) of the base change
of W to an algebraic closure of K. Abbreviation only. -/
abbrev Pts (K : Type) [Field K] [Algebra ℚ K] : Type :=
  WeierstrassCurve.Affine.Point (W.baseChange (AlgebraicClosure K))

/-- Element of Gal(K̄/K) as an algebra equivalence. -/
def galEquiv {K : Type} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

/-- Galois action of σ ∈ Gal(K̄/K) on E(K̄), via the group homomorphism `Point.map`. -/
def galAct {K : Type} [Field K] [Algebra ℚ K] (σ : Field.absoluteGaloisGroup K) :
    Pts W K →+ Pts W K :=
  WeierstrassCurve.Affine.Point.map (W' := W) (galEquiv σ).toAlgHom

/-- Decomposition map Gal(L̄/L) → Gal(ℚ̄/ℚ) attached to an embedding ι : ℚ̄ → L̄ over ℚ. The
embedding is the ℚ-algebra structure `Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)` together
with `IsScalarTower ℚ _ _`; `ι` is recovered as `IsScalarTower.toAlgHom`. The map is Mathlib's
`mapOfAlgebra`, continuous for the Krull topologies. -/
def decomp {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)] :
    Field.absoluteGaloisGroup L →ₜ* Field.absoluteGaloisGroup ℚ :=
  Field.absoluteGaloisGroup.mapOfAlgebra ℚ L

/-- A class f : Gal(ℚ̄/ℚ) → E(ℚ̄) is locally trivial at the place L (L = ℝ or ℚ_p) iff its
restriction g ↦ ι_*(f(decomp g)) is a coboundary in E(L̄), where ι_* = `Point.map ι` and
ι = `IsScalarTower.toAlgHom ℚ ℚ̄ L̄`. -/
def LocTriv {L : Type} [Field L] [Algebra ℚ L]
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L)]
    (f : Field.absoluteGaloisGroup ℚ → Pts W ℚ) : Prop :=
  ∃ P : Pts W L, ∀ g : Field.absoluteGaloisGroup L,
    WeierstrassCurve.Affine.Point.map (W' := W)
        (IsScalarTower.toAlgHom ℚ (AlgebraicClosure ℚ) (AlgebraicClosure L))
        (f (decomp (L := L) g)) =
      galAct W g P - P

/-- Continuous (discrete topology on E(ℚ̄)) 1-cocycles for the left action of Gal(ℚ̄/ℚ). -/
def IsCocycle (f : Field.absoluteGaloisGroup ℚ → Pts W ℚ) : Prop :=
  (∀ σ τ : Field.absoluteGaloisGroup ℚ, f (σ * τ) = f σ + galAct W σ (f τ)) ∧
    ∀ P : Pts W ℚ, IsOpen (f ⁻¹' {P})

/-- The group of continuous 1-cocycles Z¹(Gal(ℚ̄/ℚ), E(ℚ̄)). -/
def Z1 := {f : Field.absoluteGaloisGroup ℚ → Pts W ℚ // IsCocycle W f}

/-- Coboundary equivalence: f ~ g iff g σ = f σ + (σP - P) for some P ∈ E(ℚ̄). -/
instance cocycleSetoid : Setoid (Z1 W) where
  r f g := ∃ P : Pts W ℚ, ∀ σ, g.1 σ = f.1 σ + (galAct W σ P - P)
  iseqv := by
    refine ⟨fun f => ⟨0, fun σ => ?_⟩, fun {f g} h => ?_, fun {f g h} hfg hgh => ?_⟩
    · simp
    · obtain ⟨P, hP⟩ := h
      refine ⟨-P, fun σ => ?_⟩
      rw [hP σ, map_neg]
      abel
    · obtain ⟨P, hP⟩ := hfg
      obtain ⟨Q, hQ⟩ := hgh
      refine ⟨P + Q, fun σ => ?_⟩
      rw [hQ σ, hP σ, map_add]
      abel

/-- H¹(ℚ, E) = Z¹ / B¹ (continuous cocycles modulo coboundaries). -/
def H1 := Quotient (cocycleSetoid W)

/-- Ш(E/ℚ) as the set of classes c ∈ H¹(ℚ,E) having a representative cocycle f whose restriction
is a coboundary at the real place and at every prime p (kernel of H¹(ℚ,E) → ∏_v H¹(ℚ_v,E), as a
set). The real-place embedding is the instance pair given as binders; at each prime p the
embedding is quantified over (so the condition holds for every choice of embedding). -/
def Sha
    [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
    [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)] : Set (H1 W) :=
  {c | ∃ f : Z1 W, c = Quotient.mk (cocycleSetoid W) f ∧ LocTriv (L := ℝ) W f.1 ∧
    ∀ (p : ℕ) [Fact p.Prime] [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure (Padic p))],
      LocTriv (L := Padic p) W f.1}

/-- The claim: for every elliptic curve over ℚ (general Weierstrass form, Δ a unit) and every
choice of embedding ℚ̄ → ℝ̄ over ℚ, Ш(E/ℚ) is finite. -/
theorem reading_sha_finite :
    ∀ (W : WeierstrassCurve ℚ) [W.IsElliptic]
      [Algebra (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)]
      [IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure ℝ)],
      (Sha W).Finite := by
  sorry

end

end ReaderShaC

/-!
## Justification (reader C)

**H¹.** Own construction, not Mathlib's group cohomology. `Z1 W` is the subtype of functions
f : Gal(ℚ̄/ℚ) → E(ℚ̄) with the cocycle identity f(στ) = f(σ) + σ·f(τ) and continuity: every fibre
f⁻¹{P} is open, i.e. continuity for the Krull topology on the source (`Field.absoluteGaloisGroup`
has the Krull topology) and the discrete topology on E(ℚ̄). `H1 W` is the quotient by
f ~ g ⇔ ∃ P, g σ = f σ + (σP − P) (`cocycleSetoid`, with its equivalence proofs written out).
The Galois action is `Point.map` along σ.toAlgHom, a group homomorphism E(ℚ̄) → E(ℚ̄).

**Local fields and local points.** ℚ_v = ℝ at the real place (`Real`) and ℚ_p = `Padic p` at each
prime p (Fact p.Prime is supplied by the binder). Local points E(ℚ̄_v) = `Pts W L` =
`WeierstrassCurve.Affine.Point (W.baseChange (AlgebraicClosure L))` with L = ℝ or Padic p.

**Maps.** The decomposition map Gal(L̄/L) → Gal(ℚ̄/ℚ) is `Field.absoluteGaloisGroup.mapOfAlgebra ℚ L`
(continuous, Mathlib's construction), where the embedding ι : ℚ̄ → L̄ over ℚ is the instance pair
`Algebra (AlgebraicClosure ℚ) (AlgebraicClosure L)` + `IsScalarTower ℚ _ _`; ι itself is
`IsScalarTower.toAlgHom`. The map E(ℚ̄) → E(L̄) is `Point.map` along ι. The restricted cocycle
is g ↦ ι_*(f(decomp g)). Locally trivial means the restricted cocycle is a coboundary in E(L̄)
(`LocTriv`). Ш is the set of classes c having one representative f that is locally trivial at ℝ
and at every prime (`Sha`). Dependence on the embedding: the theorem quantifies over every
embedding ℚ̄ → ℝ̄ (instance binders), and over every embedding ℚ̄ → ℚ̄_p at each prime
(binders inside `Sha`), so no choice is fixed. Mathematically the local triviality condition does
not depend on the embedding (two embeddings differ by an automorphism of ℚ̄ over ℚ, which conjugates
decomposition groups), so the quantification changes nothing.

**Quantifier over curves.** `W : WeierstrassCurve ℚ` in general Weierstrass form with
`[W.IsElliptic]` (discriminant a unit in ℚ, i.e. nonzero, which is Mathlib's definition). This is
all elliptic curves over ℚ, not only short form ones; short form would give the same set of curves
up to isomorphism, and Ш is an isomorphism invariant.

**Junk values.**
- The conclusion is `Set.Finite` of a set of classes, not `Finite` of a type, so no subsingleton
  collapse can make it trivially true. H1 W is a quotient of Z1 W, not a Mathlib group, so no
  group-theoretic shortcut is available either.
- Sha is not the empty set or a trivial set: it contains the class of the zero cocycle (take P = 0,
  locally trivial everywhere), so it is nonempty; the kernel is not the whole of H¹ because the
  condition is a genuine coboundary condition at every place.
- No index set can be empty: the places are ℝ and the primes p (a `Fact p.Prime` binder), both
  nonempty.
- `IsOpen (f ⁻¹' {P})` is a real constraint (it rules out arbitrary functions), so Z1 is not the
  full function space.
- The statement is `(Sha W).Finite` with a genuine kernel, not a universe-level junk property.

**Compile status.** The file compiles with `lake env lean` against Mathlib of the pin; the only
warning is `declaration uses sorry` at `reading_sha_finite`.
-/
