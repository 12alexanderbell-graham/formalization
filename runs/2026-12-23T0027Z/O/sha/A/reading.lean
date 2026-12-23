import Mathlib

/-!
# Blind reading A of the `ShaFiniteness` claim

For every elliptic curve `E` over `ℚ`, the Tate–Shafarevich group
`Ш(E/ℚ) = ker (H¹(ℚ, E) → ∏_v H¹(ℚ_v, E))` is finite.

Every notion below (H¹, the Galois action on points, the restriction maps, Ш) is written here
from the textbook definition; only general Mathlib notions are used.
-/

namespace ReaderShaA

open WeierstrassCurve

/-! ## 1. Continuous H¹ by explicit cocycles -/

section Cohomology

variable (G : Type*) [Group G] [TopologicalSpace G] (M : Type*) [AddCommGroup M]
  (ρ : G → M →+ M)

/-- `f : G → M` is continuous for the given topology on `G` and the *discrete* topology `⊥`
on `M`. -/
def ContDisc {G M : Type*} [TopologicalSpace G] (f : G → M) : Prop :=
  @Continuous G M _ ⊥ f

/-- Continuous 1-cocycles (crossed homomorphisms) `f (σ τ) = f σ + σ • f τ`, with `σ • m = ρ σ m`,
continuous from the topology of `G` to the discrete topology on `M`. -/
def cocycles : AddSubgroup (G → M) where
  carrier := {f | (∀ σ τ : G, f (σ * τ) = f σ + ρ σ (f τ)) ∧ ContDisc f}
  zero_mem' := ⟨fun σ τ => by simp, @continuous_const _ _ _ ⊥ _⟩
  add_mem' := by
    rintro f g ⟨hf, hfc⟩ ⟨hg, hgc⟩
    refine ⟨fun σ τ => ?_, ?_⟩
    · simp only [Pi.add_apply, hf, hg, map_add]; abel
    · letI : TopologicalSpace M := ⊥
      haveI : DiscreteTopology M := ⟨rfl⟩
      exact Continuous.add (M := M) hfc hgc
  neg_mem' := by
    rintro f ⟨hf, hfc⟩
    refine ⟨fun σ τ => ?_, ?_⟩
    · simp only [Pi.neg_apply, hf, map_neg]; abel
    · letI : TopologicalSpace M := ⊥
      haveI : DiscreteTopology M := ⟨rfl⟩
      exact Continuous.neg (G := M) hfc

/-- 1-coboundaries `σ ↦ σ • m - m`. -/
def coboundaries : AddSubgroup (G → M) where
  carrier := {f | ∃ m : M, ∀ σ, f σ = ρ σ m - m}
  zero_mem' := ⟨0, fun σ => by simp⟩
  add_mem' := by
    rintro f g ⟨m, hm⟩ ⟨n, hn⟩
    exact ⟨m + n, fun σ => by simp only [Pi.add_apply, hm, hn, map_add]; abel⟩
  neg_mem' := by
    rintro f ⟨m, hm⟩
    exact ⟨-m, fun σ => by simp only [Pi.neg_apply, hm, map_neg]; abel⟩

/-- `H¹(G, M)` = continuous cocycles modulo the coboundaries (among them). -/
abbrev H1 : Type _ :=
  cocycles G M ρ ⧸ (coboundaries G M ρ).addSubgroupOf (cocycles G M ρ)

end Cohomology

/-! ## 2. Galois cohomology of the points of `E` -/

section Galois

open scoped Classical

variable (W : WeierstrassCurve ℚ)

/-- `E(Ω)` for a field `Ω` containing `ℚ`: affine nonsingular points of the base change plus the
point at infinity, with Mathlib's group law. -/
abbrev Pts (Ω : Type*) [Field Ω] [Algebra ℚ Ω] : Type _ :=
  (W.toAffine.baseChange Ω).Point

/-- An element of `Gal(K̄/K)` seen as a `K`-automorphism of `K̄ = AlgebraicClosure K`. -/
def galEquiv {K : Type*} [Field K] (σ : Field.absoluteGaloisGroup K) :
    AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ

variable (K : Type*) [Field K] [Algebra ℚ (AlgebraicClosure K)]

/-- The action of `Gal(K̄/K)` on `E(K̄)`: apply `σ` to the coordinates. -/
noncomputable def galAct :
    Field.absoluteGaloisGroup K → Pts W (AlgebraicClosure K) →+ Pts W (AlgebraicClosure K) :=
  fun σ => Affine.Point.map (W' := W.toAffine) (S := ℚ)
    (RingHom.toRatAlgHom ((galEquiv σ).toRingEquiv.toRingHom))

/-- `H¹(K, E) = H¹(Gal(K̄/K), E(K̄))`, continuous cohomology. -/
abbrev H1Gal : Type _ :=
  H1 (Field.absoluteGaloisGroup K) (Pts W (AlgebraicClosure K)) (galAct W K)

/-- A fixed `ℚ`-embedding `ι : ℚ̄ → K̄` (exists since `ℚ̄/ℚ` is algebraic and `K̄` is algebraically
closed). -/
noncomputable def emb : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure K := IsAlgClosed.lift

/-- `K̄` as a `ℚ̄`-algebra via `ι`. -/
noncomputable abbrev embAlgebra : Algebra (AlgebraicClosure ℚ) (AlgebraicClosure K) :=
  (emb K).toRingHom.toAlgebra

variable [Algebra ℚ K]

/-- The `ℚ`-algebra structures on `ℚ̄` and `K̄` used by Mathlib's `mapOfAlgebra` (those of
`AlgebraicClosure.instAlgebra`); they only enter the construction of `res`. -/
noncomputable abbrev algQbar : Algebra ℚ (AlgebraicClosure ℚ) :=
  @AlgebraicClosure.instAlgebra ℚ _ ℚ _ (Algebra.id ℚ)

noncomputable abbrev algKbar : Algebra ℚ (AlgebraicClosure K) :=
  @AlgebraicClosure.instAlgebra K _ ℚ _ ‹Algebra ℚ K›

theorem tower :
    @IsScalarTower ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) (algQbar).toSMul
      (embAlgebra K).toSMul (algKbar K).toSMul :=
  @IsScalarTower.of_algebraMap_eq ℚ (AlgebraicClosure ℚ) (AlgebraicClosure K) _ _ _
    algQbar (embAlgebra K) (algKbar K) (fun x => by
      rw [eq_ratCast (@algebraMap ℚ (AlgebraicClosure K) _ _ (algKbar K)) x,
        eq_ratCast (@algebraMap ℚ (AlgebraicClosure ℚ) _ _ algQbar) x, map_ratCast])

/-- The restriction `Gal(K̄/K) → Gal(ℚ̄/ℚ)`, `σ ↦ ι⁻¹ ∘ σ ∘ ι` (Mathlib's `mapOfAlgebra` for the
square `ℚ → K`, `ι : ℚ̄ → K̄`); a continuous homomorphism for the Krull topologies. -/
noncomputable def res : Field.absoluteGaloisGroup K →ₜ* Field.absoluteGaloisGroup ℚ :=
  @Field.absoluteGaloisGroup.mapOfAlgebra ℚ K _ _ _ (embAlgebra K) (tower K)

theorem emb_res (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure ℚ) :
    emb K (galEquiv (res K σ) x) = galEquiv σ (emb K x) := by
  letI := embAlgebra K
  letI := algQbar
  letI := algKbar K
  haveI := tower K
  exact AlgEquiv.restrictNormal_commutes (AlgEquiv.restrictScalarsHom ℚ σ) (AlgebraicClosure ℚ) x

/-- `ι_* : E(ℚ̄) → E(K̄)` is equivariant along `res`. -/
theorem map_emb_galAct (σ : Field.absoluteGaloisGroup K) (P : Pts W (AlgebraicClosure ℚ)) :
    Affine.Point.map (emb K) (galAct W ℚ (res K σ) P) =
      galAct W K σ (Affine.Point.map (emb K) P) := by
  simp only [galAct]
  rw [Affine.Point.map_map, Affine.Point.map_map]
  have h : (emb K).comp (RingHom.toRatAlgHom ((galEquiv (res K σ)).toRingEquiv.toRingHom)) =
      (RingHom.toRatAlgHom ((galEquiv σ).toRingEquiv.toRingHom)).comp (emb K) :=
    AlgHom.ext fun x => emb_res K σ x
  rw [h]

/-- On functions: `f ↦ (σ ↦ ι_* (f (res σ)))`. -/
noncomputable def resHom :
    (Field.absoluteGaloisGroup ℚ → Pts W (AlgebraicClosure ℚ)) →+
      (Field.absoluteGaloisGroup K → Pts W (AlgebraicClosure K)) where
  toFun f := fun σ => Affine.Point.map (emb K) (f (res K σ))
  map_zero' := by funext σ; simp
  map_add' f g := by funext σ; simp

theorem resHom_cocycles :
    cocycles _ _ (galAct W ℚ) ≤ (cocycles _ _ (galAct W K)).comap (resHom W K) := by
  rintro f ⟨hf, hfc⟩
  refine ⟨fun σ τ => ?_, ?_⟩
  · simp only [resHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, hf, map_add,
      map_emb_galAct]
  · letI : TopologicalSpace (Pts W (AlgebraicClosure ℚ)) := ⊥
    letI : TopologicalSpace (Pts W (AlgebraicClosure K)) := ⊥
    haveI : DiscreteTopology (Pts W (AlgebraicClosure ℚ)) := ⟨rfl⟩
    haveI : DiscreteTopology (Pts W (AlgebraicClosure K)) := ⟨rfl⟩
    have hfc' : Continuous f := hfc
    show Continuous fun σ => Affine.Point.map (emb K) (f (res K σ))
    exact continuous_of_discreteTopology.comp (hfc'.comp (res K).continuous)

theorem resHom_coboundaries :
    coboundaries _ _ (galAct W ℚ) ≤ (coboundaries _ _ (galAct W K)).comap (resHom W K) := by
  rintro f ⟨m, hm⟩
  refine ⟨Affine.Point.map (emb K) m, fun σ => ?_⟩
  show Affine.Point.map (emb K) (f (res K σ)) = _
  rw [hm, map_sub, map_emb_galAct]

/-- Restriction on cocycles. -/
noncomputable def resCocycles :
    cocycles _ _ (galAct W ℚ) →+ cocycles _ _ (galAct W K) :=
  ((resHom W K).comp (cocycles _ _ (galAct W ℚ)).subtype).codRestrict _
    (fun f => resHom_cocycles W K f.2)

/-- The localization map `H¹(ℚ, E) → H¹(K, E)`. -/
noncomputable def locRes : H1Gal W ℚ →+ H1Gal W K :=
  QuotientAddGroup.map _ _ (resCocycles W K) (by
    intro f hf
    rw [AddSubgroup.mem_comap, AddSubgroup.mem_addSubgroupOf]
    rw [AddSubgroup.mem_addSubgroupOf] at hf
    exact resHom_coboundaries W K hf)

end Galois

/-! ## 3. Ш and the claim -/

open scoped Classical

instance factPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- `H¹(ℚ, E) → H¹(ℝ, E) × ∏_p H¹(ℚ_p, E)`: all places of `ℚ` (the real place, every prime). -/
noncomputable def locResAll (W : WeierstrassCurve ℚ) :
    H1Gal W ℚ →+ H1Gal W ℝ × ((p : Nat.Primes) → H1Gal W ℚ_[p]) :=
  (locRes W ℝ).prod (AddMonoidHom.pi fun p => locRes W ℚ_[p])

/-- The Tate–Shafarevich group `Ш(E/ℚ)`. -/
noncomputable def Sha (W : WeierstrassCurve ℚ) : AddSubgroup (H1Gal W ℚ) :=
  (locResAll W).ker

theorem reading_sha_finite :
    ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (Sha E) := sorry

/-!
## Choices and justification

**H¹.** Written by hand, not Mathlib's `groupCohomology`: `H1 G M ρ` is the quotient of the
additive group of continuous 1-cocycles `f : G → M` (`f (σ τ) = f σ + σ • f τ`) by the
1-coboundaries `σ ↦ σ • m - m` lying among them. Continuity (`ContDisc`) is for the Krull
topology on `G = Field.absoluteGaloisGroup K` (Mathlib's instance on `AlgebraicClosure K ≃ₐ[K] …`)
and the discrete topology `⊥` on `M = E(K̄)`. The coboundary condition is algebraic (no
continuity imposed separately; every coboundary into a discrete Galois module is continuous
anyway). `H¹(K, E) := H1 (Gal(K̄/K)) E(K̄) galAct` with `K̄ = AlgebraicClosure K`, where `galAct σ`
applies `σ` to coordinates (`WeierstrassCurve.Affine.Point.map` of `σ` viewed as a `ℚ`-algebra
map). The group law on points is Mathlib's (`open scoped Classical` supplies `DecidableEq`).

**Local fields and points.** The places of `ℚ` are the real place and every prime: `ℚ_∞ = ℝ`
(Lean `ℝ`) and `ℚ_p = ℚ_[p]` (Lean `Padic p`) for every `p : Nat.Primes`. Algebraic closures are
Mathlib's `AlgebraicClosure ℝ` (≅ ℂ) and `AlgebraicClosure ℚ_[p]`. Local points
`E(ℚ̄_v) = (E.toAffine.baseChange (AlgebraicClosure ℚ_v)).Point` (point at infinity included).

**Maps.** For each `v` a fixed `ℚ`-embedding `ι = emb K : ℚ̄ →ₐ[ℚ] K̄` (`IsAlgClosed.lift`).
`Gal(K̄/K) → Gal(ℚ̄/ℚ)` is `res K = Field.absoluteGaloisGroup.mapOfAlgebra ℚ K` for the algebra
structure `ℚ̄ → K̄` given by `ι`: restrict scalars to `ℚ`, then restrict to the normal subfield
`ι(ℚ̄)`; it is a continuous homomorphism and satisfies `ι ∘ res σ = σ ∘ ι` (`emb_res`).
`E(ℚ̄) → E(K̄)` is `Point.map ι`. The local map on H¹ is `[f] ↦ [σ ↦ ι_* (f (res σ))]`; we
*prove* that it sends continuous cocycles to continuous cocycles and coboundaries to coboundaries
(`resHom_cocycles`, `resHom_coboundaries`, via the equivariance `map_emb_galAct`), so it is an
honest group homomorphism `locRes : H¹(ℚ, E) →+ H¹(K, E)`. Any other `ℚ`-embedding is
`ι' = ι ∘ g` with `g ∈ Gal(ℚ̄/ℚ)` (both have image the algebraic closure of `ℚ` in `K̄`); then
`res' σ = g⁻¹ (res σ) g` and the new local map is the old one precomposed with the action of `g`
on `H¹(ℚ, E)` (conjugation on the group, `g_*` on points), which is the identity on `H¹`; hence the
kernel `Ш` does not depend on the choice (standard fact; not proved here). The two `ℚ`-algebra
structures that Mathlib puts on `AlgebraicClosure _` (`instAlgebra` and `DivisionRing.toRatAlgebra`)
are reconciled in `tower` via `eq_ratCast`; any two `ℚ`-algebra structures on a field agree.

**Ш.** `Sha E = ker (locResAll E)`, with
`locResAll = locRes ℝ × ∏_{p : Nat.Primes} locRes ℚ_[p] : H¹(ℚ,E) →+ H¹(ℝ,E) × ∏_p H¹(ℚ_p,E)`,
an `AddSubgroup` of `H¹(ℚ, E)`; the claim is `Finite ↥(Sha E)`.

**Quantifier.** `∀ E : WeierstrassCurve ℚ, E.IsElliptic → …`: general Weierstrass form
`y² + a₁xy + a₃y = x³ + a₂x² + a₄x + a₆` with rational coefficients, and `IsElliptic` means
`IsUnit Δ`, i.e. `Δ ≠ 0` over the field `ℚ`. Every elliptic curve over `ℚ` has such a model, and
Ш is an isomorphism invariant, so this is exactly the claim (short form would also suffice up to
isomorphism, but the general form is more literal).

**Junk values.** The index set of places is the real place plus `Nat.Primes` (infinite, nonempty).
`H¹(ℚ, E)` is a genuine quotient of continuous cocycles (it is infinite for every `E`), not a
subsingleton by construction; the points
type is Mathlib's honest `Point` (with `0` at infinity). Each local map is the real restriction
map built from a genuine embedding `ι`, not the zero map, so the kernel is not trivially all of
`H¹(ℚ, E)` (which is infinite); nor is it trivially `0`. `Finite` is applied to the subgroup
`↥(Sha E)`, a type of classes, not to a `Prop` or a subsingleton. The definitions do not use
`IsElliptic` (they make sense for any Weierstrass curve); the hypothesis only restricts the claim.
-/

end ReaderShaA
