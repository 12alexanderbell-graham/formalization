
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
