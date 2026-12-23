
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
