import Closure.UnivTateBId

/-!
# O176 TateDivisorsSurface, reader B: `pullH` and `Tl` along an ISOMORPHISM of schemes, at every universe
(run 2026-12-26T0227Z)

Mathlib and reader B only. From `UnivTateBInv.pullH_comp`, `pullH_comp_mu` (functoriality) and
`UnivTateBId.pullH_id`, `pullH_id_mu` (identity):

* **`pullHIso e m`**: `Hᵐ(Z, 𝔾_m) ≃+ Hᵐ(Y, 𝔾_m)` for `e : Y ≅ Z` (forward map reader B's `pullH e.hom (gmMap e.hom)`);
* **`pullHIsoMu e N m`**: the same for `μ_N`; `h2Iso`: `H²(Z, μ_{ℓⁿ}) ≃ₗ[ℤ_ℓ] H²(Y, μ_{ℓⁿ})`;
* **`tlIso e ℓ`**: reader B's `Tl Z ℓ ≃ₗ[ℤ_ℓ] Tl Y ℓ`, levelwise `pullH e.hom (muMap e.hom ℓⁿ)` (`tlIso_apply`).

`tlIso` is built by `subEquiv` (a linear equivalence restricted to submodules it maps onto each other, proved over
variables): run 2026-12-26T0227Z found that building such an equivalence field by field at reader B's concrete
`Tl` makes the KERNEL unfold the inverse laws into reader B's `Ext` groups (8 GB, killed; `UnivTlEquiv`).
`subEquiv` is the same construction as `UnivTlLift.subEquiv` (repeated so that this module imports reader B and
Mathlib only).
-/

open CategoryTheory Limits AlgebraicGeometry Opposite Abelian

universe u

namespace UnivTateBIsoH

noncomputable section

section General

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

/-- A linear equivalence mapping `p` into `q`, whose inverse maps `q` into `p`, restricts to `p ≃ₗ q`. -/
def subEquiv (e : M ≃ₗ[R] N) (p : Submodule R M) (q : Submodule R N) (h1 : ∀ x ∈ p, e x ∈ q)
    (h2 : ∀ y ∈ q, e.symm y ∈ p) : p ≃ₗ[R] q where
  toFun a := ⟨e a.1, h1 a.1 a.2⟩
  invFun b := ⟨e.symm b.1, h2 b.1 b.2⟩
  left_inv a := Subtype.ext (e.symm_apply_apply a.1)
  right_inv b := Subtype.ext (e.apply_symm_apply b.1)
  map_add' a b := Subtype.ext (e.map_add a.1 b.1)
  map_smul' z a := Subtype.ext (e.map_smul z a.1)

theorem subEquiv_apply (e : M ≃ₗ[R] N) (p : Submodule R M) (q : Submodule R N) (h1 : ∀ x ∈ p, e x ∈ q)
    (h2 : ∀ y ∈ q, e.symm y ∈ p) (a : p) : (subEquiv e p q h1 h2 a : N) = e a := rfl

end General

variable {Y Z : Scheme.{u}} (e : Y ≅ Z)

/-- **Reader B's `pullH` along an isomorphism is an additive equivalence** (𝔾_m coefficients). -/
def pullHIso (m : ℕ) : ReaderTateB.Hn Z (ReaderTateB.Gm Z) m ≃+ ReaderTateB.Hn Y (ReaderTateB.Gm Y) m where
  toFun := ReaderTateB.pullH e.hom (ReaderTateB.gmMap e.hom) m
  invFun := ReaderTateB.pullH e.inv (ReaderTateB.gmMap e.inv) m
  left_inv y := (UnivTateBInv.pullH_comp e.inv e.hom m y).trans (by
    rw [e.inv_hom_id]
    exact UnivTateBId.pullH_id Z m y)
  right_inv y := (UnivTateBInv.pullH_comp e.hom e.inv m y).trans (by
    rw [e.hom_inv_id]
    exact UnivTateBId.pullH_id Y m y)
  map_add' := map_add _

theorem pullHIso_apply (m : ℕ) (y : ReaderTateB.Hn Z (ReaderTateB.Gm Z) m) :
    pullHIso e m y = ReaderTateB.pullH e.hom (ReaderTateB.gmMap e.hom) m y := rfl

/-- **Reader B's `pullH` along an isomorphism is an additive equivalence** (`μ_N` coefficients). -/
def pullHIsoMu (N m : ℕ) :
    ReaderTateB.Hn Z (ReaderTateB.mu Z N) m ≃+ ReaderTateB.Hn Y (ReaderTateB.mu Y N) m where
  toFun := ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom N) m
  invFun := ReaderTateB.pullH e.inv (ReaderTateB.muMap e.inv N) m
  left_inv y := (UnivTateBInv.pullH_comp_mu e.inv e.hom N m y).trans (by
    rw [e.inv_hom_id]
    exact UnivTateBId.pullH_id_mu Z N m y)
  right_inv y := (UnivTateBInv.pullH_comp_mu e.hom e.inv N m y).trans (by
    rw [e.hom_inv_id]
    exact UnivTateBId.pullH_id_mu Y N m y)
  map_add' := map_add _

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- `H²(Z, μ_{ℓⁿ}) ≃ₗ[ℤ_ℓ] H²(Y, μ_{ℓⁿ})` for reader B's `ℤ_ℓ`-module structure. -/
def h2Iso (n : ℕ) : ReaderTateB.H2 Z ℓ n ≃ₗ[ℤ_[ℓ]] ReaderTateB.H2 Y ℓ n where
  toFun := pullHIsoMu e (ℓ ^ n) 2
  invFun := (pullHIsoMu e (ℓ ^ n) 2).symm
  left_inv := (pullHIsoMu e (ℓ ^ n) 2).left_inv
  right_inv := (pullHIsoMu e (ℓ ^ n) 2).right_inv
  map_add' := (pullHIsoMu e (ℓ ^ n) 2).map_add
  map_smul' := fun z x => by
    change pullHIsoMu e (ℓ ^ n) 2 (z • x) = z • pullHIsoMu e (ℓ ^ n) 2 x
    rw [ReaderTateB.smul_eq_val, ReaderTateB.smul_eq_val, map_nsmul]

/-- Levelwise `h2Iso`. -/
def piIso : (∀ n, ReaderTateB.H2 Z ℓ n) ≃ₗ[ℤ_[ℓ]] (∀ n, ReaderTateB.H2 Y ℓ n) :=
  LinearEquiv.piCongrRight fun n => h2Iso e ℓ n

theorem mem_iso (x : ∀ n, ReaderTateB.H2 Z ℓ n) (hx : x ∈ ReaderTateB.Tl Z ℓ) :
    piIso e ℓ x ∈ ReaderTateB.Tl Y ℓ := by
  show ∀ n, Sheaf.H.map (ReaderTateB.trans Y ℓ n) 2
      (ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ (n + 1))) 2 (x (n + 1))) =
    ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2 (x n)
  intro n
  rw [← ReaderTateB.pullH_natural e.hom _ _ _ _ (ReaderTateB.muMap_trans e.hom ℓ n)]
  exact congrArg _ (hx n)

theorem mem_iso_symm (y : ∀ n, ReaderTateB.H2 Y ℓ n) (hy : y ∈ ReaderTateB.Tl Y ℓ) :
    (piIso e ℓ).symm y ∈ ReaderTateB.Tl Z ℓ := by
  show ∀ n, Sheaf.H.map (ReaderTateB.trans Z ℓ n) 2
      (ReaderTateB.pullH e.inv (ReaderTateB.muMap e.inv (ℓ ^ (n + 1))) 2 (y (n + 1))) =
    ReaderTateB.pullH e.inv (ReaderTateB.muMap e.inv (ℓ ^ n)) 2 (y n)
  intro n
  rw [← ReaderTateB.pullH_natural e.inv _ _ _ _ (ReaderTateB.muMap_trans e.inv ℓ n)]
  exact congrArg _ (hy n)

/-- **Reader B's `Tl` along an isomorphism of schemes**, levelwise `pullH e.hom (muMap e.hom ℓⁿ)`. -/
def tlIso : ReaderTateB.Tl Z ℓ ≃ₗ[ℤ_[ℓ]] ReaderTateB.Tl Y ℓ :=
  subEquiv (piIso e ℓ) (ReaderTateB.Tl Z ℓ) (ReaderTateB.Tl Y ℓ) (mem_iso e ℓ) (mem_iso_symm e ℓ)

theorem tlIso_apply (a : ReaderTateB.Tl Z ℓ) (n : ℕ) :
    (tlIso e ℓ a : ∀ n, ReaderTateB.H2 Y ℓ n) n =
      ReaderTateB.pullH e.hom (ReaderTateB.muMap e.hom (ℓ ^ n)) 2 ((a : ∀ n, ReaderTateB.H2 Z ℓ n) n) :=
  congrFun (subEquiv_apply (piIso e ℓ) _ _ (mem_iso e ℓ) (mem_iso_symm e ℓ) a) n

end

end UnivTateBIsoH

#print axioms UnivTateBIsoH.pullHIso
#print axioms UnivTateBIsoH.tlIso
#print axioms UnivTateBIsoH.tlIso_apply
