import Closure.FFBSDPtEquiv
import Closure.FFBSDTateUnique
import OAI.AlgebraicGeometry.FunctionFieldBSD.FrobeniusPolynomials.Division

/-!
# Reader B's `TateData` exists: OpenAI's rational Tate module of `G(L)` is one

Run 2026-12-24T1027Z, O176 FunctionFieldBSD. Reader B states its local factors for EVERY `TateData` (its pinned
`V_ℓ A(L)` with Galois action); `FFBSDTateData.localPoly_eq` showed the choice does not matter. Here one is built
from OpenAI's objects, so reader B's `∀ T` claims are not vacuous and can be evaluated on OpenAI's Tate module:

for a separably closed `L` over `K`, `ℓ` invertible in `K`, OpenAI's abelian variety `G` (`G.AbVar`) whose `Over`-object
is reader B's `AB.X` with the same group, and any group `Γ` acting on `L` over `K`,

* **`tateData`**: `V = Tate.V (G.pt (sL L)) ℓ` (OpenAI's `ℚ_ℓ ⊗ T_ℓ`), `incl = toRat ∘ limEquiv⁻¹ ∘ tateEquiv` on reader
  B's `T_ℓ A(L)`, `ρ r = Tate.map (G.map r)`; finite (OpenAI's `FFPoly.finite_torsion`), injective, spanning, lattice
  (the `ℤ_ℓ`-span of a finite generating set of OpenAI's `T_ℓ`), equivariant (`FFBSDPtEquiv.tateEquiv_act`);
* `tateData_rho`: its `ρ r` is OpenAI's `Tate.map ℓ (G.map (act r))`;
* **`localPoly_eq_tateData`**: every reader-B `TateData` has the local factor of `tateData`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.AlgebraicGeometry.FunctionFieldBSD OAI.NumberTheory.Transcendence.Modularity
open CartesianMonoidalCategory MonoidalCategory Limits

noncomputable section

namespace FFBSDTateExists

open FFBSDPtEquiv

variable {K : Type} [Field K] (G : AGp (Sp K)) (AB : ReaderFFBSDB.AbelianVariety K) (he : G.over = AB.X)
  (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp)
  (ℓ : ℕ) [Fact ℓ.Prime] (L : Type) [Field L] [Algebra K L]

/-- The point type. -/
abbrev P : Type := G.pt (sL (K := K) L)

/-- The reader's inclusion `T_ℓ A(L) → V_ℓ`. -/
def incl : ReaderFFBSDB.TateGroup AB ℓ L →+ Tate.V (P G L) ℓ :=
  ((Tate.tower (P G L) ℓ).toRat.toAddMonoidHom.comp (Tate.limEquiv (P G L) ℓ).symm.toAddMonoidHom).comp
    (tateEquiv G AB he hg L).toAddMonoidHom

theorem incl_apply (x : ReaderFFBSDB.TateGroup AB ℓ L) :
    incl G AB he hg ℓ L x = (Tate.tower (P G L) ℓ).toRat ((Tate.limEquiv (P G L) ℓ).symm (tateEquiv G AB he hg L x)) :=
  rfl

theorem incl_injective : Function.Injective (incl G AB he hg ℓ L) :=
  (Tate.toRat_injective (P G L) ℓ).comp ((Tate.limEquiv (P G L) ℓ).symm.injective.comp
    (tateEquiv G AB he hg L).injective)

theorem range_incl : Set.range (incl G AB he hg ℓ L) = Set.range (Tate.tower (P G L) ℓ).toRat := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨(tateEquiv G AB he hg L).symm (Tate.limEquiv (P G L) ℓ t), ?_⟩
    rw [incl_apply, AddEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]

theorem incl_spans : Submodule.span ℚ_[ℓ] (Set.range (incl G AB he hg ℓ L)) = ⊤ := by
  rw [range_incl, eq_top_iff]
  intro v _
  obtain ⟨q, t, rfl⟩ := (Tate.tower (P G L) ℓ).exists_smul_toRat v
  exact Submodule.smul_mem _ q (Submodule.subset_span ⟨t, rfl⟩)

/-- The two `ℤ_ℓ`-module structures on `V_ℓ` (the tensor product's and `ℚ_ℓ`'s restricted) agree. -/
theorem module_eq : @Eq (Module ℤ_[ℓ] (Tate.V (P G L) ℓ))
    (Module.compHom (Tate.V (P G L) ℓ) (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])) inferInstance :=
  Module.ext' _ _ fun c v => algebraMap_smul ℚ_[ℓ] c v

theorem incl_lattice (hfin : Module.Finite ℤ_[ℓ] (Tate.T (P G L) ℓ)) : ∃ s : Finset (Tate.V (P G L) ℓ),
    letI : Module ℤ_[ℓ] (Tate.V (P G L) ℓ) := Module.compHom _ (PadicInt.Coe.ringHom : ℤ_[ℓ] →+* ℚ_[ℓ])
    (Set.range (incl G AB he hg ℓ L)) = (Submodule.span ℤ_[ℓ] (s : Set (Tate.V (P G L) ℓ)) : Set _) := by
  classical
  obtain ⟨S, hS⟩ := hfin.fg_top
  refine ⟨S.image (Tate.tower (P G L) ℓ).toRat, ?_⟩
  rw [module_eq, range_incl, Finset.coe_image, ← Submodule.map_span, hS, Submodule.map_top]
  rfl

lemma map_congr {φ ψ : L →+* L} (h1 : (sL (K := K) L).map φ = sL L) (h2 : (sL (K := K) L).map ψ = sL L)
    (e : φ = ψ) (x : P G L) : G.map φ h1 x = G.map ψ h2 x := by
  subst e; rfl

/-- OpenAI's action of `r` on `V_ℓ`: `Tate.map ℓ (G.map (act r))`. -/
def rhoEnd {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) : Γ →* AddMonoid.End (P G L) where
  toFun r := G.map (act r).toAlgHom.toRingHom (sL_map (act r).toAlgHom)
  map_one' := AddMonoidHom.ext fun x => by
    show G.map _ _ x = x
    refine (map_congr G L _ (sL L).map_id (RingHom.ext fun y => ?_) x).trans (AGp.map_id x)
    simp
  map_mul' r r' := AddMonoidHom.ext fun x => by
    show G.map (act (r * r')).toAlgHom.toRingHom (sL_map _) x =
      G.map (act r).toAlgHom.toRingHom (sL_map _) (G.map (act r').toAlgHom.toRingHom (sL_map _) x)
    rw [AGp.map_map]
    refine map_congr G L _ _ (RingHom.ext fun y => ?_) x
    simp [AlgEquiv.mul_apply]

/-- **ρ**, as linear automorphisms. -/
def rho {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) : Γ →* (Tate.V (P G L) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (P G L) ℓ) :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv ℚ_[ℓ] _).toMonoidHom.comp
    (((Tate.mapEnd ℓ).toMonoidHom.comp (rhoEnd G L act)).toHomUnits)

theorem rho_apply {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) (r : Γ) (v : Tate.V (P G L) ℓ) :
    rho G ℓ L act r v = Tate.mapEnd ℓ (rhoEnd G L act r) v := rfl

theorem incl_equivariant {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) (r : Γ)
    (x : ReaderFFBSDB.TateGroup AB ℓ L) :
    incl G AB he hg ℓ L (ReaderFFBSDB.TateGroup.act (act r) x) = rho G ℓ L act r (incl G AB he hg ℓ L x) := by
  rw [rho_apply, incl_apply, incl_apply]
  change _ = Tate.map ℓ (G.map (act r).toAlgHom.toRingHom (sL_map (act r).toAlgHom)) _
  rw [Tate.map_toRat]
  -- the two sides agree level by level by `FFBSDPtEquiv.tateEquiv_act`; `congr 1` closes it by unfolding
  congr 1

variable [IsSepClosed L]

/-- **Reader B's `TateData` built from OpenAI's Tate module of `G(L)`.** -/
def tateData (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) :
    ReaderFFBSDB.TateData AB ℓ L Γ act where
  V := Tate.V (P G L) ℓ
  fin := Tate.finiteV (P G L) ℓ (FFPoly.finite_torsion a.toGood (sL L) hℓ)
  incl := incl G AB he hg ℓ L
  injective := incl_injective G AB he hg ℓ L
  spans := incl_spans G AB he hg ℓ L
  lattice := incl_lattice G AB he hg ℓ L (Tate.finiteT (P G L) ℓ (FFPoly.finite_torsion a.toGood (sL L) hℓ))
  ρ := rho G ℓ L act
  equivariant r x := incl_equivariant G AB he hg ℓ L act r x

theorem tateData_rho (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L)) (r : Γ)
    (v : Tate.V (P G L) ℓ) :
    (tateData G AB he hg ℓ L a hℓ act).ρ r v = Tate.map ℓ (G.map (act r).toAlgHom.toRingHom (sL_map (act r).toAlgHom)) v :=
  rfl

/-- **Every reader-B `TateData` has OpenAI's local factor shape**: its `localPoly` is that of `tateData`. -/
theorem localPoly_eq_tateData (a : G.AbVar) (hℓ : (ℓ : K) ≠ 0) {Γ : Type} [Group Γ] (act : Γ →* (L ≃ₐ[K] L))
    (T : ReaderFFBSDB.TateData AB ℓ L Γ act) (Q : Γ → Prop) (F : Γ) :
    T.localPoly Q F = (tateData G AB he hg ℓ L a hℓ act).localPoly Q F :=
  FFBSDTateData.localPoly_eq T _ Q F

end FFBSDTateExists
