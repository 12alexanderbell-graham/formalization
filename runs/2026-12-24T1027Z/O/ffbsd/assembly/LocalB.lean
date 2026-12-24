import Closure.FFBSDGalLink
import Closure.FFBSDTateClosure
import Closure.FFBSDLocalRev

/-!
# Reader B's `V_ℓ A(K_v^sep)` against OpenAI's local `V_ℓ`, at a place, with the Galois actions matched

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, route step 1 (assembly), first part. For reader B's curve `D`, a place
`x`, OpenAI's place `v = vOf D x` with OpenAI's own algebra structure `v.loc.toAlgebra` of `K` on `v.K` (as in OpenAI's
`BirchSwinnertonDyer.lean`), OpenAI's abelian variety `G` over `K` matching reader B's `AB`:

* `towerKΩ`: `K → D.Kv x → AlgebraicClosure v.K` is a scalar tower (`FFBSDCurve.psi_algebraMap`), so
  `iotaK = FFBSDGalLink.iota x` is a `K`-map;
* **`Psi : V_ℓ G(K_v^sep) ≃ₗ[ℚ_ℓ] Tate.V (FFBSDKappa.G G v.K).ratPt ℓ`** (`changeEquiv` along `iotaK`, then the
  inverse of `closureEquiv`);
* **`Psi_rho`**: for `g : Gx D x` and `σ : Gal v.K` with `σ ∘ ι = ι ∘ g` (`FFBSDGalLink.up`, `down`), reader B's
  `ρ g` (of `FFBSDTateExists.tateData`) and OpenAI's `conj σ` satisfy `map (conj σ) (Psi (ρ g u)) = Psi u`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence MonObj
open OAI.AlgebraicGeometry.FunctionFieldBSD ReaderFFBSDB FFBSDCurve

noncomputable section

namespace FFBSDLocalB

open FFBSDPtEquiv FFBSDTateChange FFBSDTateClosure FFBSDTateExists FFBSDGalLink

variable {D : CurveData.{0}} (x : D.Place)

/-- OpenAI's algebra structure of `K` on its completion. -/
abbrev locAlg : Algebra D.K (vOf D x).K := (vOf D x).loc.toAlgebra

attribute [local instance] locAlg algK algL

instance towerKΩ : IsScalarTower D.K (D.Kv x) (AlgebraicClosure (vOf D x).K) :=
  IsScalarTower.of_algebraMap_eq fun k => by
    rw [IsScalarTower.algebraMap_apply (D.Kv x) (vOf D x).K (AlgebraicClosure (vOf D x).K),
      IsScalarTower.algebraMap_apply D.K (vOf D x).K (AlgebraicClosure (vOf D x).K)]
    exact congrArg (algebraMap (vOf D x).K (AlgebraicClosure (vOf D x).K)) (psi_algebraMap x k).symm

/-- Reader B's `K_v^{sep}` inside `AlgebraicClosure v.K`, as a `K`-map. -/
abbrev iotaK : Lx D x →ₐ[D.K] AlgebraicClosure (vOf D x).K := (iota x).restrictScalars D.K

variable (G : AGp (Sp D.K)) (AB : AbelianVariety D.K) (he : G.over = AB.X)
  (hg : (he ▸ G.overGrp : GrpObj AB.X) = AB.grp) (ℓ : ℕ) [Fact ℓ.Prime] (a : G.AbVar) (hℓ : (ℓ : D.K) ≠ 0)

/-- **Reader B's `V_ℓ` at `x` is OpenAI's local `V_ℓ`.** -/
def Psi : Tate.V (G.pt (sL (K := D.K) (Lx D x))) ℓ ≃ₗ[ℚ_[ℓ]] Tate.V (FFBSDKappa.G G (vOf D x).K).ratPt ℓ :=
  (changeEquiv G ℓ a hℓ (iotaK x)).trans (closureEquiv G a hℓ).symm

theorem gm_injective (σ : AlgebraicClosure (vOf D x).K ≃ₐ[D.K] AlgebraicClosure (vOf D x).K) :
    Function.Injective (Tate.map ℓ (gm G σ.toAlgHom)) :=
  Tate.map_injective ℓ (AGp.map_field_injective _ _ _)

/-- **Reader B's `ρ g` against OpenAI's `conj σ`.** -/
theorem Psi_rho (g : Gx D x) (σ : LocalPoly.Gal (vOf D x).K) (hrel : ∀ y, σ (iota x y) = iota x (g y))
    (u : Tate.V (G.pt (sL (K := D.K) (Lx D x))) ℓ) :
    Tate.map ℓ (FFBSDEquiv.conj G σ) (Psi x G ℓ a hℓ ((tateData G AB he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).ρ g u)) =
      Psi x G ℓ a hℓ u := by
  set w := Psi x G ℓ a hℓ ((tateData G AB he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).ρ g u)
  have h1 : changeEquiv G ℓ a hℓ (iotaK x) ((tateData G AB he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)).ρ g u) =
      Tate.map ℓ (gm G (σ.restrictScalars D.K).toAlgHom) (changeEquiv G ℓ a hℓ (iotaK x) u) :=
    changeEquiv_rho G ℓ AB he hg a hℓ (Gx.toAut D x) (iotaK x) g (σ.restrictScalars D.K) hrel u
  have hw : closureEquiv G a hℓ w =
      Tate.map ℓ (gm G (σ.restrictScalars D.K).toAlgHom) (changeEquiv G ℓ a hℓ (iotaK x) u) := by
    rw [← h1]
    exact (closureEquiv G a hℓ).apply_symm_apply _
  have hc := closureEquiv_conj G a hℓ σ w
  rw [hw] at hc
  have hu : changeEquiv G ℓ a hℓ (iotaK x) u = closureEquiv G a hℓ (Psi x G ℓ a hℓ u) :=
    ((closureEquiv G a hℓ).apply_symm_apply _).symm
  rw [hu] at hc
  exact (closureEquiv G a hℓ).injective (gm_injective x G ℓ (σ.restrictScalars D.K) hc)

/-- Reader B's `TateData` at `x`, built from OpenAI's objects. -/
abbrev T : TateData AB ℓ (Lx D x) (Gx D x) (Gx.toAut D x) := tateData G AB he hg ℓ (Lx D x) a hℓ (Gx.toAut D x)

/-- The induced map of duals `Hom(V_B, ℚ_ℓ) → Hom(V_O, ℚ_ℓ)`. -/
def E : (T x G AB he hg ℓ a hℓ).H1 ≃ₗ[ℚ_[ℓ]] Module.Dual ℚ_[ℓ] (Tate.V (FFBSDKappa.G G (vOf D x).K).ratPt ℓ) :=
  (Psi x G ℓ a hℓ).symm.dualMap

theorem E_apply (χ : (T x G AB he hg ℓ a hℓ).H1) (w : Tate.V (FFBSDKappa.G G (vOf D x).K).ratPt ℓ) :
    E x G AB he hg ℓ a hℓ χ w = χ ((Psi x G ℓ a hℓ).symm w) := rfl

/-- **Reader B's contragredient action is OpenAI's** across `E`, for every compatible pair. -/
theorem E_contra (g : Gx D x) (σ : LocalPoly.Gal (vOf D x).K) (hrel : ∀ y, σ (iota x y) = iota x (g y))
    (χ : (T x G AB he hg ℓ a hℓ).H1) :
    E x G AB he hg ℓ a hℓ ((T x G AB he hg ℓ a hℓ).contra g χ) = FFBSDEquiv.contra G ℓ σ (E x G AB he hg ℓ a hℓ χ) := by
  refine LinearMap.ext fun w => ?_
  change χ (((T x G AB he hg ℓ a hℓ).ρ g).symm ((Psi x G ℓ a hℓ).symm w)) =
    χ ((Psi x G ℓ a hℓ).symm (Tate.map ℓ (FFBSDEquiv.conj G σ) w))
  congr 1
  set u := ((T x G AB he hg ℓ a hℓ).ρ g).symm ((Psi x G ℓ a hℓ).symm w)
  have hu : (T x G AB he hg ℓ a hℓ).ρ g u = (Psi x G ℓ a hℓ).symm w := LinearEquiv.apply_symm_apply _ _
  have h := Psi_rho x G AB he hg ℓ a hℓ g σ hrel u
  rw [hu, LinearEquiv.apply_symm_apply] at h
  rw [h]
  exact ((Psi x G ℓ a hℓ).symm_apply_apply u).symm

theorem fixed_iff_contra (g : Gx D x) (χ : (T x G AB he hg ℓ a hℓ).H1) :
    ((T x G AB he hg ℓ a hℓ).ρ g).toLinearMap.dualMap χ = χ ↔ (T x G AB he hg ℓ a hℓ).contra g χ = χ := by
  constructor
  · intro h
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun f : (T x G AB he hg ℓ a hℓ).H1 => f (((T x G AB he hg ℓ a hℓ).ρ g).symm v)) h
    simp only [LinearMap.dualMap_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at this
    exact this.symm
  · intro h
    refine LinearMap.ext fun v => ?_
    have := congrArg (fun f : (T x G AB he hg ℓ a hℓ).H1 => f ((T x G AB he hg ℓ a hℓ).ρ g v)) h
    change χ (((T x G AB he hg ℓ a hℓ).ρ g).symm ((T x G AB he hg ℓ a hℓ).ρ g v)) = _ at this
    rw [LinearEquiv.symm_apply_apply] at this
    exact this.symm

/-- **Reader B's inertia invariants are OpenAI's** across `E`. -/
theorem mem_inv_iff (χ : (T x G AB he hg ℓ a hℓ).H1) :
    χ ∈ (T x G AB he hg ℓ a hℓ).inv (IsInertia D x) ↔
      E x G AB he hg ℓ a hℓ χ ∈ FFBSDEquiv.dualInv (Kv := (vOf D x).K) G ℓ := by
  simp only [TateData.inv, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
    sub_eq_zero]
  constructor
  · intro h σ hσ
    obtain ⟨g, hrel, hI, -⟩ := down σ
    rw [← E_contra x G AB he hg ℓ a hℓ g σ hrel, (fixed_iff_contra x G AB he hg ℓ a hℓ g χ).mp (h g (hI.mpr hσ))]
  · intro h g hg'
    obtain ⟨σ, hrel, hI, -⟩ := up g
    have h2 := h σ (hI.mp hg')
    rw [← E_contra x G AB he hg ℓ a hℓ g σ hrel] at h2
    exact (fixed_iff_contra x G AB he hg ℓ a hℓ g χ).mpr ((E x G AB he hg ℓ a hℓ).injective h2)

/-- **Reader B's local factor of OpenAI's `TateData` is OpenAI's reversed characteristic polynomial**, for every
compatible pair `(F, σ)` once OpenAI's invariants are `σ`-stable (as `IsLocalPoly` provides). -/
theorem localPoly_eq_rev (F : Gx D x) (σ : LocalPoly.Gal (vOf D x).K) (hrel : ∀ y, σ (iota x y) = iota x (F y))
    [Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G G (vOf D x).K).ratPt ℓ)]
    (hs : ∀ χ ∈ FFBSDEquiv.dualInv (Kv := (vOf D x).K) G ℓ,
      FFBSDEquiv.contra G ℓ σ χ ∈ FFBSDEquiv.dualInv (Kv := (vOf D x).K) G ℓ) :
    (T x G AB he hg ℓ a hℓ).localPoly (IsInertia D x) F = ((FFBSDEquiv.contra G ℓ σ).restrict hs).charpoly.reverse := by
  have hB : ∀ w ∈ (T x G AB he hg ℓ a hℓ).inv (IsInertia D x),
      (T x G AB he hg ℓ a hℓ).contra F w ∈ (T x G AB he hg ℓ a hℓ).inv (IsInertia D x) := by
    intro w hw
    rw [mem_inv_iff, E_contra x G AB he hg ℓ a hℓ F σ hrel]
    exact hs _ ((mem_inv_iff x G AB he hg ℓ a hℓ w).mp hw)
  unfold TateData.localPoly
  rw [dif_pos hB]
  congr 1
  have hmap : ((T x G AB he hg ℓ a hℓ).inv (IsInertia D x)).map (E x G AB he hg ℓ a hℓ).toLinearMap =
      FFBSDEquiv.dualInv (Kv := (vOf D x).K) G ℓ := by
    ext w
    constructor
    · rintro ⟨χ, hχ, rfl⟩
      exact (mem_inv_iff x G AB he hg ℓ a hℓ χ).mp hχ
    · intro hw
      obtain ⟨χ, rfl⟩ := (E x G AB he hg ℓ a hℓ).surjective w
      exact ⟨χ, (mem_inv_iff x G AB he hg ℓ a hℓ χ).mpr hw, rfl⟩
  refine FFBSDTateData.charpoly_eq_of_intertwine ((E x G AB he hg ℓ a hℓ).ofSubmodules _ _ hmap) _ _ fun w => ?_
  apply Subtype.ext
  simp only [LinearEquiv.ofSubmodules_apply, LinearMap.restrict_apply]
  exact E_contra x G AB he hg ℓ a hℓ F σ hrel w.1

include he hg a hℓ in
open Polynomial in
/-- **Reader B's local factor at `x` IS OpenAI's normalized local polynomial at `X/q`**: if OpenAI's `IsLocalPoly`
holds for `P` at the place `v` of `x` (as OpenAI's `TheoremA` provides through `BSD.LocalPolynomials`), then for every
`ℓ` invertible in `K`, every geometric Frobenius `F` of reader B at `x` and EVERY reader-B `TateData`,
`P ⊗ ℚ_ℓ = (reader B's localPoly)(X/q_v)`. -/
theorem reader_localPoly (P : Polynomial ℚ) (hP : IsLocalPoly G (vOf D x).K (vOf D x).q P)
    (F : Gx D x) (hF : IsGeomFrob D x F) (Tr : TateData AB ℓ (Lx D x) (Gx D x) (Gx.toAut D x)) :
    P.map (algebraMap ℚ ℚ_[ℓ]) = (Tr.localPoly (IsInertia D x) F).comp (C (((vOf D x).q : ℚ_[ℓ]))⁻¹ * X) := by
  obtain ⟨σ, hrel, -, hFr⟩ := up F
  have hσ := hFr.mp hF
  have : Module.Finite ℚ_[ℓ] (Tate.V (FFBSDKappa.G G (vOf D x).K).ratPt ℓ) :=
    LocalPoly.ab_finite _ ℓ (a.of_cart (G.cart (Sp.map (algebraMap D.K (LocalPoly.bar D.K (vOf D x).K)))))
  obtain ⟨hs, hpoly⟩ := ((FFBSDLocalRev.isLocalPoly_iff_rev G a _ P).mp hP).2 ℓ hℓ σ hσ
  rw [FFBSDTateExists.localPoly_eq_tateData G AB he hg ℓ (Lx D x) a hℓ (Gx.toAut D x) Tr,
    localPoly_eq_rev x G AB he hg ℓ a hℓ F σ hrel hs]
  exact hpoly

open Polynomial in
/-- From `P ⊗ ℚ_ℓ = L(X/q)` to `L = (P ⊗ ℚ_ℓ)(q X)` (`q ≠ 0`). -/
theorem comp_inv {F' : Type*} [Field F'] (L Q : Polynomial F') {q : F'} (hq : q ≠ 0)
    (h : Q = L.comp (C q⁻¹ * X)) : L = Q.comp (C q * X) := by
  rw [h, comp_assoc]
  simp only [Polynomial.mul_comp, C_comp, X_comp]
  rw [← _root_.mul_assoc, ← C_mul, inv_mul_cancel₀ hq, C_1, _root_.one_mul, comp_X]

/-- `q · q^{-s} = exp ((1 - s) log q)` for a positive natural `q`. -/
theorem mul_cpow (q : ℕ) (hq : 0 < q) (s : ℂ) :
    (q : ℂ) * (q : ℂ) ^ (-s) = Complex.exp ((1 - s) * (Real.log q : ℂ)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
  conv_lhs => rw [← Complex.exp_log (show ((q : ℝ) : ℂ) ≠ 0 by exact_mod_cast hq.ne')]
  rw [← Complex.exp_add, Complex.ofReal_log (by positivity)]
  congr 1
  ring

include he hg a hℓ in
open Polynomial in
/-- **Reader B's Euler factor at `x` is OpenAI's**: `L_x(q_x^{-s})` (reader B, any `TateData`, any geometric
Frobenius, any embedding `ℚ_ℓ → ℂ`) is OpenAI's `BSD.atShift v.q P s`. -/
theorem euler_factor (P : Polynomial ℚ) (hP : IsLocalPoly G (vOf D x).K (vOf D x).q P)
    (F : Gx D x) (hF : IsGeomFrob D x F) (Tr : TateData AB ℓ (Lx D x) (Gx D x) (Gx.toAut D x))
    (emb : ℚ_[ℓ] →+* ℂ) (s : ℂ) :
    ((Tr.localPoly (IsInertia D x) F).map emb).eval ((D.qv x : ℂ) ^ (-s)) = BSD.atShift (vOf D x).q P s := by
  have hq : 0 < (vOf D x).q := Nat.card_pos
  have hq0 : ((vOf D x).q : ℚ_[ℓ]) ≠ 0 := by exact_mod_cast hq.ne'
  have hL := comp_inv _ _ hq0 (reader_localPoly x G AB he hg ℓ a hℓ P hP F hF Tr)
  rw [hL, Polynomial.map_comp, Polynomial.map_map, RingHom.ext_rat (emb.comp (algebraMap ℚ ℚ_[ℓ])) (algebraMap ℚ ℂ),
    eval_comp, Polynomial.map_mul, map_C, map_X, eval_mul, eval_C, eval_X, map_natCast]
  rw [show D.qv x = (vOf D x).q from rfl, mul_cpow _ hq]
  rfl

end FFBSDLocalB
