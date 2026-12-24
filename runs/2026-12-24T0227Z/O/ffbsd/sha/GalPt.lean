import Closure.FFBSDLocSep
import Closure.FFBSDGalRes

/-!
# P3a + P3b at OpenAI's geometric point `pt K Ω`: the strict localization and the Galois groups

Run 2026-12-24T0227Z, O176 FunctionFieldBSD (`runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md`, pieces P3a, P3b).
`K` any field, `Ω` algebraically closed and algebraic over `K`, `x = Edge.pt K Ω` (OpenAI's geometric point of
`EtSite (Sp K)` whose map is `Sp.map (algebraMap K Ω)`).

* `valK`: OpenAI's local map `x.val : x.O → Ω` is a `K`-algebra map (from `FFBSDLoc.val_algebraMap`);
* `toKsep : x.O ≃ₐ[K] SeparableClosure K` (both are separable closures of `K`: `FFBSDLoc.isSepClosure_O`);
* `ιB : SeparableClosure K →ₐ[K] Ω`, `ιB = valK ∘ toKsep⁻¹`;
* **`rB : Gal(Ω/K) ≃* Gal(SeparableClosure K/K)`** (`FFBSDGalRes.resEquiv ιB`), **`rB_continuous`**,
  `rB_spec : ιB (rB σ s) = σ (ιB s)`; and `rO`, the same on `x.O`, with `rO_spec : x.val (rO σ a) = σ (x.val a)` and
  `rB_toKsep : rB σ (toKsep a) = toKsep (rO σ a)`.

`rB` is the `r` of `FFBSDGal.Bridge` for reader B (whose `Gal(K^sep/K)` is `SeparableClosure K ≃ₐ[K] _`); the
stalk part `e` (piece P3c) must intertwine OpenAI's action with `rO` through `toKsep`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDGalPt

variable (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- OpenAI's geometric point `pt K Ω`, as a geometric point of `Sp K`. -/
abbrev x : (Sp K).GeomPt := Edge.pt K Ω

attribute [local instance] FFBSDLoc.fieldO

instance : IsSepClosure K (x K Ω).O := FFBSDLoc.isSepClosure_O (x K Ω)

/-- OpenAI's local map `x.val` as a `K`-algebra map. -/
def valK : (x K Ω).O →ₐ[K] Ω :=
  { (x K Ω).val with
    commutes' := fun c => by
      have h := congrArg (· c) (FFBSDLoc.val_algebraMap (x K Ω))
      simp only [RingHom.comp_apply] at h
      change (x K Ω).val (algebraMap K (x K Ω).O c) = algebraMap K Ω c
      rw [h, Edge.pt_hom, Sp.pre_map] }

lemma valK_apply (a : (x K Ω).O) : valK K Ω a = (x K Ω).val a := rfl

/-- `x.O ≃ₐ[K] K^sep` (Mathlib's `SeparableClosure K`). -/
def toKsep : (x K Ω).O ≃ₐ[K] SeparableClosure K := IsSepClosure.equiv K _ _

/-- The embedding `K^sep → Ω` through OpenAI's `x.val`. -/
def ιB : SeparableClosure K →ₐ[K] Ω := (valK K Ω).comp (toKsep K Ω).symm.toAlgHom

variable [Algebra.IsAlgebraic K Ω]

/-- **The Galois group of the bridge**: `Gal(Ω/K) ≃* Gal(K^sep/K)`, restriction along `ιB`. -/
def rB : Gal(Ω/K) ≃* Gal(SeparableClosure K/K) := FFBSDGalRes.resEquiv (ιB K Ω)

theorem rB_continuous : Continuous (rB K Ω) := FFBSDGalRes.resEquiv_continuous (ιB K Ω)

theorem rB_spec (σ : Gal(Ω/K)) (s : SeparableClosure K) : ιB K Ω (rB K Ω σ s) = σ (ιB K Ω s) :=
  FFBSDGalRes.resEquiv_spec (ιB K Ω) σ s

/-- The same restriction on `x.O`. -/
def rO : Gal(Ω/K) ≃* Gal((x K Ω).O/K) := FFBSDGalRes.resEquiv (valK K Ω)

theorem rO_spec (σ : Gal(Ω/K)) (a : (x K Ω).O) : (x K Ω).val (rO K Ω σ a) = σ ((x K Ω).val a) :=
  FFBSDGalRes.resEquiv_spec (valK K Ω) σ a

theorem rB_toKsep (σ : Gal(Ω/K)) (a : (x K Ω).O) :
    rB K Ω σ (toKsep K Ω a) = toKsep K Ω (rO K Ω σ a) := by
  apply (ιB K Ω).toRingHom.injective
  change ιB K Ω (rB K Ω σ (toKsep K Ω a)) = ιB K Ω (toKsep K Ω (rO K Ω σ a))
  rw [rB_spec]
  change σ ((x K Ω).val ((toKsep K Ω).symm (toKsep K Ω a))) =
    (x K Ω).val ((toKsep K Ω).symm (toKsep K Ω (rO K Ω σ a)))
  rw [AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply, rO_spec]

end FFBSDGalPt
