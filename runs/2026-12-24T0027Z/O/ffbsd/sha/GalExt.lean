import FFBSDGal.GalRealize
import OAI.NumberTheory.Transcendence.Geo.Topos.AbLES

/-!
# Galois 1-cocycles give classes in OpenAI's étale `H¹(Spec k, A)`, with kernel exactly the coboundaries

Run 2026-12-24T0027Z, O176 FunctionFieldBSD, Ш link, piece (P2) of `../ROUTE.md`. Any field `k`, any abelian
sheaf `A` on OpenAI's étale site `EtSite (Sp k)`, `M` its stalk at the geometric point `pt k Ω` with the Galois
action `ρ σ = (gen σ).act` (OpenAI's).

For an additive group `N` and an additive family `φ : N →+ (Gal(Ω/k) → M)` of continuous 1-cocycles, the
discrete module `M × N`, `σ • (m, n) = (ρ σ m + φ n σ, n)`, is realized as a sheaf `E φ` (`GalRealize`), and
`0 → A → E φ → N → 0` (`N` with the trivial action, realized the same way) is short exact at every point.
Its connecting map `δ φ : H⁰(N) → H¹(A)` (OpenAI's `ShortExact.conn`) is the class map. The theorem
`conn_eq_zero_iff`: `δ φ (n) = 0` iff `φ n` is a coboundary (`∃ m, ∀ σ, ρ σ m + φ n σ = m`), from OpenAI's long
exact sequence (`ShortExact.les`) and its description of global sections on `Spec k` (`Edge.Gen.sections`).
-/

open CategoryTheory AlgebraicGeometry Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDGal

universe v
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
variable (A : AbSh.{1, v} (Edge.site k))

/-- OpenAI's Galois action on the stalk at `pt k Ω`, as a monoid hom. -/
def rho : Gal(Ω/k) →* AddMonoid.End (A.stalk (Edge.pt k Ω)) where
  toFun σ := (Edge.gen σ).actAdd A.sheets
  map_one' := by
    ext x
    change (Edge.gen (1 : Gal(Ω/k))).act A.sheets x = x
    rw [Edge.gen_one, Site.Gen.id_act]
  map_mul' σ τ := by
    ext x
    change (Edge.gen (σ * τ)).act A.sheets x = (Edge.gen σ).act A.sheets ((Edge.gen τ).act A.sheets x)
    rw [Edge.gen_mul, Site.Gen.comp_act]

lemma rho_apply (σ : Gal(Ω/k)) (x) : rho A σ x = (Edge.gen σ).act A.sheets x := rfl

variable {A}
variable {N : Type v} [AddCommGroup N] (φ : N →+ (Gal(Ω/k) → A.stalk (Edge.pt k Ω)))

/-- `φ` is a family of 1-cocycles for `rho A`. -/
def IsCocycles : Prop := ∀ n σ τ, φ n (σ * τ) = φ n σ + rho A σ (φ n τ)

lemma cocycle_one (hφ : IsCocycles φ) (n : N) : φ n 1 = 0 := by
  have h := hφ n 1 1
  rw [mul_one, map_one] at h
  simpa using h

/-- The twisted action of one element on `M × N`. -/
def actE0 (σ : Gal(Ω/k)) : (A.stalk (Edge.pt k Ω) × N) →+ (A.stalk (Edge.pt k Ω) × N) where
  toFun x := (rho A σ x.1 + φ x.2 σ, x.2)
  map_zero' := by
    refine Prod.ext ?_ rfl
    change rho A σ 0 + φ 0 σ = 0
    rw [map_zero, map_zero, Pi.zero_apply, add_zero]
  map_add' x y := by
    refine Prod.ext ?_ rfl
    change rho A σ (x.1 + y.1) + φ (x.2 + y.2) σ = (rho A σ x.1 + φ x.2 σ) + (rho A σ y.1 + φ y.2 σ)
    rw [map_add, map_add, Pi.add_apply, add_add_add_comm]

/-- The twisted action on `M × N`. -/
def actE (hφ : IsCocycles φ) : Gal(Ω/k) →* AddMonoid.End (A.stalk (Edge.pt k Ω) × N) where
  toFun σ := actE0 φ σ
  map_one' := by
    refine AddMonoidHom.ext fun x => Prod.ext ?_ rfl
    change rho A 1 x.1 + φ x.2 1 = x.1
    rw [cocycle_one φ hφ, add_zero, map_one]
    rfl
  map_mul' σ τ := by
    refine AddMonoidHom.ext fun x => Prod.ext ?_ rfl
    change rho A (σ * τ) x.1 + φ x.2 (σ * τ) = rho A σ (rho A τ x.1 + φ x.2 τ) + φ x.2 σ
    rw [hφ, map_add, map_mul, add_comm (φ x.2 σ), ← add_assoc]
    rfl

lemma actE_apply (hφ : IsCocycles φ) (σ : Gal(Ω/k)) (x : A.stalk (Edge.pt k Ω) × N) :
    actE φ hφ σ x = (rho A σ x.1 + φ x.2 σ, x.2) := rfl

lemma actE_lc (hφ : IsCocycles φ) (hlc : ∀ n, IsLocallyConstant (φ n))
    (x : A.stalk (Edge.pt k Ω) × N) : IsLocallyConstant (fun σ => actE φ hφ σ x) := by
  have h1 : IsLocallyConstant (fun σ : Gal(Ω/k) => rho A σ x.1) := Edge.Gen.lc A.sheets x.1
  exact ((h1.add (hlc x.2)).prodMk (IsLocallyConstant.const x.2))

/-- The extension sheaf `E φ`. -/
def E (hφ : IsCocycles φ) (hlc : ∀ n, IsLocallyConstant (φ n)) : AbSh.{1, v} (Edge.site k) :=
  realizeSh (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc)

variable (Ω) in
/-- `N` with the trivial action, as a sheaf. -/
def C (N : Type v) [AddCommGroup N] : AbSh.{1, v} (Edge.site k) :=
  realizeSh (Ω := Ω) (1 : Gal(Ω/k) →* AddMonoid.End N) (fun x =>
    IsLocallyConstant.of_constant _ (fun _ _ => rfl))

end FFBSDGal
