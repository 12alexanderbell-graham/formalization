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
  realizeSh (Ω := Ω) (1 : Gal(Ω/k) →* AddMonoid.End N) (fun _ =>
    IsLocallyConstant.of_constant _ (fun _ _ => rfl))

/-! ### Sheaf maps determined at `pt k Ω`, transported to every point -/

section transport
variable {M N' : AbSh.{1, v} (Edge.site k)}

omit [Algebra.IsAlgebraic k Ω] in
lemma app_path (u : M.Hom N') (p) (x : M.stalk (Edge.pt k Ω)) :
    u.app p (Edge.pathAdd Ω M p x) = Edge.pathAdd Ω N' p (u.app (Edge.pt k Ω) x) :=
  (Edge.coord_natural M.sheets N'.sheets u.map p x).symm

omit [Algebra.IsAlgebraic k Ω] in
lemma inj_all (u : M.Hom N') (h : Function.Injective (u.app (Edge.pt k Ω))) (p) :
    Function.Injective (u.app p) := by
  intro y1 y2 e
  obtain ⟨x1, rfl⟩ := (Edge.pathAdd Ω M p).surjective y1
  obtain ⟨x2, rfl⟩ := (Edge.pathAdd Ω M p).surjective y2
  rw [app_path, app_path] at e
  exact congrArg _ (h ((Edge.pathAdd Ω N' p).injective e))

omit [Algebra.IsAlgebraic k Ω] in
lemma surj_all (u : M.Hom N') (h : Function.Surjective (u.app (Edge.pt k Ω))) (p) :
    Function.Surjective (u.app p) := by
  intro y
  obtain ⟨y, rfl⟩ := (Edge.pathAdd Ω N' p).surjective y
  obtain ⟨x, rfl⟩ := h y
  exact ⟨_, app_path u p x⟩

omit [Algebra.IsAlgebraic k Ω] in
lemma exact_all {P : AbSh.{1, v} (Edge.site k)} (u : M.Hom N') (w : N'.Hom P)
    (h : Function.Exact (u.app (Edge.pt k Ω)) (w.app (Edge.pt k Ω))) (p) :
    Function.Exact (u.app p) (w.app p) := by
  intro y
  obtain ⟨y, rfl⟩ := (Edge.pathAdd Ω N' p).surjective y
  rw [app_path, AddEquivClass.map_eq_zero_iff, h y]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, app_path u p x⟩
  · rintro ⟨x, e⟩
    obtain ⟨x, rfl⟩ := (Edge.pathAdd Ω M p).surjective x
    rw [app_path] at e
    exact ⟨x, (Edge.pathAdd Ω N' p).injective e⟩

end transport

/-! ### The short exact sequence `0 → A → E φ → N → 0` -/

variable (hφ : IsCocycles φ) (hlc : ∀ n, IsLocallyConstant (φ n))

lemma inl_equivariant (σ : Gal(Ω/k)) (x : A.stalk (Edge.pt k Ω)) :
    (AddMonoidHom.inl _ N : A.stalk (Edge.pt k Ω) →+ (E φ hφ hlc).stalk (Edge.pt k Ω))
      ((Edge.gen σ).act A.sheets x) =
      (Edge.gen σ).act (E φ hφ hlc).sheets (AddMonoidHom.inl _ N x) := by
  refine Eq.trans ?_ (realizeSh_act (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc) σ (x, 0)).symm
  refine Prod.ext ?_ rfl
  change (Edge.gen σ).act A.sheets x = rho A σ x + φ 0 σ
  rw [map_zero, Pi.zero_apply, add_zero]; rfl

lemma snd_equivariant (σ : Gal(Ω/k)) (x : (E φ hφ hlc).stalk (Edge.pt k Ω)) :
    (AddMonoidHom.snd _ N : (E φ hφ hlc).stalk (Edge.pt k Ω) →+ (C Ω N).stalk (Edge.pt k Ω))
      ((Edge.gen σ).act (E φ hφ hlc).sheets x) =
      (Edge.gen σ).act (C Ω N).sheets (AddMonoidHom.snd _ N x) := by
  exact (congrArg Prod.snd (realizeSh_act (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc) σ x)).trans
    (realizeSh_act (Ω := Ω) (1 : Gal(Ω/k) →* AddMonoid.End N)
      (fun x => IsLocallyConstant.of_constant _ (fun _ _ => rfl)) σ x.2).symm

/-- `A → E φ`, the sheaf map with stalk `m ↦ (m, 0)` at `pt k Ω`. -/
def iE : A.Hom (E φ hφ hlc) :=
  ((Edge.Gen.hom A (E φ hφ hlc) (AddMonoidHom.inl _ N)).mp (inl_equivariant φ hφ hlc)).choose

lemma iE_app : (iE φ hφ hlc).app (Edge.pt k Ω) = AddMonoidHom.inl _ N :=
  ((Edge.Gen.hom A (E φ hφ hlc) (AddMonoidHom.inl _ N)).mp (inl_equivariant φ hφ hlc)).choose_spec.1

/-- `E φ → N`, the sheaf map with stalk `(m, n) ↦ n` at `pt k Ω`. -/
def pE : (E φ hφ hlc).Hom (C Ω N) :=
  ((Edge.Gen.hom (E φ hφ hlc) (C Ω N) (AddMonoidHom.snd _ N)).mp (snd_equivariant φ hφ hlc)).choose

lemma pE_app : (pE φ hφ hlc).app (Edge.pt k Ω) = AddMonoidHom.snd _ N :=
  ((Edge.Gen.hom (E φ hφ hlc) (C Ω N) (AddMonoidHom.snd _ N)).mp
    (snd_equivariant φ hφ hlc)).choose_spec.1

theorem shortExact : AbSh.ShortExact (iE φ hφ hlc) (pE φ hφ hlc) where
  inj := inj_all _ (by rw [iE_app]; exact fun a b h => congrArg Prod.fst h)
  exact := exact_all _ _ (by
    rw [iE_app, pE_app]
    intro y
    constructor
    · intro h; exact ⟨y.1, Prod.ext rfl h.symm⟩
    · rintro ⟨x, rfl⟩; rfl)
  surj := surj_all _ (by rw [pE_app]; exact fun n => ⟨(0, n), rfl⟩)

/-! ### The class map and its kernel -/

variable (Ω) in
lemma C_fixed (n : N) (σ : Gal(Ω/k)) : (Edge.gen σ).act (C (k := k) Ω N).sheets n = n :=
  realizeSh_act (Ω := Ω) (1 : Gal(Ω/k) →* AddMonoid.End N)
    (fun _ => IsLocallyConstant.of_constant _ (fun _ _ => rfl)) σ n

variable (Ω) in
/-- The global section of `N` with value `n`. -/
def secN (n : N) : (C (k := k) Ω N).Sections :=
  ((Edge.Gen.sections (C (k := k) Ω N).sheets n).mp (C_fixed Ω n)).choose

variable (Ω) in
lemma secN_app (n : N) : secN (k := k) Ω n (Edge.pt k Ω) () = n :=
  ((Edge.Gen.sections (C (k := k) Ω N).sheets n).mp (C_fixed Ω n)).choose_spec.1

/-- The class of the cocycle `φ n` in OpenAI's `H¹(Spec k, A)`: the connecting map of
`0 → A → E φ → N → 0` on the global section `n`. -/
def cls (n : N) : A.H 1 :=
  (shortExact φ hφ hlc).conn (i := 0) (j := 1) rfl ((C Ω N).hZero (secN Ω n))

/-- **Kernel of the class map**: `cls φ n = 0` iff `φ n` is a coboundary. -/
theorem cls_eq_zero_iff (n : N) :
    cls φ hφ hlc n = 0 ↔ ∃ m : A.stalk (Edge.pt k Ω), ∀ σ, rho A σ m + φ n σ = m := by
  have hex := (shortExact φ hφ hlc).les.right (i := 0) (j := 1) rfl ((C Ω N).hZero (secN Ω n))
  rw [cls, hex]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨t, rfl⟩ := ((E φ hφ hlc).hZero).surjective y
    rw [AbSh.Hom.H_hZero] at hy
    have ht0 := ((C Ω N).hZero).injective hy
    have ht : (t (Edge.pt k Ω) ()).2 = n := by
      have := congrArg (fun u : (C (k := k) Ω N).Sections => u (Edge.pt k Ω) ()) ht0
      change (pE φ hφ hlc).app _ (t _ ()) = secN Ω n _ () at this
      rw [pE_app, secN_app] at this
      exact this
    have hfix := (Edge.Gen.sections (E φ hφ hlc).sheets (t (Edge.pt k Ω) ())).mpr
      ⟨t, rfl, fun t' h' => Edge.Gen.sections_ext h'⟩
    refine ⟨(t (Edge.pt k Ω) ()).1, fun σ => ?_⟩
    have h1 := congrArg Prod.fst ((realizeSh_act (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc) σ
      (t (Edge.pt k Ω) ())).symm.trans (hfix σ))
    change rho A σ (t (Edge.pt k Ω) ()).1 + φ (t (Edge.pt k Ω) ()).2 σ = _ at h1
    rw [ht] at h1
    exact h1
  · rintro ⟨m, hm⟩
    have hfix : ∀ σ, (Edge.gen σ).act (E φ hφ hlc).sheets ((m, n) : A.stalk (Edge.pt k Ω) × N) = (m, n) :=
      fun σ => (realizeSh_act (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc) σ (m, n)).trans
        (Prod.ext (hm σ) rfl)
    obtain ⟨t, ht, -⟩ := (Edge.Gen.sections (E φ hφ hlc).sheets _).mp hfix
    refine ⟨(E φ hφ hlc).hZero t, ?_⟩
    rw [AbSh.Hom.H_hZero]
    congr 1
    apply Edge.Gen.sections_ext (Ω := Ω)
    change (pE φ hφ hlc).app _ (t _ ()) = secN Ω n _ ()
    rw [pE_app, secN_app, ht]
    rfl

variable (Ω) in
lemma secN_add (n n' : N) : secN (k := k) Ω (n + n') = secN Ω n + secN Ω n' := by
  apply Edge.Gen.sections_ext (Ω := Ω)
  rw [secN_app]
  change n + n' = secN Ω n (Edge.pt k Ω) () + secN Ω n' (Edge.pt k Ω) ()
  rw [secN_app, secN_app]
  rfl

/-- The class map is additive in `n`. -/
lemma cls_add (n n' : N) : cls φ hφ hlc (n + n') = cls φ hφ hlc n + cls φ hφ hlc n' := by
  rw [cls, cls, cls, secN_add, map_add, map_add]

end FFBSDGal

#print axioms FFBSDGal.shortExact
#print axioms FFBSDGal.cls_eq_zero_iff
#print axioms FFBSDGal.cls_add
