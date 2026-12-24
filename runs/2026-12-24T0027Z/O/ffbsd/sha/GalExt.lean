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

/-! ### Naturality in `N` (piece P2') -/

attribute [local implicit_reducible] Sh.const

section natural
variable {N' : Type v} [AddCommGroup N'] (h : N' →+ N)

include hφ in
lemma comp_cocycles : IsCocycles (φ.comp h) := fun n σ τ => hφ (h n) σ τ

include hlc in
lemma comp_lc : ∀ n, IsLocallyConstant ((φ.comp h) n) := fun n => hlc (h n)

/-- The stalk map `(m, n') ↦ (m, h n')` of `E (φ ∘ h) → E φ`. -/
def bStalk : (A.stalk (Edge.pt k Ω) × N') →+ (A.stalk (Edge.pt k Ω) × N) :=
  (AddMonoidHom.fst _ _).prod (h.comp (AddMonoidHom.snd _ _))

lemma b_equivariant (σ : Gal(Ω/k))
    (x : (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)).stalk (Edge.pt k Ω)) :
    (bStalk (A := A) h : (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)).stalk (Edge.pt k Ω) →+
        (E φ hφ hlc).stalk (Edge.pt k Ω))
      ((Edge.gen σ).act (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)).sheets x) =
      (Edge.gen σ).act (E φ hφ hlc).sheets (bStalk (A := A) h x) := by
  refine Eq.trans ?_ (realizeSh_act (Ω := Ω) (actE φ hφ) (actE_lc φ hφ hlc) σ (bStalk h x)).symm
  refine Eq.trans (congrArg (bStalk h)
    (realizeSh_act (Ω := Ω) (actE (φ.comp h) (comp_cocycles φ hφ h))
      (actE_lc (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)) σ x)) ?_
  rfl

lemma c_equivariant (σ : Gal(Ω/k)) (x : (C (k := k) Ω N').stalk (Edge.pt k Ω)) :
    (h : (C (k := k) Ω N').stalk (Edge.pt k Ω) →+ (C (k := k) Ω N).stalk (Edge.pt k Ω))
      ((Edge.gen σ).act (C (k := k) Ω N').sheets x) =
      (Edge.gen σ).act (C (k := k) Ω N).sheets (h x) :=
  (congrArg (⇑h) (C_fixed (k := k) Ω (N := N') x σ)).trans (C_fixed (k := k) Ω (N := N) (h x) σ).symm

/-- The sheaf map `E (φ ∘ h) → E φ`. -/
def bE : (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)).Hom (E φ hφ hlc) :=
  ((Edge.Gen.hom (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)) (E φ hφ hlc) (bStalk h)).mp
    (b_equivariant φ hφ hlc h)).choose

lemma bE_app : (bE φ hφ hlc h).app (Edge.pt k Ω) = bStalk h :=
  ((Edge.Gen.hom (E (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)) (E φ hφ hlc) (bStalk h)).mp
    (b_equivariant φ hφ hlc h)).choose_spec.1

variable (Ω) in
/-- The sheaf map `N' → N`. -/
def cE : (C (k := k) Ω N').Hom (C (k := k) Ω N) :=
  ((Edge.Gen.hom (C (k := k) Ω N') (C (k := k) Ω N) h).mp (c_equivariant (k := k) (Ω := Ω) h)).choose

variable (Ω) in
lemma cE_app : (cE (k := k) Ω h).app (Edge.pt k Ω) = h :=
  ((Edge.Gen.hom (C (k := k) Ω N') (C (k := k) Ω N) h).mp
    (c_equivariant (k := k) (Ω := Ω) h)).choose_spec.1

/-- **Naturality**: `cls (φ ∘ h) n' = cls φ (h n')`. -/
theorem cls_comp (n' : N') :
    cls (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h) n' = cls φ hφ hlc (h n') := by
  have hf : (iE φ hφ hlc).comp (AbSh.Hom.id A) =
      (bE φ hφ hlc h).comp (iE (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)) := by
    apply Edge.Gen.hom_ext (Ω := Ω)
    rw [AbSh.Hom.comp_app, AbSh.Hom.comp_app, iE_app, iE_app, bE_app, AbSh.Hom.id_app]
    refine AddMonoidHom.ext fun x => Prod.ext rfl ?_
    change (0 : N) = h 0
    rw [map_zero]
  have hg : (pE φ hφ hlc).comp (bE φ hφ hlc h) =
      (cE Ω h).comp (pE (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)) := by
    apply Edge.Gen.hom_ext (Ω := Ω)
    rw [AbSh.Hom.comp_app, AbSh.Hom.comp_app, pE_app, pE_app, bE_app, cE_app]
    rfl
  have key : ∀ t : (C (k := k) Ω N).Sections, t (Edge.pt k Ω) () = h n' →
      (C Ω N).hZero t = (C Ω N).hZero (secN Ω (h n')) := fun t ht =>
    congrArg _ (Edge.Gen.sections_ext (Ω := Ω) (by rw [ht, secN_app]))
  have := (shortExact (φ.comp h) (comp_cocycles φ hφ h) (comp_lc φ hlc h)).conn_natural
    (shortExact φ hφ hlc) (AbSh.Hom.id A) (bE φ hφ hlc h) (cE Ω h) hf hg
    (i := 0) (j := 1) rfl ((C Ω N').hZero (secN Ω n'))
  rw [AbSh.Hom.H_hZero, key _ ?pf, AbSh.Hom.id_H] at this
  · exact this.symm
  case pf =>
    change (cE Ω h).app _ (secN Ω n' _ ()) = h n'
    rw [cE_app, secN_app]
    rfl

end natural

lemma cls_sub (n n' : N) : cls φ hφ hlc (n - n') = cls φ hφ hlc n - cls φ hφ hlc n' := by
  rw [eq_sub_iff_add_eq, ← cls_add, sub_add_cancel]

/-- `cls` depends only on `φ` (the proofs are irrelevant, `φ` may be rewritten). -/
lemma cls_congr {ψ : N →+ (Gal(Ω/k) → A.stalk (Edge.pt k Ω))} (e : φ = ψ) (hψ : IsCocycles ψ)
    (hlcψ : ∀ n, IsLocallyConstant (ψ n)) (n : N) : cls φ hφ hlc n = cls ψ hψ hlcψ n := by
  subst e; rfl

end FFBSDGal

/-! ### One class map for single cocycles, well defined and injective on classes -/

namespace FFBSDGal
universe w
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
variable {A : AbSh.{1, w} (Edge.site k)}

/-- A continuous 1-cocycle of `Gal(Ω/k)` in the stalk of `A` at `pt k Ω`, for OpenAI's action `rho`. -/
structure Cocycle (A : AbSh.{1, w} (Edge.site k)) (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] where
  f : Gal(Ω/k) → A.stalk (Edge.pt k Ω)
  lc : IsLocallyConstant f
  cond : ∀ σ τ, f (σ * τ) = f σ + rho A σ (f τ)

variable (c c' : Cocycle A Ω)

/-- `(a, b) ↦ a • f + b • f'`, in the universe of the stalk. -/
def phi2 : ULift.{w} ℤ × ULift.{w} ℤ →+ (Gal(Ω/k) → A.stalk (Edge.pt k Ω)) where
  toFun x := x.1.down • c.f + x.2.down • c'.f
  map_zero' := by simp
  map_add' x y := by
    change (x.1.down + y.1.down) • c.f + (x.2.down + y.2.down) • c'.f = _
    rw [add_smul, add_smul]; abel

omit [Algebra.IsAlgebraic k Ω] in
lemma phi2_cocycles : IsCocycles (phi2 c c') := fun x σ τ => by
  change x.1.down • c.f (σ * τ) + x.2.down • c'.f (σ * τ) =
    (x.1.down • c.f σ + x.2.down • c'.f σ) + rho A σ (x.1.down • c.f τ + x.2.down • c'.f τ)
  rw [c.cond, c'.cond, map_add, map_zsmul, map_zsmul, smul_add, smul_add]; abel

omit [Algebra.IsAlgebraic k Ω] in
lemma phi2_lc : ∀ x, IsLocallyConstant (phi2 c c' x) := fun x =>
  (c.lc.comp (fun y => x.1.down • y)).add (c'.lc.comp (fun y => x.2.down • y))

/-- The class of a single cocycle: `cls` of `phi2 c c` at `(1, 0)`. -/
def cls1 : A.H 1 := cls (phi2 c c) (phi2_cocycles c c) (phi2_lc c c) (ULift.up 1, 0)

/-- `phi2 c c' ∘ inl = phi2 c c ∘ inl` and `phi2 c c' ∘ inr = phi2 c' c' ∘ inl`. -/
lemma phi2_inl : (phi2 c c').comp (AddMonoidHom.inl _ _) = (phi2 c c).comp (AddMonoidHom.inl _ _) := by
  refine AddMonoidHom.ext fun n => ?_
  change n.down • c.f + (0 : ULift.{w} ℤ).down • c'.f = n.down • c.f + (0 : ULift.{w} ℤ).down • c.f
  simp

lemma phi2_inr : (phi2 c c').comp (AddMonoidHom.inr _ _) = (phi2 c' c').comp (AddMonoidHom.inl _ _) := by
  refine AddMonoidHom.ext fun n => ?_
  change (0 : ULift.{w} ℤ).down • c.f + n.down • c'.f = n.down • c'.f + (0 : ULift.{w} ℤ).down • c'.f
  simp

lemma cls1_eq_left : cls1 c = cls (phi2 c c') (phi2_cocycles c c') (phi2_lc c c') (ULift.up 1, 0) := by
  have e1 := cls_comp (phi2 c c') (phi2_cocycles c c') (phi2_lc c c') (AddMonoidHom.inl _ _) (ULift.up 1)
  have e2 := cls_comp (phi2 c c) (phi2_cocycles c c) (phi2_lc c c) (AddMonoidHom.inl _ _) (ULift.up 1)
  rw [cls1, ← AddMonoidHom.inl_apply, ← e2, ← e1]
  exact cls_congr _ _ _ (phi2_inl c c').symm _ _ _

lemma cls1_eq_right : cls1 c' = cls (phi2 c c') (phi2_cocycles c c') (phi2_lc c c') (0, ULift.up 1) := by
  have e1 := cls_comp (phi2 c c') (phi2_cocycles c c') (phi2_lc c c') (AddMonoidHom.inr _ _) (ULift.up 1)
  have e2 := cls_comp (phi2 c' c') (phi2_cocycles c' c') (phi2_lc c' c') (AddMonoidHom.inl _ _) (ULift.up 1)
  rw [cls1, ← AddMonoidHom.inl_apply, ← e2, ← AddMonoidHom.inr_apply, ← e1]
  exact cls_congr _ _ _ (phi2_inr c c').symm _ _ _

/-- **The class map on single cocycles is well defined and injective on cohomology classes**: two continuous
cocycles have the same class in OpenAI's `H¹(Spec k, A)` iff they differ by a coboundary. -/
theorem cls1_eq_iff : cls1 c = cls1 c' ↔ ∃ m, ∀ σ, c.f σ - c'.f σ = m - rho A σ m := by
  rw [cls1_eq_left c c', cls1_eq_right c c', ← sub_eq_zero, ← cls_sub, cls_eq_zero_iff]
  refine exists_congr fun m => forall_congr' fun σ => ?_
  have e : phi2 c c' ((ULift.up 1, 0) - (0, ULift.up 1)) σ = c.f σ - c'.f σ := by
    simp [phi2, sub_eq_add_neg]
  rw [e, eq_sub_iff_add_eq, add_comm]

/-- In particular: a cocycle's class is zero iff it is a coboundary. -/
theorem cls1_eq_zero_iff : cls1 c = 0 ↔ ∃ m, ∀ σ, c.f σ = m - rho A σ m := by
  rw [cls1, cls_eq_zero_iff]
  refine exists_congr fun m => forall_congr' fun σ => ?_
  have e : phi2 c c (ULift.up 1, 0) σ = c.f σ := by simp [phi2]
  rw [e, eq_sub_iff_add_eq, add_comm]

end FFBSDGal

#print axioms FFBSDGal.shortExact
#print axioms FFBSDGal.cls_eq_zero_iff
#print axioms FFBSDGal.cls_add
#print axioms FFBSDGal.cls_comp
#print axioms FFBSDGal.cls1_eq_iff
#print axioms FFBSDGal.cls1_eq_zero_iff
