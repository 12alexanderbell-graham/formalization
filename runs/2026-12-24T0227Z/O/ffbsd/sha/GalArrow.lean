import Closure.FFBSDGalGen
import Closure.FFBSDGalDec

/-!
# Arrows of sheaves along `Spec L → Spec k` from equivariant maps at the base points

Run 2026-12-24T0227Z, O176 FunctionFieldBSD, sub-piece of P4 (`../ROUTE.md`). General tool, OpenAI's sites, any
characteristic: `k → L` fields (for O176, `L = K_v`), `Ω` an algebraic closure of `k`, `Ω'` of `L`,
`ι : Ω →ₐ[k] Ω'`, `base = EtSite.map (Spec L → Spec k)`.

* `pi ι : Gen (pt k Ω) (base (pt L Ω'))`, OpenAI's `Site.Gen.ofField (Spec ι)`;
* `push_gen_comp`: pushing `Edge.gen τ` (`τ : Gal(Ω'/L)`) along `base` and composing with `pi ι` is
  `pi ι ∘ Edge.gen (dec ι τ)` (`FFBSDDec.dec`, the decomposition map);
* `act_pull`: so on the pulled-back stalk `M.stalk (base (pt L Ω'))`, transported to `M.stalk (pt k Ω)` by `pi ι`,
  `τ` acts as `dec ι τ`;
* **`arrow`**: for sheaves `M` on `Spec k`, `M'` on `Spec L` and an additive `α` between their stalks at the base
  points with `α (dec ι τ • m) = τ • α m`, an `AbSh.Arrow M M'` over `base` (OpenAI's `Arrow.ofHom` of the sheaf map
  from the pullback given by OpenAI's `Edge.Gen.hom`, any characteristic), with **`arrow_app`**:
  `arrow.app (pt L Ω') (pi ι • m) = α m`.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDArrow

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  [IsAlgClosed Ω'] (ι : Ω →ₐ[k] Ω')

variable (k L) in
/-- `Spec L → Spec k`. -/
abbrev f : Sp L ⟶ Sp k := Sp.map (algebraMap k L)

variable (k L) in
/-- The map of OpenAI's étale sites. -/
abbrev base : Geom (Edge.site L) (Edge.site k) := EtSite.map (f k L)

omit [Algebra.IsAlgebraic k Ω] in
lemma e_pi : Sp.map (ι : Ω →+* Ω') ≫ (Edge.pt k Ω).hom = ((base k L).pt (Edge.pt L Ω')).hom := by
  change Sp.map _ ≫ (Edge.pt k Ω).hom = (Edge.pt L Ω').hom ≫ f k L
  rw [Edge.pt_hom, Edge.pt_hom, ← Sp.map_comp, ← Sp.map_comp]
  congr 1
  ext c
  simp [← IsScalarTower.algebraMap_apply]

/-- The generization `pt k Ω → base (pt L Ω')` given by `ι`. -/
def pi : (Edge.site k).Gen (Edge.pt k Ω) ((base k L).pt (Edge.pt L Ω')) :=
  Site.Gen.ofField (Sp.map (ι : Ω →+* Ω')) (e_pi ι)

lemma ofField_congr {X : Scheme} {x y : X.GeomPt} {a b : Sp y.Ω ⟶ Sp x.Ω} (h : a = b)
    (ea : a ≫ x.hom = y.hom) (eb : b ≫ x.hom = y.hom) :
    Site.Gen.ofField a ea = Site.Gen.ofField b eb := by
  subst h; rfl

theorem push_gen_comp (τ : Gal(Ω'/L)) :
    ((Edge.gen τ).push (base k L)).comp (pi ι) = (pi ι).comp (Edge.gen (FFBSDDec.dec ι τ)) := by
  rw [Edge.gen, Site.Gen.ofField_push, pi, Edge.gen, ← Site.Gen.ofField_comp, ← Site.Gen.ofField_comp]
  apply ofField_congr
  rw [Edge.sp, Edge.sp, ← Sp.map_comp, ← Sp.map_comp]
  congr 1
  ext x
  exact (FFBSDDec.dec_spec ι τ x).symm

theorem act_pull (M : AbSh (Edge.site k)) (τ : Gal(Ω'/L)) (m : M.stalk (Edge.pt k Ω)) :
    (Edge.gen τ).act ((base k L).pullSheets M.sheets) ((pi ι).act M.sheets m) =
      (pi ι).act M.sheets ((Edge.gen (FFBSDDec.dec ι τ)).act M.sheets m) := by
  rw [← Site.Gen.push_act, ← Site.Gen.comp_act, push_gen_comp, Site.Gen.comp_act]

/-- `pi ι` on stalks, as an additive equivalence. -/
def piEquiv (M : AbSh (Edge.site k)) :
    M.stalk (Edge.pt k Ω) ≃+ M.stalk ((base k L).pt (Edge.pt L Ω')) :=
  AddEquiv.ofBijective ((pi ι).actAdd M.sheets) ((Site.Gen.ofField_isIso _ _).act_bijective M.sheets)

lemma piEquiv_apply (M : AbSh (Edge.site k)) (m : M.stalk (Edge.pt k Ω)) :
    piEquiv (L := L) ι M m = (pi (L := L) ι).act M.sheets m := rfl

variable (M : AbSh (Edge.site k)) (M' : AbSh (Edge.site L))
  (α : M.stalk (Edge.pt k Ω) →+ M'.stalk (Edge.pt L Ω'))

/-- The stalk map at `pt L Ω'` of the arrow, on the pulled-back sheaf. -/
def hY : ((base k L).pullAb M).stalk (Edge.pt L Ω') →+ M'.stalk (Edge.pt L Ω') :=
  α.comp (piEquiv ι M).symm.toAddMonoidHom

variable (hα : ∀ τ m, α ((Edge.gen (FFBSDDec.dec ι τ)).act M.sheets m) = (Edge.gen τ).act M'.sheets (α m))
include hα

theorem hY_equivariant (τ : Gal(Ω'/L)) (v : ((base k L).pullAb M).stalk (Edge.pt L Ω')) :
    hY ι M M' α ((Edge.gen τ).act ((base k L).pullAb M).sheets v) =
      (Edge.gen τ).act M'.sheets (hY ι M M' α v) := by
  obtain ⟨m, rfl⟩ := (piEquiv ι M).surjective v
  change α ((piEquiv ι M).symm ((Edge.gen τ).act ((base k L).pullSheets M.sheets) ((pi ι).act M.sheets m))) =
    (Edge.gen τ).act M'.sheets (α ((piEquiv ι M).symm (piEquiv ι M m)))
  rw [act_pull, ← piEquiv_apply (L := L), AddEquiv.symm_apply_apply, AddEquiv.symm_apply_apply, hα]

variable [Algebra.IsAlgebraic L Ω']

/-- **The Arrow `M → M'` over `Spec L → Spec k`** determined by an equivariant map at the base points. -/
def arrow : M.Arrow M' :=
  AbSh.Arrow.ofHom (base k L)
    ((Edge.Gen.hom _ _ (hY ι M M' α)).mp (hY_equivariant ι M M' α hα)).exists.choose

theorem arrow_base : (arrow ι M M' α hα).base = base k L := rfl

theorem arrow_app (m : M.stalk (Edge.pt k Ω)) :
    (arrow ι M M' α hα).app (Edge.pt L Ω') ((pi ι).act M.sheets m) = α m := by
  have h := ((Edge.Gen.hom _ _ (hY ι M M' α)).mp (hY_equivariant ι M M' α hα)).exists.choose_spec
  change (((Edge.Gen.hom _ _ (hY ι M M' α)).mp (hY_equivariant ι M M' α hα)).exists.choose).app
    (Edge.pt L Ω') (piEquiv ι M m) = α m
  rw [h]
  change α ((piEquiv ι M).symm (piEquiv ι M m)) = α m
  rw [AddEquiv.symm_apply_apply]

end FFBSDArrow
