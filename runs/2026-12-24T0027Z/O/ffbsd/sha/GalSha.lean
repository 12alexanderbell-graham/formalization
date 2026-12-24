import Closure.FFBSDGalExt
import Readings.FFBSDB

/-!
# The Ш link for reader B, modulo two named bridges (piece P5's scaffold)

Run 2026-12-24T0027Z, O176 FunctionFieldBSD, `../ROUTE.md`. Any abelian sheaf `A` on OpenAI's `EtSite (Sp k)`.

* `Bridge A act'` (piece P3, a named structure, not yet built for OpenAI's `A.et`): a group isomorphism
  `r : Gal(Ω/k) ≃* G'`, continuous, and an isomorphism `e` of the stalk at `pt k Ω` with a module `M'` carrying the
  reader's action `act'`, intertwining OpenAI's action `rho A` with `act'`.
* Given a bridge, every reader cocycle `f' : G' → M'` (locally constant, `f' (g h) = f' g + act' g (f' h)`) has a
  class `clsB f'` in OpenAI's `H¹(Spec k, A)`, and `clsB f' = clsB f''` iff `f' - f''` is a reader coboundary
  (`clsB_eq_iff`, from `cls1_eq_iff`).
* `finite_quot_of_bridge`: if every cocycle satisfying a predicate `LT` has its class in a finite subgroup `S`
  (piece P4, the landing hypothesis), the reader's quotient of `LT`-cocycles by coboundaries is finite.
* `readerB_sha_finite_of_bridge`: the instance for reader B's `Sha` (its own definition, unchanged, at universe 0):
  `Finite (ReaderFFBSDB.Sha D A σ)` from a bridge for `galAct A` and the landing of every everywhere locally
  trivial cocycle in a finite subgroup (for OpenAI's `B.Sha A = B.shaKer A`, finite by `TheoremA.bsd`).
-/

open CategoryTheory Limits AlgebraicGeometry MonObj CartesianMonoidalCategory MonoidalCategory Topology
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDGal

universe w
variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
variable {A : AbSh.{1, w} (Edge.site k)}
variable {G' : Type*} [Group G'] [TopologicalSpace G'] {M' : Type*} [AddCommGroup M']

variable (A Ω) in
/-- Piece P3 as data: OpenAI's stalk and Galois group against the reader's. -/
structure Bridge (act' : G' → M' →+ M') where
  r : Gal(Ω/k) ≃* G'
  r_cont : Continuous r
  e : A.stalk (Edge.pt k Ω) ≃+ M'
  e_act : ∀ σ m, e (rho A σ m) = act' (r σ) (e m)

variable {act' : G' → M' →+ M'}

/-- The reader's cocycle condition (reader B's `IsCocycle`, for an abstract action). -/
def IsCocycle' (act' : G' → M' →+ M') (f : G' → M') : Prop :=
  IsLocallyConstant f ∧ ∀ g h, f (g * h) = f g + act' g (f h)

lemma Bridge.e_symm_act (b : Bridge Ω A act') (σ : Gal(Ω/k)) (y : M') :
    b.e.symm (act' (b.r σ) y) = rho A σ (b.e.symm y) := by
  apply b.e.injective
  rw [AddEquiv.apply_symm_apply, b.e_act, AddEquiv.apply_symm_apply]

/-- A reader cocycle as a cocycle for OpenAI's action. -/
def Bridge.cocycle (b : Bridge Ω A act') (f : G' → M') (hf : IsCocycle' act' f) : Cocycle A Ω where
  f σ := b.e.symm (f (b.r σ))
  lc := (hf.1.comp_continuous b.r_cont).comp _
  cond σ τ := by
    change b.e.symm (f (b.r (σ * τ))) = b.e.symm (f (b.r σ)) + rho A σ (b.e.symm (f (b.r τ)))
    rw [map_mul, hf.2, map_add, b.e_symm_act]

/-- The class of a reader cocycle in OpenAI's `H¹(Spec k, A)`. -/
def Bridge.cls (b : Bridge Ω A act') (f : G' → M') (hf : IsCocycle' act' f) : A.H 1 :=
  cls1 (b.cocycle f hf)

/-- Two reader cocycles have the same class iff they differ by a reader coboundary
(reader B's relation `f g - f' g = act' g m - m`). -/
theorem Bridge.cls_eq_iff (b : Bridge Ω A act') {f f' : G' → M'} (hf : IsCocycle' act' f)
    (hf' : IsCocycle' act' f') :
    b.cls f hf = b.cls f' hf' ↔ ∃ m : M', ∀ g, f g - f' g = act' g m - m := by
  change cls1 (b.cocycle f hf) = cls1 (b.cocycle f' hf') ↔ _
  rw [cls1_eq_iff]
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨-b.e m, fun g => ?_⟩
    obtain ⟨σ, rfl⟩ := b.r.surjective g
    have h := congrArg b.e (hm σ)
    change b.e (b.e.symm (f (b.r σ)) - b.e.symm (f' (b.r σ))) = b.e (m - rho A σ m) at h
    rw [map_sub, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, b.e_act] at h
    rw [h, map_neg]; abel
  · rintro ⟨m, hm⟩
    refine ⟨-b.e.symm m, fun σ => ?_⟩
    apply b.e.injective
    change b.e (b.e.symm (f (b.r σ)) - b.e.symm (f' (b.r σ))) = b.e (-b.e.symm m - rho A σ (-b.e.symm m))
    rw [map_sub, map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, b.e_act, map_neg,
      map_neg, AddEquiv.apply_symm_apply, hm]
    abel

/-- **Finiteness transfer** (piece P5 with P3 and P4 as hypotheses): if the class of every reader cocycle
satisfying `LT` lies in a finite subgroup `S` of OpenAI's `H¹`, the reader's quotient is finite. -/
theorem finite_quot_of_bridge (b : Bridge Ω A act') (LT : (G' → M') → Prop) (S : AddSubgroup (A.H 1))
    [Finite S] (hland : ∀ f (hf : IsCocycle' act' f), LT f → b.cls f hf ∈ S) :
    Finite (Quot (fun f f' : {f : G' → M' // IsCocycle' act' f ∧ LT f} =>
      ∃ m : M', ∀ g, f.1 g - f'.1 g = act' g m - m)) := by
  let φ : Quot (fun f f' : {f : G' → M' // IsCocycle' act' f ∧ LT f} =>
      ∃ m : M', ∀ g, f.1 g - f'.1 g = act' g m - m) → S :=
    Quot.lift (fun f => ⟨b.cls f.1 f.2.1, hland f.1 f.2.1 f.2.2⟩)
      (fun f f' h => Subtype.ext ((b.cls_eq_iff f.2.1 f'.2.1).mpr h))
  refine Finite.of_injective φ ?_
  rintro ⟨f⟩ ⟨f'⟩ h
  exact Quot.sound ((b.cls_eq_iff f.2.1 f'.2.1).mp (congrArg Subtype.val h))

/-- **Reader B's `Ш(A/K)` is finite, given the two bridges** (universe 0): reader B's own `Sha`, unchanged. -/
theorem readerB_sha_finite_of_bridge (D : ReaderFFBSDB.CurveData.{0})
    (AB : ReaderFFBSDB.AbelianVariety D.K) (σ : ∀ x : D.Place, ReaderFFBSDB.Ksep D →ₐ[D.K] ReaderFFBSDB.Lx D x)
    [Algebra D.K Ω] [Algebra.IsAlgebraic D.K Ω] (A : AbSh.{1, w} (Edge.site D.K))
    (b : Bridge Ω A (fun g => ReaderFFBSDB.galAct AB g)) (S : AddSubgroup (A.H 1)) [Finite S]
    (hland : ∀ f (hf : IsCocycle' (fun g => ReaderFFBSDB.galAct AB g) f),
      (∀ x, ReaderFFBSDB.LocallyTrivial D AB σ x f) → b.cls f hf ∈ S) :
    Finite (ReaderFFBSDB.Sha D AB σ) :=
  finite_quot_of_bridge b _ S hland

end FFBSDGal
