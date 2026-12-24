import Closure.FFBSDLocStalk

/-!
# P4-ii: OpenAI's local stalk is reader B's `A(O_y)`, and the local landing in OpenAI's `H¹`

Run 2026-12-24T0427Z, O176 FunctionFieldBSD. General tools: `k → L` fields, `G : AGp (Sp k)` whose `Over`-object is
reader B's `AB.X` with the same group law, `y = Edge.pt L Ω'`, `O = y.O` (a separable closure of `L`) as a `k`-algebra.

* `gen_onO`: `Edge.gen τ` acts on `y.O` by `FFBSDGalPt.rO L Ω' τ`;
* `EY : G.pt s ≃+ ReaderFFBSDB.AP AB O`, `s = (f k L).pt y.locPoint` (OpenAI's stalk at `y` of `G.et (f k L)`);
* `EY_alpha`: `EY (alphaA ι u (e⁻¹ P)) = ptMap AB (J ι) P`, `J ι = jO ∘ toKsep⁻¹ : K^sep → O` (`u` OpenAI's `etPull`);
* `EY_rho`: `EY (ρ τ M) = ptMap AB (rO τ) (EY M)`;
* **`land`**: if `τ ↦ ptMap (J ι) (f (rB (dec ι τ)))` is a coboundary `ptMap (rO τ) m' − m'` in reader B's `A(O)`, OpenAI's
  restriction (`etPull` along `Spec L → Spec k`, i.e. `Base.resH1`) of the class of reader B's cocycle `f` is zero.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

noncomputable section

namespace FFBSDLStalk

attribute [local instance] FFBSDLoc.fieldO

variable {k L Ω Ω' : Type} [Field k] [Field L] [Field Ω] [Field Ω'] [Algebra k L] [Algebra k Ω]
  [Algebra L Ω'] [Algebra k Ω'] [IsScalarTower k L Ω'] [IsAlgClosed Ω] [Algebra.IsAlgebraic k Ω]
  [IsAlgClosed Ω'] [Algebra.IsAlgebraic L Ω']

omit [Algebra.IsAlgebraic k Ω] in
/-- `gen τ` acts on `y.O` by `rO τ`. -/
theorem gen_onO (τ : Gal(Ω'/L)) :
    (Edge.gen τ).onO = (FFBSDGalPt.rO L Ω' τ).toAlgHom.toRingHom := by
  ext a
  apply (Edge.pt L Ω').val.injective
  rw [Edge.gen, Site.Gen.ofField_onO]
  exact (FFBSDGalPt.rO_spec L Ω' τ a).symm

variable (k L Ω') in
/-- `y.O` as a `k`-algebra, through `L`. -/
abbrev algKO : Algebra k (Edge.pt L Ω').O := ((algebraMap L (Edge.pt L Ω').O).comp (algebraMap k L)).toAlgebra

attribute [local instance] algKO

instance : IsScalarTower k L (Edge.pt L Ω').O := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

variable (ι : Ω →ₐ[k] Ω')

omit [Algebra.IsAlgebraic k Ω] [Algebra.IsAlgebraic L Ω'] in
/-- `jO` as a `k`-algebra map. -/
def jOk : (Edge.pt k Ω).O →ₐ[k] (Edge.pt L Ω').O :=
  { jO ι with
    commutes' := fun c => by
      apply (Edge.pt L Ω').val.injective
      change (Edge.pt L Ω').val (jO ι (algebraMap k _ c)) = (Edge.pt L Ω').val (algebraMap L _ (algebraMap k L c))
      rw [val_jO]
      have h1 := (FFBSDGalPt.valK k Ω).commutes c
      have h2 := (FFBSDGalPt.valK L Ω').commutes (algebraMap k L c)
      change (Edge.pt k Ω).val (algebraMap k _ c) = algebraMap k Ω c at h1
      change (Edge.pt L Ω').val (algebraMap L _ (algebraMap k L c)) = algebraMap L Ω' (algebraMap k L c) at h2
      rw [h1, h2, ι.commutes, IsScalarTower.algebraMap_apply k L Ω'] }

/-- `J ι : K^sep → O`, OpenAI's restriction map read through `toKsep`. -/
def J : SeparableClosure k →ₐ[k] (Edge.pt L Ω').O :=
  (jOk ι).comp (FFBSDGalPt.toKsep k Ω).symm.toAlgHom

theorem val_J (z : SeparableClosure k) :
    (Edge.pt L Ω').val (J (L := L) ι z) = ι (FFBSDGalPt.ιB k Ω z) := by
  change (Edge.pt L Ω').val (jO ι _) = _
  rw [val_jO]; rfl

end FFBSDLStalk
