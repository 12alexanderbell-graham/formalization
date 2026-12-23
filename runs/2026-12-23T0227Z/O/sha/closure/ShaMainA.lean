import OAI.NumberTheory.ShaFiniteness
import Closure.ShaDecA

/-!
# O176 ShaFiniteness, reader A closed UNCONDITIONALLY from OpenAI's internal theorem (run 2026-12-23T0227Z)

OpenAI's library states, next to the comparator headline, its own `OAI.NumberTheory.ShaFiniteness.MainStatement`:
`∀ E : WeierstrassCurve ℚ, E.IsElliptic → Finite (Sha E)` with `Sha E = ker (Galois.localization E)`, the localization
`H¹(ℚ, E(ℚ̄)) → H¹(ℝ, E(ℝ̄)) × ∏_p H¹(ℚ_p, E(ℚ̄_p))` with LOCAL points `E(K̄_v)` (the textbook local condition, as
every blind reader wrote it), proved as `OAI.NumberTheory.ShaFiniteness.main` (standard axioms). The frozen comparator
statement is the weaker, decomposition-group form (`Closure.ShaDecA`); OpenAI derives it from `main`.

This module closes reader A's claim from `main` with no bridge: reader A's `Sha W` injects into OpenAI's `Sha W`
(same cocycles: locally constant = continuous to the discrete points; same embedding `IsAlgClosed.lift`, same
restriction by `resG_spec`/`emb_res`). So `LocalInj` is not needed for the claim; it is needed only to say that the
frozen comparator statement by itself says the textbook thing.
-/

namespace ShaMainA
open OAI.NumberTheory.ShaFiniteness ReaderShaA WeierstrassCurve
open scoped Classical
noncomputable section

variable (W : WeierstrassCurve ℚ)

lemma mem_cocycles_iff (f : Field.absoluteGaloisGroup ℚ → Pts W (AlgebraicClosure ℚ)) :
    f ∈ Galois.cocycles W ℚ Qbar ↔ f ∈ ReaderShaA.cocycles _ _ (galAct W ℚ) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h2, ?_⟩
    show @Continuous _ _ _ ⊥ f
    exact @Continuous.mk _ _ _ ⊥ f (fun s _ => h1 s)
  · rintro ⟨h1, h2⟩
    have h2' : @Continuous _ _ _ ⊥ f := h2
    exact ⟨fun s => @Continuous.isOpen_preimage _ _ _ ⊥ f h2' s (@isOpen_discrete _ ⊥ (discreteTopology_bot _) s), h1⟩

/-- Reader A's restriction is OpenAI's `resG` for the same embedding. -/
lemma resG_eq (K : Type) [Field K] [CharZero K] [Algebra ℚ K] (σ : Field.absoluteGaloisGroup K) :
    Galois.resG K (Galois.embedding K) σ = res K σ := by
  apply AlgEquiv.ext
  intro x
  apply (emb K).injective
  have h1 := Galois.resG_spec K (Galois.embedding K) σ x
  have h2 := emb_res K σ x
  exact h1.trans h2.symm

/-- OpenAI's local condition at `K` on a global cocycle is reader A's. -/
lemma loc_iff (K : Type) [Field K] [CharZero K] [Algebra ℚ K] (f : ReaderShaA.cocycles _ _ (galAct W ℚ)) :
    Galois.res W K (Galois.embedding K)
        (QuotientAddGroup.mk (⟨f.1, (mem_cocycles_iff W f.1).2 f.2⟩ : Galois.cocycles W ℚ Qbar)) = 0 ↔
      resHom W K f.1 ∈ ReaderShaA.coboundaries _ _ (galAct W K) := by
  rw [Galois.res, QuotientAddGroup.map_mk, QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  constructor
  · rintro ⟨P, hP⟩
    refine ⟨P, fun σ => ?_⟩
    have := congrArg (fun c : Galois.cocycles W K (AlgebraicClosure K) => c.1 σ) hP
    show Affine.Point.map (emb K) (f.1 (res K σ)) = _
    rw [← resG_eq]
    exact this.symm
  · rintro ⟨P, hP⟩
    refine ⟨P, Subtype.ext (funext fun σ => ?_)⟩
    have := hP σ
    show Galois.act W σ P - P = Galois.incl W (Galois.embedding K) (f.1 (Galois.resG K (Galois.embedding K) σ))
    rw [show Galois.resG K (Galois.embedding K) σ = (res K σ : Gal(Qbar/ℚ)) from resG_eq K σ]
    exact this.symm

/-- Reader A's `Sha W` injects into OpenAI's internal `Sha W`. -/
def toMain (x : ReaderShaA.Sha W) : OAI.NumberTheory.ShaFiniteness.Sha W :=
  let f := Quotient.out (x.1 : H1Gal W ℚ)
  ⟨QuotientAddGroup.mk (⟨f.1, (mem_cocycles_iff W f.1).2 f.2⟩ : Galois.cocycles W ℚ Qbar), by
    have hx : locResAll W (QuotientAddGroup.mk f) = 0 := by
      have := x.2
      rwa [show (QuotientAddGroup.mk f : H1Gal W ℚ) = x.1 from Quotient.out_eq _]
    simp only [locResAll, AddMonoidHom.prod_apply, Prod.mk_eq_zero] at hx
    show Galois.localization W _ = 0
    simp only [Galois.localization, AddMonoidHom.prod_apply, Prod.mk_eq_zero]
    refine ⟨(loc_iff W ℝ f).2 ((locRes_mk_eq_zero_iff W ℝ f).1 hx.1), funext fun p => ?_⟩
    exact (loc_iff W ℚ_[p] f).2 ((locRes_mk_eq_zero_iff W ℚ_[p] f).1 (congrFun hx.2 p))⟩

lemma toMain_injective : Function.Injective (toMain W) := by
  intro x y hxy
  have h := congrArg Subtype.val hxy
  simp only [toMain] at h
  rw [QuotientAddGroup.eq, AddMonoidHom.mem_range] at h
  obtain ⟨P, hP⟩ := h
  apply Subtype.ext
  rw [← Quotient.out_eq (x.1 : H1Gal W ℚ), ← Quotient.out_eq (y.1 : H1Gal W ℚ)]
  apply QuotientAddGroup.eq.2
  rw [AddSubgroup.mem_addSubgroupOf]
  refine ⟨P, fun σ => ?_⟩
  have := congrArg (fun c : Galois.cocycles W ℚ Qbar => c.1 σ) hP
  exact this.symm

/-- **Reader A's claim, closed from OpenAI's library (`OAI.NumberTheory.ShaFiniteness.main`), no bridge.** -/
theorem readerA_of_main : ∀ (E : WeierstrassCurve ℚ), E.IsElliptic → Finite (ReaderShaA.Sha E) := fun E hE =>
  haveI := main E hE
  Finite.of_injective _ (toMain_injective E)

end
end ShaMainA

#print axioms ShaMainA.readerA_of_main
