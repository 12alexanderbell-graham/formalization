import Mathlib
import Readings.PadicB
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge
import Closure.PadicGKConverse
import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Gross–Kuz'min: frozen statement ⇒ reader B (run 2026-12-16T0827Z)

`gross_kuzmin_closes_B` derives reader B's `reading_gross_kuzmin` from the frozen
`grossKuzmin_localNormLog`. The extra ingredient over the converse is rationality: for `u ≠ 0`
and `v` above `p`, `∑_{σ inducing v} log σ(u)` lies in the image of `ℚ_[p]`. Following OpenAI's
`NormLog.sum_fiber`: the embeddings inducing `v` are the fiber of `PPlace.ofHom p` over `v`, which
is in bijection with the `ℚ_[p]`-embeddings of the completion `F_v` into `ℂ_[p]`; so the product of
the `σ(u)` is the local norm `N_{F_v/ℚ_p}(u) ∈ ℚ_[p]`, and `log` of it is the sum of the logs and
lies in the image of `ℚ_[p]` (functoriality of the normalized logarithm, `IsLog.map`).
-/

namespace TargetO.PadicGK

open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith

section Rationality

variable (p : ℕ) [hp : Fact p.Prime]

/-- `log` of a finite product of nonzero elements is the sum of the logs. -/
lemma log_prod {ι : Type*} (s : Finset ι) (a : ι → ℂ_[p]) (h : ∀ i ∈ s, a i ≠ 0) :
    PadicComplex.log (∏ i ∈ s, a i) = ∑ i ∈ s, PadicComplex.log (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using TargetO.PadicLog.IsLog.one (TargetO.PadicLog.isLog p)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      (TargetO.PadicLog.isLog p).mul (h j (Finset.mem_insert_self j s))
        (Finset.prod_ne_zero_iff.2 fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

/-- `log` of an element of `ℚ_[p]` lies in the image of `ℚ_[p]`. -/
lemma log_algebraMap_mem (y : ℚ_[p]) :
    ∃ z : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] z = PadicComplex.log (algebraMap ℚ_[p] ℂ_[p] y) := by
  obtain ⟨f, hf⟩ := TargetO.PadicLog.exists_log (K := ℚ_[p]) p
  refine ⟨f y, ?_⟩
  have hi : Isometry (algebraMap ℚ_[p] ℂ_[p]) :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => norm_algebraMap' ℂ_[p] x)
  exact TargetO.PadicLog.IsLog.map hf (TargetO.PadicLog.isLog p)
    (TargetO.PadicLog.LogTheory.approximation_of_proper p) (algebraMap ℚ_[p] ℂ_[p]) hi y

variable (F : Type) [Field F] [NumberField F]

/-- The `p`-place of OpenAI's API attached to a prime above `p`. -/
def toPPlace (v : ReaderPadicB.SpPlaces p F) : PPlace F p :=
  ⟨v.1, (FinPlace.prime_mem_iff v.1 p hp.out).1 v.2⟩

/-- The fiber of `PPlace.ofHom p` over `v` is the set of embeddings inducing `v`. -/
lemma ofHom_eq_iff_induces (v : ReaderPadicB.SpPlaces p F) (σ : F →+* ℂ_[p]) :
    PPlace.ofHom p σ = toPPlace p F v ↔ ReaderPadicB.Induces p F σ v.1 := by
  constructor
  · intro h x
    rw [← PPlace.abv_ofHom p σ, h]
    exact (FinPlace.abv_lt_one_iff (toPPlace p F v).val x).symm
  · intro h
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    ext x
    rw [← FinPlace.abv_lt_one_iff (PPlace.ofHom p σ).val x, PPlace.abv_ofHom]
    exact (h x).symm

open Classical in
/-- Rationality of the local-norm logarithm. -/
lemma localNormLog_rat (u : Fˣ) (v : ReaderPadicB.SpPlaces p F) :
    ∃ y : ℚ_[p], algebraMap ℚ_[p] ℂ_[p] y = ReaderPadicB.localNormLog p F u v := by
  set w := toPPlace p F v with hw
  have hfilter : (Finset.univ.filter fun σ : F →+* ℂ_[p] => ReaderPadicB.Induces p F σ v.1) =
      Finset.univ.filter fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = w :=
    Finset.filter_congr fun σ _ => (ofHom_eq_iff_induces p F v σ).symm
  have hsum : ReaderPadicB.localNormLog p F u v =
      ∑ σ : {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = w}, PadicComplex.log (σ.val (u : F)) := by
    rw [ReaderPadicB.localNormLog, TargetO.PadicLog.logB_eq_log p, hfilter]
    exact Finset.sum_subtype _ (fun σ => by simp) _
  have hprod : (∏ σ : {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = w}, σ.val (u : F)) =
      algebraMap ℚ_[p] ℂ_[p]
        (Algebra.norm ℚ_[p] (algebraMap F w.place.Completion (u : F))) := by
    rw [Algebra.norm_eq_prod_embeddings ℚ_[p] ℂ_[p]]
    exact Fintype.prod_equiv (w.extensionEquiv ℂ_[p]) _ _
      (fun σ => (w.extension_apply σ.val σ.property (u : F)).symm)
  obtain ⟨z, hz⟩ := log_algebraMap_mem p
    (Algebra.norm ℚ_[p] (algebraMap F w.place.Completion (u : F)))
  refine ⟨z, ?_⟩
  rw [hz, ← hprod, log_prod p _ _ (fun σ _ => (map_ne_zero σ.val).2 u.ne_zero), hsum]

end Rationality

open Classical in
theorem gross_kuzmin_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicB.reading_gross_kuzmin := by
  intro p _ F _ _
  let logNorm (u : F) (v : OAI.NumberTheory.Transcendence.PadicLogarithms.PrimeAbove F p) :
      ℚ_[p] :=
    Classical.epsilon fun y =>
      algebraMap ℚ_[p] ℂ_[p] y =
        ∑ᶠ σ : F →+* ℂ_[p],
          if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
            PadicComplex.log (σ u)
          else 0
  have hF : ∀ x, x ∈ Submodule.span ℚ_[p]
      (Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F))) ↔ ∑ᶠ v, x v = 0 :=
    fun x => h F p x
  let L : (OAI.NumberTheory.Transcendence.PadicLogarithms.PrimeAbove F p → ℚ_[p]) →ₗ[ℚ_[p]]
      (ReaderPadicB.SpPlaces p F → ℂ_[p]) :=
    { toFun := fun z v => algebraMap ℚ_[p] ℂ_[p] (z v)
      map_add' := fun a b => by funext v; simp
      map_smul' := fun c a => by funext v; simp [Algebra.smul_def] }
  have hL : ∀ z, L z = fun v => algebraMap ℚ_[p] ℂ_[p] (z v) := fun z => rfl
  -- every local-norm vector is rational, so the frozen `epsilon` meets its spec
  have key : ∀ w : Fˣ, L (logNorm (w : F)) = fun v => ReaderPadicB.localNormLog p F w v := by
    intro w
    funext v
    obtain ⟨y, hy⟩ := localNormLog_rat p F w v
    have hspec : algebraMap ℚ_[p] ℂ_[p] (logNorm (w : F) v) =
        ∑ᶠ σ : F →+* ℂ_[p],
          if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
            PadicComplex.log (σ (w : F))
          else 0 :=
      Classical.epsilon_spec (p := fun y => algebraMap ℚ_[p] ℂ_[p] y =
        ∑ᶠ σ : F →+* ℂ_[p],
          if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
            PadicComplex.log (σ (w : F))
          else 0) ⟨y, hy.trans (frozen_sum_eq p F w v).symm⟩
    exact hspec.trans (frozen_sum_eq p F w v)
  have hrange : L '' Set.range (fun u : (PInt p F)ˣ => logNorm ((u : PInt p F) : F)) =
      Set.range (fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
        (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) := by
    rw [← Set.range_comp]
    ext y
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨⟨_, isPUnit_toF p F u⟩, (key _).symm⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      obtain ⟨u, hu⟩ := exists_toF_eq p F w hw
      refine ⟨u, ?_⟩
      have hw' : ((u : PInt p F) : F) = (w : F) := congrArg Units.val hu
      show L (logNorm ((u : PInt p F) : F)) = _
      rw [hw']
      exact key w
  ext y
  rw [← hrange, ← Submodule.map_span, Submodule.map_coe]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, (hF x).1 hx, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (hF z).2 hz, (hL z).symm⟩

end TargetO.PadicGK

#print axioms TargetO.PadicGK.gross_kuzmin_closes_B
