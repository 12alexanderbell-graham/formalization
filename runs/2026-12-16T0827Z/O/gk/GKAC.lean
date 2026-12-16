import Mathlib
import Readings.PadicA
import Readings.PadicB
import Readings.PadicC
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge
import Closure.PadicGKConverse
import Closure.PadicGKForward
import OAI.NumberTheory.Transcendence.Arith.Place.Defs
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import OAI.NumberTheory.Transcendence.Arith.Place.Padic

/-!
# Gross–Kuz'min: frozen statement ⇔ readers A and C (run 2026-12-16T0827Z)

Both directions go through reader B (`gross_kuzmin_closes_B`, `gross_kuzmin_of_B`): for every
number field `F : Type` the statements of A and C are equivalent to B's.

* Places: A's and C's places are classes of embeddings `F → ℂ_p` under equal norms. The class of
  `σ` is sent to the prime `PPlace.ofHom p σ` (as an element of B's `SpPlaces`); this is a bijection
  (`placeEquiv`): two embeddings give the same `PPlace` iff their norms agree (`ofHom_eq_iff`,
  `abv_ofHom`), and every `PPlace` has a nonempty fiber (`card_fiber`, `ℂ_p` algebraically closed).
  An embedding lies in the class `v` iff it `Induces` the prime of `v` (`mk_eq_iff`).
* Local norms: `log ∏ σ u = ∑ log σ u` (`log_prod`) and A's `logp` / C's `log` agree with
  `PadicComplex.log` off `0` (`logA_eq_log`, `logC_eq`), so A's / C's vector is B's
  `localNormLog` composed with `placeEquiv`.
* `p`-units: A's `IsPUnit` (`∃ n, p^n u, p^n u⁻¹` integral) is B's valuation condition through
  `𝓞_F[1/p]` (`mem_PInt_iff`); C's `pUnitSet` is B's condition verbatim.
* Right-hand sides: `{x | x ∈ ℚ_p-valued, ∑ = 0}` transported along the place bijection.
* Universes: A's field is `F : Type u`. It is replaced by a ring-isomorphic copy in `Type`
  (its image in `AlgebraicClosure ℚ`), and A's statement is invariant under ring isomorphisms
  (`stmtA_iff_of_ringEquiv`).
-/

universe u

namespace TargetO.PadicGK

open NumberField IsDedekindDomain OAI.NumberTheory.Transcendence.Arith

/-! ### Generic transport of span equalities along a bijection of index types -/

section Transport

variable (p : ℕ) [Fact p.Prime]

/-- A's (and C's, after `finsum = sum`) right-hand side. -/
def RA (I : Type*) [Fintype I] : Set (I → ℂ_[p]) :=
  {x | (∀ v, x v ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∑ v, x v = 0}

/-- B's right-hand side. -/
def RB (J : Type*) : Set (J → ℂ_[p]) :=
  {y | ∃ z : J → ℚ_[p], ∑ᶠ v, z v = 0 ∧ y = fun v => algebraMap ℚ_[p] ℂ_[p] (z v)}

lemma RA_eq_RB (J : Type*) [Fintype J] : RA p J = RB p J := by
  ext y
  constructor
  · rintro ⟨hr, hs⟩
    choose z hz using hr
    refine ⟨z, ?_, funext fun w => (hz w).symm⟩
    apply (algebraMap ℚ_[p] ℂ_[p]).injective
    rw [finsum_eq_sum_of_fintype, map_sum, map_zero]
    simpa [hz] using hs
  · rintro ⟨z, hz, rfl⟩
    refine ⟨fun w => ⟨z w, rfl⟩, ?_⟩
    rw [← map_sum, ← finsum_eq_sum_of_fintype, hz, map_zero]

lemma RA_comp {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J) :
    RA p I = (fun y : J → ℂ_[p] => y ∘ e) '' RA p J := by
  ext x
  constructor
  · rintro ⟨hr, hs⟩
    refine ⟨x ∘ e.symm, ⟨fun w => hr _, ?_⟩, ?_⟩
    · rw [← hs]
      exact Equiv.sum_comp e.symm x
    · funext v
      simp
  · rintro ⟨y, ⟨hr, hs⟩, rfl⟩
    refine ⟨fun v => hr (e v), ?_⟩
    rw [← hs]
    exact Equiv.sum_comp e y

lemma comp_injective {I J : Type*} (e : I ≃ J) :
    Function.Injective (fun y : J → ℂ_[p] => y ∘ e) := fun a b h =>
  funext fun j => by simpa using congrFun h (e.symm j)

lemma span_comp_equiv {I J : Type*} (e : I ≃ J) (X : Set (J → ℂ_[p])) :
    ((Submodule.span ℚ_[p] ((fun y : J → ℂ_[p] => y ∘ e) '' X)) : Set (I → ℂ_[p])) =
      (fun y : J → ℂ_[p] => y ∘ e) '' (Submodule.span ℚ_[p] X : Set (J → ℂ_[p])) := by
  rw [show (fun y : J → ℂ_[p] => y ∘ e) = ⇑(LinearMap.funLeft ℚ_[p] ℂ_[p] e) from rfl,
    ← Submodule.map_span, Submodule.map_coe]

lemma transport_iff_B {I J : Type*} [Fintype I] [Finite J] (e : I ≃ J)
    (X : Set (J → ℂ_[p])) (Y : Set (I → ℂ_[p]))
    (hY : Y = (fun y : J → ℂ_[p] => y ∘ e) '' X) :
    (Submodule.span ℚ_[p] Y : Set (I → ℂ_[p])) = RA p I ↔
      (Submodule.span ℚ_[p] X : Set (J → ℂ_[p])) = RB p J := by
  let _ := Fintype.ofFinite J
  subst hY
  rw [span_comp_equiv, RA_comp p e, RA_eq_RB p J]
  exact (Set.image_injective.2 (comp_injective p e)).eq_iff

lemma transport_iff_A {I J : Type*} [Fintype I] [Fintype J] (e : I ≃ J)
    (X : Set (J → ℂ_[p])) (Y : Set (I → ℂ_[p]))
    (hY : Y = (fun y : J → ℂ_[p] => y ∘ e) '' X) :
    (Submodule.span ℚ_[p] Y : Set (I → ℂ_[p])) = RA p I ↔
      (Submodule.span ℚ_[p] X : Set (J → ℂ_[p])) = RA p J := by
  rw [transport_iff_B p e X Y hY, RA_eq_RB p J]

end Transport

/-! ### Places: classes of embeddings vs. primes above `p` -/

section Places

variable (p : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [NumberField F]

/-- B's prime attached to an OpenAI `p`-place. -/
def fromPPlace (w : PPlace F p) : ReaderPadicB.SpPlaces p F :=
  ⟨w.val, (FinPlace.prime_mem_iff w.val p hp.out).2 w.property⟩

/-- The prime above `p` induced by a class of embeddings. -/
noncomputable def placeMap : ReaderPadicA.PlacesAbove p F → ReaderPadicB.SpPlaces p F :=
  Quotient.lift (fun σ => fromPPlace p F (PPlace.ofHom p σ)) (fun σ τ h => by
    have h' : PPlace.ofHom p σ = PPlace.ofHom p τ :=
      (PPlace.ofHom_eq_iff σ _).2 (fun x => by rw [PPlace.abv_ofHom]; exact h x)
    simp only [h'])

lemma placeMap_mk (σ : F →+* ℂ_[p]) :
    toPPlace p F (placeMap p F (Quotient.mk _ σ)) = PPlace.ofHom p σ := rfl

lemma mk_eq_iff (σ : F →+* ℂ_[p]) (v : ReaderPadicA.PlacesAbove p F) :
    (Quotient.mk (ReaderPadicA.samePlace p F) σ : ReaderPadicA.PlacesAbove p F) = v ↔
      ReaderPadicB.Induces p F σ (placeMap p F v).1 := by
  induction v using Quotient.inductionOn with
  | h τ =>
    rw [← ofHom_eq_iff_induces, placeMap_mk, Quotient.eq, PPlace.ofHom_eq_iff]
    simp only [PPlace.abv_ofHom]
    rfl

lemma placeMap_bijective : Function.Bijective (placeMap p F) := by
  constructor
  · intro v w h
    induction v using Quotient.inductionOn with
    | h σ =>
      exact (mk_eq_iff p F σ w).2 (h ▸ (mk_eq_iff p F σ _).1 rfl)
  · intro w
    have hpos : 0 < Nat.card {σ : F →+* ℂ_[p] // PPlace.ofHom p σ = toPPlace p F w} := by
      rw [PPlace.card_fiber]
      exact FinPlace.deg_pos _
    obtain ⟨⟨σ, hσ⟩⟩ := (Nat.card_pos_iff.1 hpos).1
    refine ⟨Quotient.mk _ σ, ?_⟩
    show fromPPlace p F (PPlace.ofHom p σ) = w
    rw [hσ]
    rfl

/-- The bijection between A's (and C's) places and B's primes above `p`. -/
noncomputable def placeEquiv : ReaderPadicA.PlacesAbove p F ≃ ReaderPadicB.SpPlaces p F :=
  Equiv.ofBijective _ (placeMap_bijective p F)

lemma placeEquiv_apply (v : ReaderPadicA.PlacesAbove p F) :
    placeEquiv p F v = placeMap p F v := rfl

instance : Finite (ReaderPadicB.SpPlaces p F) := Finite.of_equiv _ (placeEquiv p F)

lemma A_vec (u : F) (hu : u ≠ 0) (v : ReaderPadicA.PlacesAbove p F) :
    ReaderPadicA.logp p (ReaderPadicA.localNorm p F v u) =
      ReaderPadicB.localNormLog p F (Units.mk0 u hu) (placeEquiv p F v) := by
  classical
  rw [TargetO.PadicLog.logA_eq_log, ReaderPadicA.localNorm,
    log_prod p _ _ (fun σ _ => (map_ne_zero σ).2 hu), ReaderPadicB.localNormLog,
    TargetO.PadicLog.logB_eq_log, placeEquiv_apply]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext σ
  simp only [ReaderPadicA.embeddingsAt, Finset.mem_filter, Finset.mem_univ, true_and]
  exact mk_eq_iff p F σ v

end Places

/-! ### `p`-units -/

section PUnits

variable (p : ℕ) [hp : Fact p.Prime] (F : Type) [Field F] [NumberField F]

lemma mem_PInt_iff (x : F) : x ∈ PInt p F ↔ ∃ n : ℕ, IsIntegral ℤ ((p : F) ^ n * x) := by
  have hpI : ∀ m : ℕ, IsIntegral ℤ ((p : F) ^ m) := fun m => (isIntegral_natCast p).pow m
  constructor
  · intro hx
    refine Algebra.adjoin_induction
      (p := fun x _ => ∃ n : ℕ, IsIntegral ℤ ((p : F) ^ n * x)) ?_ ?_ ?_ ?_ hx
    · intro x hx
      rw [Set.mem_singleton_iff] at hx
      subst hx
      refine ⟨1, ?_⟩
      have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
      rw [pow_one, mul_inv_cancel₀ hp0]
      exact isIntegral_one
    · intro r
      exact ⟨0, by rw [pow_zero, one_mul]; exact RingOfIntegers.isIntegral_coe r⟩
    · rintro x y - - ⟨n, hn⟩ ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      rw [show (p : F) ^ (n + m) * (x + y) =
        (p : F) ^ m * ((p : F) ^ n * x) + (p : F) ^ n * ((p : F) ^ m * y) by ring]
      exact ((hpI m).mul hn).add ((hpI n).mul hm)
    · rintro x y - - ⟨n, hn⟩ ⟨m, hm⟩
      refine ⟨n + m, ?_⟩
      rw [show (p : F) ^ (n + m) * (x * y) = ((p : F) ^ n * x) * ((p : F) ^ m * y) by ring]
      exact hn.mul hm
  · rintro ⟨n, hn⟩
    have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
    let c : 𝓞 F := ⟨(p : F) ^ n * x, hn⟩
    have hxc : x = ((p : F)⁻¹) ^ n * algebraMap (𝓞 F) F c := by
      show x = ((p : F)⁻¹) ^ n * ((p : F) ^ n * x)
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hp0), one_mul]
    rw [hxc]
    exact mul_mem (pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _)
      (Subalgebra.algebraMap_mem _ c)

lemma isPUnitA_iff (u : F) :
    ReaderPadicA.IsPUnit p F u ↔ ∃ hu : u ≠ 0, ReaderPadicB.IsPUnit p F (Units.mk0 u hu) := by
  have hpI : ∀ m : ℕ, IsIntegral ℤ ((p : F) ^ m) := fun m => (isIntegral_natCast p).pow m
  constructor
  · rintro ⟨hu, n, h1, h2⟩
    have hm1 := (mem_PInt_iff p F u).2 ⟨n, h1⟩
    have hm2 := (mem_PInt_iff p F u⁻¹).2 ⟨n, h2⟩
    let U : (PInt p F)ˣ := ⟨⟨u, hm1⟩, ⟨u⁻¹, hm2⟩, Subtype.ext (mul_inv_cancel₀ hu),
      Subtype.ext (inv_mul_cancel₀ hu)⟩
    have hU : toF p F U = Units.mk0 u hu := Units.ext rfl
    exact ⟨hu, hU ▸ isPUnit_toF p F U⟩
  · rintro ⟨hu, hB⟩
    obtain ⟨U, hU⟩ := exists_toF_eq p F _ hB
    have e1 : ((U : PInt p F) : F) = u := congrArg Units.val hU
    have e2 : (((U⁻¹ : (PInt p F)ˣ) : PInt p F) : F) = u⁻¹ := by
      have h1 : toF p F U⁻¹ = (Units.mk0 u hu)⁻¹ := by rw [map_inv, hU]
      have h2 := congrArg Units.val h1
      rw [Units.val_inv_eq_inv_val, Units.val_mk0] at h2
      exact h2
    obtain ⟨n, hn⟩ := (mem_PInt_iff p F u).1 (e1 ▸ (U : PInt p F).2)
    obtain ⟨m, hm⟩ := (mem_PInt_iff p F u⁻¹).1 (e2 ▸ ((U⁻¹ : (PInt p F)ˣ) : PInt p F).2)
    refine ⟨hu, n + m, ?_, ?_⟩
    · rw [show (p : F) ^ (n + m) * u = (p : F) ^ m * ((p : F) ^ n * u) by ring]
      exact (hpI m).mul hn
    · rw [show (p : F) ^ (n + m) * u⁻¹ = (p : F) ^ n * ((p : F) ^ m * u⁻¹) by ring]
      exact (hpI n).mul hm

end PUnits

/-! ### Reader A for `F : Type` ⇔ reader B -/

/-- Reader A's Gross–Kuz'min statement for one field (any universe). -/
def StmtA (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [NumberField F] : Prop :=
  (Submodule.span ℚ_[p] (Set.range fun u : {u : F // ReaderPadicA.IsPUnit p F u} =>
      fun v : ReaderPadicA.PlacesAbove p F => ReaderPadicA.logp p (ReaderPadicA.localNorm p F v u.1)) :
      Set (ReaderPadicA.PlacesAbove p F → ℂ_[p])) = RA p (ReaderPadicA.PlacesAbove p F)

/-- Reader B's Gross–Kuz'min statement for one field. -/
def StmtB (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] : Prop :=
  (Submodule.span ℚ_[p] (Set.range fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
      (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) :
      Set (ReaderPadicB.SpPlaces p F → ℂ_[p])) = RB p (ReaderPadicB.SpPlaces p F)

lemma rangeB_comp (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] :
    (Set.range fun u : {u : F // ReaderPadicA.IsPUnit p F u} =>
      fun v : ReaderPadicA.PlacesAbove p F =>
        ReaderPadicA.logp p (ReaderPadicA.localNorm p F v u.1)) =
    (fun y => y ∘ placeEquiv p F) '' (Set.range fun u : {u : Fˣ // ReaderPadicB.IsPUnit p F u} =>
      (fun v : ReaderPadicB.SpPlaces p F => ReaderPadicB.localNormLog p F u.1 v)) := by
  ext y
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨hu0, hB⟩ := (isPUnitA_iff p F u).1 hu
    exact ⟨_, ⟨⟨_, hB⟩, rfl⟩, funext fun v => (A_vec p F u hu0 v).symm⟩
  · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    refine ⟨⟨(w : F), (isPUnitA_iff p F _).2 ⟨w.ne_zero, by simpa using hw⟩⟩, ?_⟩
    funext v
    simp only [Function.comp_apply]
    rw [A_vec p F (w : F) w.ne_zero v, Units.mk0_val]

theorem stmtA_iff_stmtB (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F] :
    StmtA p F ↔ StmtB p F :=
  transport_iff_B p (placeEquiv p F) _ _ (rangeB_comp p F)

/-! ### Reader A: invariance under ring isomorphisms (universe change) -/

section RingEquiv

variable (p : ℕ) [Fact p.Prime] {F : Type*} [Field F] [NumberField F]
  {F₀ : Type*} [Field F₀] [NumberField F₀]

/-- Precomposition with `g⁻¹` on embeddings. -/
noncomputable def precomp (g : F ≃+* F₀) : (F →+* ℂ_[p]) ≃ (F₀ →+* ℂ_[p]) where
  toFun σ := σ.comp (g.symm : F₀ →+* F)
  invFun τ := τ.comp (g : F →+* F₀)
  left_inv σ := by ext; simp
  right_inv τ := by ext; simp

/-- The induced bijection of A's places. -/
noncomputable def placeCongr (g : F ≃+* F₀) : ReaderPadicA.PlacesAbove p F ≃ ReaderPadicA.PlacesAbove p F₀ :=
  Quotient.congr (precomp p g) (fun σ τ =>
    ⟨fun h y => h (g.symm y), fun h x => by have := h (g x); simpa [precomp] using this⟩)

lemma localNorm_congr (g : F ≃+* F₀) (v : ReaderPadicA.PlacesAbove p F) (u : F) :
    ReaderPadicA.localNorm p F₀ (placeCongr p g v) (g u) = ReaderPadicA.localNorm p F v u := by
  classical
  unfold ReaderPadicA.localNorm
  symm
  refine Finset.prod_equiv (precomp p g) (fun σ => ?_) (fun σ _ => by simp [precomp])
  simp only [ReaderPadicA.embeddingsAt, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact (placeCongr p g).injective h

omit [Fact p.Prime] [NumberField F] [NumberField F₀] in
lemma isPUnit_congr (g : F ≃+* F₀) (u : F) :
    ReaderPadicA.IsPUnit p F u ↔ ReaderPadicA.IsPUnit p F₀ (g u) := by
  have hI : ∀ x : F, IsIntegral ℤ (g x) ↔ IsIntegral ℤ x := fun x =>
    isIntegral_algHom_iff (g : F →+* F₀).toIntAlgHom g.injective
  have e1 : ∀ n : ℕ, g ((p : F) ^ n * u) = (p : F₀) ^ n * g u := fun n => by simp
  have e2 : ∀ n : ℕ, g ((p : F) ^ n * u⁻¹) = (p : F₀) ^ n * (g u)⁻¹ := fun n => by simp
  unfold ReaderPadicA.IsPUnit
  rw [map_ne_zero_iff g g.injective]
  simp only [← e1, ← e2, hI]

lemma rangeA_comp (g : F ≃+* F₀) :
    (Set.range fun u : {u : F // ReaderPadicA.IsPUnit p F u} =>
      fun v : ReaderPadicA.PlacesAbove p F =>
        ReaderPadicA.logp p (ReaderPadicA.localNorm p F v u.1)) =
    (fun y => y ∘ placeCongr p g) '' (Set.range fun u : {u : F₀ // ReaderPadicA.IsPUnit p F₀ u} =>
      fun v : ReaderPadicA.PlacesAbove p F₀ =>
        ReaderPadicA.logp p (ReaderPadicA.localNorm p F₀ v u.1)) := by
  ext y
  constructor
  · rintro ⟨⟨u, hu⟩, rfl⟩
    refine ⟨_, ⟨⟨g u, (isPUnit_congr p g u).1 hu⟩, rfl⟩, funext fun v => ?_⟩
    simp only [Function.comp_apply]
    rw [localNorm_congr]
  · rintro ⟨_, ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    refine ⟨⟨g.symm u, (isPUnit_congr p g _).2 (by simpa using hu)⟩, funext fun v => ?_⟩
    simp only [Function.comp_apply]
    rw [← localNorm_congr p g v, RingEquiv.apply_symm_apply]

theorem stmtA_iff_of_ringEquiv (g : F ≃+* F₀) : StmtA p F ↔ StmtA p F₀ :=
  transport_iff_A p (placeCongr p g) _ _ (rangeA_comp p g)

end RingEquiv

/-- Every number field is ring-isomorphic to one in `Type`. -/
lemma exists_small_copy (F : Type*) [Field F] [NumberField F] :
    ∃ (F₀ : Type) (_ : Field F₀) (_ : NumberField F₀), Nonempty (F ≃+* F₀) := by
  let f : F →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : F →ₐ[ℚ] AlgebraicClosure ℚ).toRingHom
  let g := f.rangeRestrictFieldEquiv
  have : CharZero f.fieldRange :=
    (RingHom.charZero_iff (ϕ := (g : F →+* f.fieldRange)) g.injective).1 inferInstance
  have : FiniteDimensional ℚ f.fieldRange :=
    LinearEquiv.finiteDimensional g.toRatAlgEquiv.toLinearEquiv
  exact ⟨f.fieldRange, inferInstance, ⟨⟩, ⟨g⟩⟩

/-- Every number field in `Type` is ring-isomorphic to one in any universe. -/
lemma exists_ulift_copy (F : Type) [Field F] [NumberField F] :
    ∃ (F' : Type u) (_ : Field F') (_ : NumberField F'), Nonempty (F ≃+* F') := by
  let g : F ≃+* ULift.{u} F := ULift.ringEquiv.symm
  have : CharZero (ULift.{u} F) :=
    (RingHom.charZero_iff (ϕ := (g : F →+* ULift.{u} F)) g.injective).1 inferInstance
  have : FiniteDimensional ℚ (ULift.{u} F) :=
    LinearEquiv.finiteDimensional g.toRatAlgEquiv.toLinearEquiv
  exact ⟨ULift.{u} F, inferInstance, ⟨⟩, ⟨g⟩⟩

/-! ### Reader C for `F : Type` ⇔ reader B -/

section C

variable (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [NumberField F]

noncomputable instance : Fintype (Quotient (ReaderPadicC.placeSetoid F p)) :=
  inferInstanceAs (Fintype (ReaderPadicA.PlacesAbove p F))

lemma C_localNorm (v : Quotient (ReaderPadicC.placeSetoid F p)) (u : F) :
    ReaderPadicC.localNorm F p v u = ReaderPadicA.localNorm p F v u := by
  classical
  unfold ReaderPadicC.localNorm ReaderPadicA.localNorm
  refine finprod_cond_eq_prod_of_cond_iff _ (fun {σ} _ => ?_)
  simp only [ReaderPadicA.embeddingsAt, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma C_vec (log : ℂ_[p] → ℂ_[p]) (hlog : ReaderPadicC.IsPadicLog p log) (u : F) (hu : u ≠ 0)
    (v : Quotient (ReaderPadicC.placeSetoid F p)) :
    log (ReaderPadicC.localNorm F p v u) =
      ReaderPadicB.localNormLog p F (Units.mk0 u hu) (placeEquiv p F v) := by
  rw [← A_vec p F u hu v, TargetO.PadicLog.logA_eq_log, C_localNorm]
  refine TargetO.PadicLog.logC_eq p hlog ?_
  exact Finset.prod_ne_zero_iff.2 fun σ _ => (map_ne_zero σ).2 hu

theorem stmtC_iff_stmtB (log : ℂ_[p] → ℂ_[p]) (hlog : ReaderPadicC.IsPadicLog p log) :
    ((Submodule.span ℚ_[p]
        {y : Quotient (ReaderPadicC.placeSetoid F p) → ℂ_[p] |
          ∃ u ∈ ReaderPadicC.pUnitSet F p, ∀ v, y v = log (ReaderPadicC.localNorm F p v u)} :
          Submodule ℚ_[p] _) : Set (Quotient (ReaderPadicC.placeSetoid F p) → ℂ_[p]))
      = {y | (∀ v, y v ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∑ᶠ v, y v = 0} ↔
    StmtB p F := by
  have hR : {y : Quotient (ReaderPadicC.placeSetoid F p) → ℂ_[p] |
      (∀ v, y v ∈ Set.range (algebraMap ℚ_[p] ℂ_[p])) ∧ ∑ᶠ v, y v = 0} =
      RA p (ReaderPadicA.PlacesAbove p F) := by
    ext y
    simp only [RA, Set.mem_setOf_eq]
    rw [finsum_eq_sum_of_fintype]
    rfl
  rw [hR]
  refine transport_iff_B p (placeEquiv p F) _ _ ?_
  ext y
  constructor
  · rintro ⟨u, ⟨hu0, hval⟩, hy⟩
    exact ⟨_, ⟨⟨Units.mk0 u hu0, hval⟩, rfl⟩,
      funext fun v => ((hy v).trans (C_vec p F log hlog u hu0 v)).symm⟩
  · rintro ⟨_, ⟨⟨w, hw⟩, rfl⟩, rfl⟩
    refine ⟨(w : F), ⟨w.ne_zero, hw⟩, fun v => ?_⟩
    show ReaderPadicB.localNormLog p F w (placeEquiv p F v) = _
    rw [C_vec p F log hlog (w : F) w.ne_zero v, Units.mk0_val]

end C

/-! ### The closures -/

theorem gross_kuzmin_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicA.reading_gross_kuzmin := by
  intro p _ F _ _
  have hB := gross_kuzmin_closes_B h
  obtain ⟨F₀, _, _, ⟨g⟩⟩ := exists_small_copy F
  show StmtA p F
  rw [stmtA_iff_of_ringEquiv p g, stmtA_iff_stmtB]
  exact hB p F₀

theorem gross_kuzmin_of_A (hA : type_of% @ReaderPadicA.reading_gross_kuzmin) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog :=
  gross_kuzmin_of_B fun p _ F _ _ => by
    obtain ⟨F', _, _, ⟨g⟩⟩ := exists_ulift_copy F
    exact (stmtA_iff_stmtB p F).1 ((stmtA_iff_of_ringEquiv p g).2 (hA p F'))

theorem gross_kuzmin_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog) :
    type_of% @ReaderPadicC.reading_gross_kuzmin := by
  intro p _ F _ _ log hlog
  exact (stmtC_iff_stmtB p F log hlog).2 (gross_kuzmin_closes_B h p F)

theorem gross_kuzmin_of_C (hC : type_of% @ReaderPadicC.reading_gross_kuzmin) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.grossKuzmin_localNormLog :=
  gross_kuzmin_of_B fun p _ F _ _ =>
    (stmtC_iff_stmtB p F _ (TargetO.PadicLog.isPadicLog_log p)).1
      (hC p F _ (TargetO.PadicLog.isPadicLog_log p))

end TargetO.PadicGK

#print axioms TargetO.PadicGK.gross_kuzmin_closes_A
#print axioms TargetO.PadicGK.gross_kuzmin_closes_C
#print axioms TargetO.PadicGK.gross_kuzmin_of_A
#print axioms TargetO.PadicGK.gross_kuzmin_of_C
