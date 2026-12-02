import Readings.ar
import ComparatorChallenges.AuslanderReiten
import ComparatorChallenges.Tachikawa

/-!
# Closure of family ar (target O): Auslander–Reiten and Tachikawa readings

Frozen statements used: `OAI.ArExplicit.Statement.main` at universe zero (written `main.{0}`)
and `OAI.Tachikawa.main_theorem`.

Links proved here, from the frozen statements down to the readers' theorems.

* Ext. The frozen `Subsingleton (Abelian.Ext …)` is the same Lean object as reader C's
  `ExtZero`, and gives readers A and B's "every element is zero" (same universe of `Ext`).
  Vanishing of `Ext(M, M × A)` follows from the separate vanishing by `Ext.addEquivBiprod` and
  `ModuleCat.biprodIsoProd`; vanishing of `Ext(Z × Λ, Z × Λ)` uses also that `Λ` is projective.
* Gorenstein-projective. The frozen witness is a homological complex over `ℤ` with
  differential from degree `i + 1` to `i`. Readers A and B index cohomologically
  (`P n → P (n + 1)`): we take `P n := X (-n)` and the differential `d (-n) (-(n+1))`, and use
  the cokernel at `n = -1`. Reader C indexes homologically with `HEq`: we take `P i := X i`
  and remove the `HEq` by substituting the index. Exactness and dual exactness transfer by
  index substitution (`exact_gen`, `dual_gen`); the frozen dual condition is for every
  projective target, in particular for `Λ`. Reader A's converse direction is `d ∘ d = 0`.
* The radical. From the frozen algebra isomorphism `R ⧸ Ring.jacobson R ≃ₐ F⁸` we get a
  surjective algebra map with kernel the radical (reader A), and an algebra isomorphism
  from the `RingCon` quotient by any two-sided ideal with the same members (readers B, C).
  Reader B's `TwoSidedIdeal.jacobson ⊥` and reader C's unit characterisation `1 - x y`
  invertible have the same members as `Ring.jacobson` (proved both ways). The frozen
  `(Ring.jacobson R) ^ 4 ≠ ⊥` is equivalent to the existence of four radical elements with
  nonzero product, which gives each reader's fourth-power clause.
* Base change. Any module structure on `E ⊗ Z` over `E ⊗ Λ` with the pure-tensor formula
  equals reader B's `actHom` structure (`action_eq`, by induction on tensors); reader A's
  `baseChangeModule` is the same definition (`rfl`); reader C takes such a structure
  existentially and receives the frozen one.
* Conjectures fail: apply the conjecture to the frozen pair (over the field `K` as the
  Artinian base) or to its base change to `AlgebraicClosure K`, of characteristic two.
* Tachikawa. The frozen two identities of `SymmetricOver` give the readers' single bimodule
  identity. A symmetric algebra is left self-injective (Baer's criterion, proved here), so
  `Ext(M, A)` vanishes in positive degrees and Tachikawa's second conjecture is refuted.

Status. Closed: every reading of readers B and C except the ones listed next, and reader A's
conjecture refutations and Tachikawa readings. Open (reader A): Theorem 1.1, persistence,
full and generator readings need `EightBridge` (a split semisimple quotient `F⁸` gives
exactly eight simple classes); they are proved here conditionally on that one Prop.
Open (reader C): `reading_ar_generator_formulation`, whose generator notion asks every module
to be a quotient of a product of copies of `Z × Λ` (true for a finite-dimensional algebra but
needs that a product of copies of `Λ` is free of large rank; not proved here).
Gap (disclosed): the Tachikawa persistence readings of all three readers; the frozen
Tachikawa statement has no base-change clause, and the frozen Auslander–Reiten statement is
about a different algebra, not known to be symmetric.
-/

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace TargetO.AR

/-! ## Ext helpers -/

section ExtHelpers

variable {Λ : Type} [Ring Λ]

lemma ext_subsingleton_of_iso {X Y Y' : ModuleCat.{0} Λ} (e : Y ≅ Y') {n : ℕ}
    (h : Subsingleton (Abelian.Ext X Y n)) : Subsingleton (Abelian.Ext X Y' n) := by
  constructor
  intro a b
  have key : ∀ c : Abelian.Ext X Y' n,
      c = (c.comp (Abelian.Ext.mk₀ e.inv) (add_zero n)).comp (Abelian.Ext.mk₀ e.hom) (add_zero n) := by
    intro c
    rw [Abelian.Ext.comp_assoc_of_second_deg_zero, Abelian.Ext.mk₀_comp_mk₀, e.inv_hom_id,
      Abelian.Ext.comp_mk₀_id]
  rw [key a, key b, Subsingleton.elim (a.comp _ _) (b.comp _ _)]

lemma ext_subsingleton_of_iso_left {X X' Y : ModuleCat.{0} Λ} (e : X ≅ X') {n : ℕ}
    (h : Subsingleton (Abelian.Ext X Y n)) : Subsingleton (Abelian.Ext X' Y n) := by
  constructor
  intro a b
  have key : ∀ c : Abelian.Ext X' Y n,
      c = (Abelian.Ext.mk₀ e.inv).comp ((Abelian.Ext.mk₀ e.hom).comp c (zero_add n)) (zero_add n) := by
    intro c
    rw [Abelian.Ext.mk₀_comp_mk₀_assoc, e.inv_hom_id, Abelian.Ext.mk₀_id_comp]
  rw [key a, key b, Subsingleton.elim ((Abelian.Ext.mk₀ e.hom).comp a _) ((Abelian.Ext.mk₀ e.hom).comp b _)]

lemma ext_prod_right (M N P : Type) [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    [AddCommGroup P] [Module Λ P] {n : ℕ}
    (h1 : Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ N) n))
    (h2 : Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ P) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ (N × P)) n) := by
  have : Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ N ⊞ ModuleCat.of Λ P) n) :=
    Abelian.Ext.addEquivBiprod.toEquiv.subsingleton
  exact ext_subsingleton_of_iso (ModuleCat.biprodIsoProd _ _) this

lemma ext_prod_left (M N P : Type) [AddCommGroup M] [Module Λ M] [AddCommGroup N] [Module Λ N]
    [AddCommGroup P] [Module Λ P] {n : ℕ}
    (h1 : Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ P) n))
    (h2 : Subsingleton (Abelian.Ext (ModuleCat.of Λ N) (ModuleCat.of Λ P) n)) :
    Subsingleton (Abelian.Ext (ModuleCat.of Λ (M × N)) (ModuleCat.of Λ P) n) := by
  have : Subsingleton (Abelian.Ext (ModuleCat.of Λ M ⊞ ModuleCat.of Λ N) (ModuleCat.of Λ P) n) :=
    Abelian.Ext.biprodAddEquiv.toEquiv.subsingleton
  exact ext_subsingleton_of_iso_left (ModuleCat.biprodIsoProd _ _) this

lemma ext_injective_right (M I : Type) [AddCommGroup M] [Module Λ M] [AddCommGroup I] [Module Λ I]
    [Module.Injective Λ I] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext (ModuleCat.of Λ M) (ModuleCat.of Λ I) n) := by
  have := Module.injective_object_of_injective_module Λ I
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Abelian.Ext.subsingleton_of_injective _ _ m

lemma ext_projective_left (P N : Type) [AddCommGroup P] [Module Λ P] [AddCommGroup N] [Module Λ N]
    [Module.Projective Λ P] (n : ℕ) (hn : 0 < n) :
    Subsingleton (Abelian.Ext (ModuleCat.of Λ P) (ModuleCat.of Λ N) n) := by
  have : Projective (ModuleCat.of Λ P) := (IsProjective.iff_projective _).mp inferInstance
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact Abelian.Ext.subsingleton_of_projective _ _ m

end ExtHelpers

/-! ## Symmetric algebras -/

section Symmetric

variable {k A : Type} [Field k] [Ring A] [Algebra k A]

/-- The frozen `SymmetricOver` (two identities) gives the readers' bimodule identity. -/
lemma bimodule_of_frozen (e : A ≃ₗ[k] Module.Dual k A)
    (h1 : ∀ a b c : A, e (a * b) c = e b (c * a)) (h2 : ∀ a b c : A, e (a * b) c = e a (b * c)) :
    ∀ a x b y : A, e (a * x * b) y = e x (b * y * a) := by
  intro a x b y
  rw [mul_assoc, h1, h2, mul_assoc]

/-- A symmetric algebra is left self-injective (Baer's criterion). -/
theorem selfInjective_of_symmetric (φ : A ≃ₗ[k] Module.Dual k A)
    (hφ : ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) : Module.Injective A A := by
  have ht : ∀ u y : A, φ u y = φ 1 (y * u) := by
    intro u y
    have := hφ u 1 1 y
    simpa using this
  apply Module.Baer.injective
  intro I g
  let p : Submodule k A := I.restrictScalars k
  let f0 : p →ₗ[k] k :=
    { toFun := fun x => φ 1 (g ⟨x.1, x.2⟩)
      map_add' := fun x y => by
        rw [← map_add]; congr 1; rw [← map_add]; rfl
      map_smul' := fun c x => by
        have : (⟨(c • x : p).1, (c • x : p).2⟩ : I) = (algebraMap k A c) • (⟨x.1, x.2⟩ : I) := by
          ext; simp [Algebra.smul_def]
        rw [this, map_smul, smul_eq_mul, ← Algebra.smul_def, map_smul]
        rfl }
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend f0
  refine ⟨LinearMap.toSpanSingleton A A (φ.symm ℓ), fun x hx => ?_⟩
  apply φ.injective
  ext y
  rw [LinearMap.toSpanSingleton_apply, smul_eq_mul, ht (x * φ.symm ℓ) y, ht (g ⟨x, hx⟩) y,
    ← mul_assoc, ← ht (φ.symm ℓ) (y * x), LinearEquiv.apply_symm_apply]
  have h1 : ℓ (y * x) = f0 ⟨y * x, I.mul_mem_left y hx⟩ := by
    rw [← hℓ]; rfl
  rw [h1]
  show φ 1 (g ⟨y * x, _⟩) = _
  have : (⟨y * x, I.mul_mem_left y hx⟩ : I) = y • (⟨x, hx⟩ : I) := rfl
  rw [this, map_smul, smul_eq_mul]

end Symmetric


/-! ## Gorenstein-projective: frozen `TotallyAcyclicWitness` to each reader -/

section Gorenstein

variable {R : Type} [Ring R] (P : ChainComplex (ModuleCat.{0} R) ℤ)

lemma exact_gen
    (hex : ∀ i : ℤ, LinearMap.range (P.d (i+1) i).hom = LinearMap.ker (P.d i (i-1)).hom)
    (a b c : ℤ) (hab : a = b + 1) (hcb : c = b - 1) :
    LinearMap.range (P.d a b).hom = LinearMap.ker (P.d b c).hom := by
  subst hab hcb; exact hex b

lemma dual_gen
    (hdual : ∀ (Q : Type) [AddCommGroup Q] [Module R Q] [Module.Projective R Q]
      (i : ℤ) (f : P.X i →ₗ[R] Q), f.comp (P.d (i+1) i).hom = 0 →
        ∃ g : P.X (i-1) →ₗ[R] Q, f = g.comp (P.d i (i-1)).hom)
    (a b c : ℤ) (hab : a = b + 1) (hcb : c = b - 1) (f : P.X b →ₗ[R] R)
    (hf : f.comp (P.d a b).hom = 0) : ∃ g : P.X c →ₗ[R] R, f = g.comp (P.d b c).hom := by
  subst hab hcb; exact hdual R b f hf

lemma dd_zero (a b c : ℤ) (x : P.X a) : (P.d b c).hom ((P.d a b).hom x) = 0 := by
  have h := P.d_comp_d a b c
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, h]
  rfl

lemma heq_gen' (i c : ℤ) (hc : c = i) (y : P.X (i+1)) (z : P.X i) :
    HEq z ((P.d (i+1) c).hom y) ↔ z = (P.d (i+1) i).hom y := by
  subst hc; exact heq_iff_eq

lemma heq_gen (i c : ℤ) (hc : c = i) (y : P.X (i+1)) (x : P.X i) :
    HEq ((P.d (i+1) c).hom y) x ↔ (P.d (i+1) i).hom y = x := by
  subst hc; exact heq_iff_eq

variable {Z : Type} [AddCommGroup Z] [Module R Z]

lemma coker_gen (hZ : Nonempty (Z ≃ₗ[R] (P.X 0 ⧸ LinearMap.range (P.d 1 0).hom)))
    (a b : ℤ) (ha : a = 1) (hb : b = 0) :
    Nonempty (Z ≃ₗ[R] (P.X b ⧸ LinearMap.range (P.d a b).hom)) := by
  subst ha hb; exact hZ

lemma coker_gen_C (hZ : Nonempty (Z ≃ₗ[R] (P.X 0 ⧸ LinearMap.range (P.d 1 0).hom)))
    (b : ℤ) (hb : b = 0) :
    ∃ f : P.X b →ₗ[R] Z, Function.Surjective f ∧ LinearMap.ker f = LinearMap.range (P.d 1 b).hom := by
  subst hb
  obtain ⟨e⟩ := hZ
  refine ⟨e.symm.toLinearMap.comp (LinearMap.range (P.d 1 0).hom).mkQ, ?_, ?_⟩
  · exact e.symm.surjective.comp (Submodule.mkQ_surjective _)
  · rw [LinearEquiv.ker_comp, Submodule.ker_mkQ]

lemma gp_A (h : OAI.ArExplicit.Statement.TotallyAcyclicWitness R Z) :
    ReaderA.IsGorensteinProjective R Z := by
  obtain ⟨P, hfin, hex, hdual, hZ⟩ := h
  refine ⟨fun n => P.X (-n), fun n => inferInstance, fun n => inferInstance,
    fun n => (P.d (-n) (-(n+1))).hom, fun n => hfin (-n), ?_, ?_, ?_⟩
  · intro n
    exact (exact_gen P hex _ _ _ (by ring) (by ring)).symm
  · intro n f
    constructor
    · intro hf
      exact dual_gen P hdual _ _ _ (by ring) (by ring) f hf
    · rintro ⟨g, rfl⟩
      ext x
      simp [dd_zero]
  · exact ⟨-1, coker_gen P hZ _ _ (by norm_num) (by norm_num)⟩

lemma gp_B (h : OAI.ArExplicit.Statement.TotallyAcyclicWitness R Z) :
    ReaderB.IsGorensteinProjective R Z := by
  obtain ⟨P, hfin, hex, hdual, hZ⟩ := h
  refine ⟨fun n => P.X (-n), fun n => inferInstance, fun n => inferInstance,
    fun n => (P.d (-n) (-(n+1))).hom, fun n => hfin (-n), ?_, ?_, ?_⟩
  · intro n
    exact exact_gen P hex _ _ _ (by ring) (by ring)
  · intro n f hf
    exact dual_gen P hdual _ _ _ (by ring) (by ring) f hf
  · exact ⟨-1, coker_gen P hZ _ _ (by norm_num) (by norm_num)⟩

lemma gp_C (h : OAI.ArExplicit.Statement.TotallyAcyclicWitness R Z) :
    ReaderC.IsGorensteinProjective R Z := by
  obtain ⟨P, hfin, hex, hdual, hZ⟩ := h
  refine ⟨fun n => P.X n, fun n => inferInstance, fun n => inferInstance,
    fun n => (P.d n (n-1)).hom, hfin, ?_, ?_, ?_⟩
  · intro i x
    simp only [heq_gen P i (i + 1 - 1) (by ring)]
    rw [← LinearMap.mem_ker, ← hex i, LinearMap.mem_range]
  · intro i g
    simp only [heq_gen' P i (i + 1 - 1) (by ring)]
    constructor
    · intro hg
      have hg' : g.comp (P.d (i+1) i).hom = 0 := by
        ext y; exact hg y _ rfl
      obtain ⟨h, rfl⟩ := hdual R i g hg'
      exact ⟨h, fun x => rfl⟩
    · rintro ⟨h, hh⟩ y z rfl
      rw [hh, dd_zero, map_zero]
  · exact coker_gen_C P hZ _ (by norm_num)

end Gorenstein

/-! ## The radical -/

section Radical

variable {R : Type} [Ring R]

/-- The left annihilator-style left ideal `{r | ∀ s ∈ J, r * s ∈ L}`. -/
def leftKill (J : Ideal R) (L : Submodule R R) : Submodule R R where
  carrier := {r | ∀ s ∈ J, r * s ∈ L}
  zero_mem' := fun s _ => by simp
  add_mem' := fun ha hb s hs => by rw [add_mul]; exact L.add_mem (ha s hs) (hb s hs)
  smul_mem' := fun c _ hr s hs => by
    rw [smul_eq_mul, mul_assoc]; exact L.smul_mem c (hr s hs)

lemma mul_le_leftKill {I J : Ideal R} {L : Submodule R R} (h : I ≤ leftKill J L) : I * J ≤ L :=
  Ideal.mul_le.mpr fun r hr s hs => h hr s hs

lemma pow_four_ne_bot_iff (J : Ideal R) :
    J ^ 4 ≠ ⊥ ↔ ∃ a b c d : R, a ∈ J ∧ b ∈ J ∧ c ∈ J ∧ d ∈ J ∧ a * b * c * d ≠ 0 := by
  have h4 : J ^ 4 = J * J * J * J := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_succ,
      Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero, Submodule.one_mul]
  rw [h4]
  constructor
  · intro hne
    by_contra hall
    push Not at hall
    apply hne
    rw [eq_bot_iff]
    apply mul_le_leftKill
    apply mul_le_leftKill
    apply mul_le_leftKill
    intro a ha b hb c hc d hd
    simp only [Submodule.mem_bot]
    exact hall a b c d ha hb hc hd
  · rintro ⟨a, b, c, d, ha, hb, hc, hd, hne⟩ hbot
    apply hne
    have : a * b * c * d ∈ J * J * J * J :=
      Ideal.mul_mem_mul (Ideal.mul_mem_mul (Ideal.mul_mem_mul ha hb) hc) hd
    rw [hbot] at this
    simpa using this

lemma mem_radB_iff (x : R) : x ∈ ReaderB.rad R ↔ x ∈ Ring.jacobson R := by
  rw [ReaderB.rad, TwoSidedIdeal.mem_jacobson_iff, ← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  simp

lemma isUnit_of_mem_jacobson {x : R} (hx : x ∈ Ring.jacobson R) (y : R) : IsUnit (1 - x * y) := by
  rw [← Ideal.jacobson_bot] at hx
  have hxy : x * y ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [Ideal.jacobson_bot] at hx ⊢
    exact Ideal.mul_mem_right y _ hx
  obtain ⟨z, hz⟩ := Ideal.mem_jacobson_iff.mp hxy (-1)
  rw [Submodule.mem_bot] at hz
  have hz' : z * (1 - x * y) = 1 := by
    rw [← sub_eq_zero, ← hz]; noncomm_ring
  have hzxy : z * x * y ∈ Ideal.jacobson (⊥ : Ideal R) := by
    rw [mul_assoc]; exact Ideal.mul_mem_left _ z hxy
  obtain ⟨w, hw⟩ := Ideal.mem_jacobson_iff.mp hzxy 1
  rw [Submodule.mem_bot] at hw
  have hzz : z = 1 + z * x * y := by
    rw [← sub_eq_zero, ← hz]; noncomm_ring
  have hwz : w * z = 1 := by
    rw [hzz, ← sub_eq_zero, ← hw]; noncomm_ring
  have hwu : w = 1 - x * y := by
    calc w = w * (z * (1 - x * y)) := by rw [hz', mul_one]
      _ = (w * z) * (1 - x * y) := by rw [mul_assoc]
      _ = 1 - x * y := by rw [hwz, one_mul]
  exact ⟨⟨1 - x * y, z, by rw [← hwu, hwz], hz'⟩, rfl⟩

lemma mem_jacobson_of_isUnit {x : R} (h : ∀ y : R, IsUnit (1 - x * y)) : x ∈ Ring.jacobson R := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨u, hu⟩ := h (-y)
  refine ⟨1 - y * (↑u⁻¹ : R) * x, ?_⟩
  rw [Submodule.mem_bot]
  have hv : (↑u⁻¹ : R) * (1 + x * y) = 1 := by
    have : (1 + x * y) = (u : R) := by rw [hu]; noncomm_ring
    rw [this, Units.inv_mul]
  calc (1 - y * (↑u⁻¹ : R) * x) * y * x + (1 - y * (↑u⁻¹ : R) * x) - 1
      = y * x - y * ((↑u⁻¹ : R) * (1 + x * y)) * x := by noncomm_ring
    _ = 0 := by rw [hv]; noncomm_ring

lemma mem_jacRadC_iff (x : R) : x ∈ ReaderC.JacRad R ↔ x ∈ Ring.jacobson R :=
  ⟨mem_jacobson_of_isUnit, fun hx => isUnit_of_mem_jacobson hx⟩

variable {F : Type} [Field F] [Algebra F R]

/-- From the frozen `R ⧸ Ring.jacobson R ≃ₐ[F] F⁸`: a surjective algebra map with kernel `J`. -/
lemma quotMap_of_frozen (e : (R ⧸ Ring.jacobson R) ≃ₐ[F] (Fin 8 → F)) :
    ∃ φ : R →ₐ[F] (Fin 8 → F), Function.Surjective φ ∧ ∀ x, φ x = 0 ↔ x ∈ Ring.jacobson R := by
  refine ⟨e.toAlgHom.comp (Ideal.Quotient.mkₐ F (Ring.jacobson R)), ?_, ?_⟩
  · exact e.surjective.comp (Ideal.Quotient.mkₐ_surjective F _)
  · intro x
    simp [Ideal.Quotient.eq_zero_iff_mem]

/-- A surjective algebra map with kernel `I` identifies `I.ringCon.Quotient` with the target. -/
noncomputable def quotEquivOfKer {S : Type} [Ring S] [Algebra F S] (I : TwoSidedIdeal R)
    (φ : R →ₐ[F] S) (hs : Function.Surjective φ) (hk : ∀ x, φ x = 0 ↔ x ∈ I) :
    I.ringCon.Quotient ≃ₐ[F] S := by
  have H : I.ringCon ≤ RingCon.ker φ.toRingHom := by
    intro x y hxy
    rw [TwoSidedIdeal.rel_iff, ← hk, map_sub, sub_eq_zero] at hxy
    exact hxy
  let ψ : I.ringCon.Quotient →ₐ[F] S :=
    { toRingHom := RingCon.lift I.ringCon φ.toRingHom H
      commutes' := fun c => by
        show RingCon.lift I.ringCon φ.toRingHom H ((algebraMap F R c : R) : I.ringCon.Quotient) = _
        rw [RingCon.lift_coe]; exact φ.commutes c }
  refine AlgEquiv.ofBijective ψ ⟨?_, ?_⟩
  · intro a b hab
    obtain ⟨a, rfl⟩ := Quot.exists_rep a
    obtain ⟨b, rfl⟩ := Quot.exists_rep b
    change RingCon.lift I.ringCon φ.toRingHom H a = RingCon.lift I.ringCon φ.toRingHom H b at hab
    rw [RingCon.lift_coe, RingCon.lift_coe] at hab
    show (a : I.ringCon.Quotient) = (b : I.ringCon.Quotient)
    rw [RingCon.eq, TwoSidedIdeal.rel_iff, ← hk, map_sub, sub_eq_zero]
    exact hab
  · intro s
    obtain ⟨r, rfl⟩ := hs s
    exact ⟨(r : I.ringCon.Quotient), RingCon.lift_coe (c := I.ringCon) (f := φ.toRingHom) H r⟩

end Radical


/-! ## Base change: the frozen action is reader B's `actHom` action (and reader A's) -/

section BaseChange

variable {k K A Z : Type} [Field k] [Field K] [Algebra k K] [Ring A] [Algebra k A]
  [AddCommGroup Z] [Module k Z] [Module A Z] [IsScalarTower k A Z]

lemma actHom_tmul (c d : K) (a : A) (z : Z) :
    ReaderB.actHom k K A Z (c ⊗ₜ a) (d ⊗ₜ z) = (c * d) ⊗ₜ (a • z) := by
  unfold ReaderB.actHom
  erw [Algebra.TensorProduct.lift_tmul]
  rw [Module.End.mul_apply]
  change (algebraMap K (Module.End K (K ⊗[k] Z)) c)
    (((Algebra.lsmul k k Z a).baseChange K) (d ⊗ₜ z)) = _
  rw [LinearMap.baseChange_tmul, Module.algebraMap_end_apply, TensorProduct.smul_tmul', smul_eq_mul]
  rfl

lemma smul_eq_actHom (m : Module (K ⊗[k] A) (K ⊗[k] Z))
    (h : ∀ (a b : K) (r : A) (z : Z),
      (a ⊗ₜ[k] r : K ⊗[k] A) • (b ⊗ₜ[k] z : K ⊗[k] Z) = (a * b) ⊗ₜ[k] (r • z))
    (r : K ⊗[k] A) (x : K ⊗[k] Z) : r • x = ReaderB.actHom k K A Z r x := by
  induction r using TensorProduct.induction_on with
  | zero => rw [zero_smul, map_zero, LinearMap.zero_apply]
  | tmul c a =>
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero, map_zero]
    | tmul d z => rw [h, actHom_tmul]
    | add x y hx hy => rw [smul_add, map_add, hx, hy]
  | add r s hr hs => rw [add_smul, map_add, LinearMap.add_apply, hr, hs]

/-- Any module structure with the pure-tensor formula is reader B's (and reader A's). -/
lemma action_eq (m : Module (K ⊗[k] A) (K ⊗[k] Z))
    (h : ∀ (a b : K) (r : A) (z : Z),
      (a ⊗ₜ[k] r : K ⊗[k] A) • (b ⊗ₜ[k] z : K ⊗[k] Z) = (a * b) ⊗ₜ[k] (r • z)) :
    m = ReaderB.baseChangeModule k K A Z :=
  Module.ext' _ _ fun r x => smul_eq_actHom m h r x

lemma readerA_module_eq :
    ReaderA.baseChangeModule (k := k) (Λ := A) (Z := Z) K = ReaderB.baseChangeModule k K A Z := rfl

end BaseChange

/-! ## From the frozen `Conclusions` to each reader's package -/

section Unpack

open OAI.ArExplicit.Statement

variable {F R Z : Type} [Field F] [Ring R] [Algebra F R] [AddCommGroup Z] [Module R Z]
  [Module F Z] [IsScalarTower F R Z]

lemma nonproj_prod (h : ¬ Module.Projective R Z) : ¬ Module.Projective R (Z × R) := by
  intro hp
  exact h (Module.Projective.of_split (LinearMap.inl R Z R) (LinearMap.fst R Z R)
    (LinearMap.fst_comp_inl R Z R))

lemma toB (h : Conclusions F R Z) : ReaderB.ARData F R Z := by
  obtain ⟨hA, hZ, hnp, hgp, hZZ, hZR, ⟨e⟩, hrad⟩ := h
  obtain ⟨φ, hs, hk⟩ := quotMap_of_frozen e
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hne⟩ := (pow_four_ne_bot_iff _).mp hrad
  exact
  { findimAlg := hA
    findimMod := hZ
    nonprojective := hnp
    extSelf := fun i hi x => @Subsingleton.elim _ (hZZ i (by omega)) x 0
    extAlg := fun i hi x => @Subsingleton.elim _ (hZR i (by omega)) x 0
    gorensteinProjective := gp_B hgp
    split := ⟨quotEquivOfKer (ReaderB.rad R) φ hs (fun x => (hk x).trans (mem_radB_iff x).symm)⟩
    radFourth := ⟨a, b, c, d, (mem_radB_iff _).mpr ha, (mem_radB_iff _).mpr hb,
      (mem_radB_iff _).mpr hc, (mem_radB_iff _).mpr hd, hne⟩ }

lemma toC (h : Conclusions F R Z) : ReaderC.Conclusions F R Z := by
  obtain ⟨hA, hZ, hnp, hgp, hZZ, hZR, ⟨e⟩, hrad⟩ := h
  obtain ⟨φ, hs, hk⟩ := quotMap_of_frozen e
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hne⟩ := (pow_four_ne_bot_iff _).mp hrad
  refine ⟨hnp, fun i hi => ⟨hZZ i (by omega), hZR i (by omega)⟩, gp_C hgp, ?_, ?_⟩
  · refine ⟨(Ring.jacobson R).toTwoSided, ?_, ⟨(quotEquivOfKer _ φ hs ?_).toRingEquiv⟩⟩
    · ext x
      rw [Ideal.coe_toTwoSided]
      exact (mem_jacRadC_iff x).symm
    · intro x
      rw [hk, Ideal.mem_toTwoSided]
  · intro hbot
    have hmem : a * b * c * d ∈ AddSubgroup.closure {p : R | ∃ a b c d : R, a ∈ ReaderC.JacRad R ∧
        b ∈ ReaderC.JacRad R ∧ c ∈ ReaderC.JacRad R ∧ d ∈ ReaderC.JacRad R ∧ p = a * b * c * d} :=
      AddSubgroup.subset_closure ⟨a, b, c, d, (mem_jacRadC_iff _).mpr ha, (mem_jacRadC_iff _).mpr hb,
        (mem_jacRadC_iff _).mpr hc, (mem_jacRadC_iff _).mpr hd, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hne hmem

/-- Reader A's conclusions except `EightSimpleClasses`. -/
lemma toA_core (h : Conclusions F R Z) :
    (FiniteDimensional F R ∧ FiniteDimensional F Z ∧ ¬ Module.Projective R Z ∧
      ∀ i : ℕ, 1 ≤ i → ReaderA.ExtVanishes R Z Z i ∧ ReaderA.ExtVanishes R Z R i) ∧
    ReaderA.IsGorensteinProjective R Z ∧
    ReaderA.SemisimpleQuotientIsK8 F R ∧ ReaderA.RadFourthNonzero F R := by
  obtain ⟨hA, hZ, hnp, hgp, hZZ, hZR, ⟨e⟩, hrad⟩ := h
  obtain ⟨φ, hs, hk⟩ := quotMap_of_frozen e
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hne⟩ := (pow_four_ne_bot_iff _).mp hrad
  refine ⟨⟨hA, hZ, hnp, fun i hi => ⟨fun x => @Subsingleton.elim _ (hZZ i (by omega)) x 0,
    fun x => @Subsingleton.elim _ (hZR i (by omega)) x 0⟩⟩, gp_A hgp, ⟨φ, hs, hk⟩, ?_⟩
  intro hbot
  apply hne
  have : a * b * c * d ∈ ((Ring.jacobson R).restrictScalars F) ^ 4 := by
    rw [show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl, Submodule.pow_succ, Submodule.pow_succ,
      Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero, Submodule.one_mul]
    exact Submodule.mul_mem_mul (Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hb) hc) hd
  rw [hbot] at this
  simpa using this

/-- The one link not proved here (OPEN): a split semisimple quotient `F⁸` gives eight simple
classes. Mathematically standard; it is the only missing piece for reader A's conclusions. -/
def EightBridge : Prop :=
  ∀ (F R : Type) [Field F] [Ring R] [Algebra F R],
    ReaderA.SemisimpleQuotientIsK8 F R → ReaderA.EightSimpleClasses R

lemma toA (hE : EightBridge) (h : Conclusions F R Z) : ReaderA.ARThmConclusions F R Z := by
  obtain ⟨h1, h2, h3, h4⟩ := toA_core h
  exact ⟨h1, h2, h3, hE F R h3, h4⟩

lemma ext_sum (h : Conclusions F R Z) (i : ℕ) (hi : 0 < i) :
    Subsingleton (Abelian.Ext (ModuleCat.of R Z) (ModuleCat.of R (Z × R)) i) :=
  ext_prod_right Z Z R (h.2.2.2.2.1 i hi) (h.2.2.2.2.2.1 i hi)

lemma ext_gen (h : Conclusions F R Z) (i : ℕ) (hi : 0 < i) :
    Subsingleton (Abelian.Ext (ModuleCat.of R (Z × R)) (ModuleCat.of R (Z × R)) i) :=
  ext_prod_left Z R (Z × R) (ext_sum h i hi) (ext_projective_left R (Z × R) i hi)

lemma ext_biprod_B (h : Conclusions F R Z) :
    ReaderB.ExtVanishing (ModuleCat.of R Z) (ModuleCat.of R Z ⊞ ModuleCat.of R R) := by
  intro i hi x
  have : Subsingleton (Abelian.Ext (ModuleCat.of R Z) (ModuleCat.of R Z ⊞ ModuleCat.of R R) i) := by
    have := h.2.2.2.2.1 i (by omega)
    have := h.2.2.2.2.2.1 i (by omega)
    exact Abelian.Ext.addEquivBiprod.toEquiv.subsingleton
  exact Subsingleton.elim _ _

lemma finite_over (h : Conclusions F R Z) : Module.Finite R Z := by
  have := h.2.1
  exact Module.Finite.of_restrictScalars_finite F R Z

end Unpack


/-! ## Closures: Auslander–Reiten readings -/

section ClosuresAR

open OAI.ArExplicit.Statement

local notation "KK" => FractionRing (MvPolynomial (Fin 3) (ZMod 2))

lemma charP_KK : CharP KK 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin 3) (ZMod 2)) KK) 2

/-! ### Reader A -/

/-- Conditional on the OPEN bridge `EightBridge` (eight simple classes). -/
theorem closure_A_thm11_of_eight (hF : type_of% @OAI.ArExplicit.Statement.main.{0})
    (h8 : EightBridge) : type_of% @ReaderA.readingAR_thm11 := by
  obtain ⟨_, s, hc, -⟩ := hF
  exact ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toA h8 hc⟩

theorem closure_A_thm11_persistence_of_eight (hF : type_of% @OAI.ArExplicit.Statement.main.{0})
    (h8 : EightBridge) : type_of% @ReaderA.readingAR_thm11_persistence := by
  obtain ⟨_, s, -, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  obtain rfl := action_eq act htm
  exact @toA _ _ _ _ _ _ _ _ _ tow h8 hcK

theorem closure_A_thm11_full_of_eight (hF : type_of% @OAI.ArExplicit.Statement.main.{0})
    (h8 : EightBridge) : type_of% @ReaderA.readingAR_thm11_full := by
  obtain ⟨_, s, hc, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toA h8 hc, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  obtain rfl := action_eq act htm
  exact @toA _ _ _ _ _ _ _ _ _ tow h8 hcK

theorem closure_A_generator_of_eight (hF : type_of% @OAI.ArExplicit.Statement.main.{0})
    (h8 : EightBridge) : type_of% @ReaderA.readingAR_generator := by
  obtain ⟨_, s, hc, -⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toA h8 hc, ⟨1, (LinearMap.snd _ _ _).comp (LinearMap.proj 0),
      fun r => ⟨fun _ => (0, r), rfl⟩⟩, nonproj_prod hc.2.2.1,
    fun i hi e => @Subsingleton.elim _ (ext_gen hc i hi) e 0⟩

theorem closure_A_conjectures_fail (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_conjectures_fail := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  have := finite_over hc
  refine ⟨fun h => hc.2.2.1 (h KK _ _ fun i hi e => @Subsingleton.elim _ (ext_sum hc i hi) e 0),
    fun h => hc.2.2.1 (h KK _ _ (gp_A hc.2.2.2.1)
      fun i hi e => @Subsingleton.elim _ (hc.2.2.2.2.1 i hi) e 0)⟩

theorem closure_A_generator_conjecture_fails (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_generator_conjecture_fails := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  have := finite_over hc
  intro h
  exact nonproj_prod hc.2.2.1 (h KK _ _
    ⟨1, (LinearMap.snd _ _ _).comp (LinearMap.proj 0), fun r => ⟨fun _ => (0, r), rfl⟩⟩
    fun i hi e => @Subsingleton.elim _ (ext_gen hc i hi) e 0)

lemma algClosure_data (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    ∃ s : System, Conclusions (AlgebraicClosure KK) (AlgebraicClosure KK ⊗[KK] s.algebraCarrier)
      (AlgebraicClosure KK ⊗[KK] s.moduleCarrier) := by
  obtain ⟨_, s, -, hE⟩ := hF
  obtain ⟨act, tow, htm, hcK⟩ := hE (AlgebraicClosure KK)
  obtain rfl := action_eq act htm
  exact ⟨s, hcK⟩

theorem closure_A_conjectures_fail_algebraicClosure
    (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_conjectures_fail_algebraicClosure := by
  obtain ⟨s, hc⟩ := algClosure_data hF
  have := hc.1
  have := hc.2.1
  exact ⟨fun h => hc.2.2.1 (h _ _ fun i hi e => @Subsingleton.elim _ (ext_sum hc i hi) e 0),
    fun h => hc.2.2.1 (h _ _ (gp_A hc.2.2.2.1)
      fun i hi e => @Subsingleton.elim _ (hc.2.2.2.2.1 i hi) e 0)⟩

theorem closure_A_conjectures_fail_algClosed_char2
    (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderA.readingAR_conjectures_fail_algClosed_char2 := by
  have := charP_KK
  obtain ⟨h1, h2⟩ := closure_A_conjectures_fail_algebraicClosure hF
  exact ⟨AlgebraicClosure KK, inferInstance, inferInstance, inferInstance, h1, h2⟩

/-! ### Reader B -/

theorem closure_B_thm_1_1_existence (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_thm_1_1_existence := by
  obtain ⟨_, s, hc, -⟩ := hF
  exact ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toB hc⟩

theorem closure_B_thm_1_1_persistence (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_thm_1_1_persistence := by
  obtain ⟨_, s, -, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  obtain rfl := action_eq act htm
  exact toB hcK

theorem closure_B_thm_1_1_full (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_thm_1_1_full := by
  obtain ⟨_, s, hc, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toB hc, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  obtain rfl := action_eq act htm
  exact toB hcK

theorem closure_B_generator (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_generator := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  have := hc.2.1
  exact ⟨s.algebraCarrier, inferInstance, inferInstance, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, toB hc, inferInstance, nonproj_prod hc.2.2.1,
    ⟨LinearMap.inr _ _ _, LinearMap.snd _ _ _, LinearMap.snd_comp_inr _ _ _⟩,
    fun i hi x => @Subsingleton.elim _ (ext_gen hc i (by omega)) x 0⟩

theorem closure_B_conjectures_fail (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_conjectures_fail := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  refine ⟨fun h => hc.2.2.1 (h KK _ (ModuleCat.of _ s.moduleCarrier) (finite_over hc)
      (ext_biprod_B hc)),
    fun h => hc.2.2.1 (h KK _ (ModuleCat.of _ s.moduleCarrier) (finite_over hc)
      (gp_B hc.2.2.2.1) fun i hi x => @Subsingleton.elim _ (hc.2.2.2.2.1 i (by omega)) x 0)⟩

theorem closure_B_conjectures_fail_algClosed (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderB.readingAR_conjectures_fail_algClosed := by
  have := charP_KK
  obtain ⟨s, hc⟩ := algClosure_data hF
  have := hc.1
  refine ⟨AlgebraicClosure KK, inferInstance, inferInstance, inferInstance, fun h => ?_, fun h => ?_⟩
  · exact hc.2.2.1 (h _ (ModuleCat.of (AlgebraicClosure KK ⊗[KK] s.algebraCarrier)
      (AlgebraicClosure KK ⊗[KK] s.moduleCarrier)) (finite_over hc) (ext_biprod_B hc))
  · exact hc.2.2.1 (h _ (ModuleCat.of (AlgebraicClosure KK ⊗[KK] s.algebraCarrier)
      (AlgebraicClosure KK ⊗[KK] s.moduleCarrier)) (finite_over hc) (gp_B hc.2.2.2.1)
      fun i hi x => @Subsingleton.elim _ (hc.2.2.2.2.1 i (by omega)) x 0)

/-! ### Reader C -/

theorem closure_C_thm11_module (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_thm11_module := by
  obtain ⟨_, s, hc, -⟩ := hF
  obtain ⟨h1, h2, h3, -, -⟩ := toC hc
  exact ⟨s.algebraCarrier, inferInstance, inferInstance, hc.1, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, hc.2.1, h1, h2, h3⟩

theorem closure_C_thm11_radical (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_thm11_radical := by
  obtain ⟨_, s, hc, -⟩ := hF
  obtain ⟨-, -, -, h4, h5⟩ := toC hc
  exact ⟨s.algebraCarrier, inferInstance, inferInstance, hc.1, h4, h5⟩

theorem closure_C_thm11_persistence (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_thm11_persistence := by
  obtain ⟨_, s, hc, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, hc.1, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, hc.2.1, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  exact ⟨act, htm, toC hcK⟩

theorem closure_C_thm11_together (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_thm11_together := by
  obtain ⟨_, s, hc, hE⟩ := hF
  refine ⟨s.algebraCarrier, inferInstance, inferInstance, hc.1, s.moduleCarrier, inferInstance,
    inferInstance, inferInstance, inferInstance, hc.2.1, toC hc, fun K _ _ => ?_⟩
  obtain ⟨act, tow, htm, hcK⟩ := hE K
  exact ⟨act, htm, toC hcK⟩

/-- Unconditional: `Λ` is projective over itself (any finite-dimensional algebra will do). -/
theorem closure_C_ext_first_argument_lambda : type_of% @ReaderC.reading_ar_ext_first_argument_lambda :=
  ⟨KK, inferInstance, inferInstance, inferInstance,
    fun N _ _ i hi => ext_projective_left KK N i (by omega)⟩

theorem closure_C_conjectures_fail_alg_closed_char_two
    (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_conjectures_fail_alg_closed_char_two := by
  have := charP_KK
  obtain ⟨s, hc⟩ := algClosure_data hF
  have := hc.1
  have := hc.2.1
  refine ⟨AlgebraicClosure KK, inferInstance, inferInstance, inferInstance, fun h => ?_, fun h => ?_⟩
  · exact hc.2.2.1 (h _ _ fun i hi => ext_sum hc i (by omega))
  · exact hc.2.2.1 (h _ _ (gp_C hc.2.2.2.1) fun i hi => hc.2.2.2.2.1 i (by omega))

theorem closure_C_conjectures_false (hF : type_of% @OAI.ArExplicit.Statement.main.{0}) :
    type_of% @ReaderC.reading_ar_conjectures_false := by
  obtain ⟨_, s, hc, -⟩ := hF
  have := hc.1
  have := hc.2.1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact hc.2.2.1 (h KK _ _ fun i hi => ext_sum hc i (by omega))
  · exact hc.2.2.1 (h KK _ _ (gp_C hc.2.2.2.1) fun i hi => hc.2.2.2.2.1 i (by omega))

end ClosuresAR

/-! ## Closures: Tachikawa readings -/

section ClosuresTach

local notation "KK" => FractionRing (MvPolynomial (Fin 3) (ZMod 2))

lemma tach_data (hT : type_of% @OAI.Tachikawa.main_theorem) :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra KK A) (M : Type) (_ : AddCommGroup M) (_ : Module A M)
      (_ : Module KK M) (_ : IsScalarTower KK A M),
      FiniteDimensional KK A ∧ FiniteDimensional KK M ∧
      (∃ φ : A ≃ₗ[KK] Module.Dual KK A, ∀ a x b y : A, φ (a * x * b) y = φ x (b * y * a)) ∧
      ¬ Module.Projective A M ∧
      ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M) n) := by
  obtain ⟨A, rA, aA, hfin, ⟨e, h1, h2⟩, M, gM, mA, mk, htow, hfinM, hnp, hext⟩ := hT
  exact ⟨A, rA, aA, M, gM, mA, mk, htow, hfin, hfinM, ⟨e, bimodule_of_frozen e h1 h2⟩, hnp, hext⟩

theorem closure_A_T_thm11 (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderA.readingT_thm11 := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, hsym, hnp, hext⟩ := tach_data hT
  exact ⟨A, rA, aA, M, gM, mk, mA, tw, hA, hsym, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i hi) x 0⟩

theorem closure_A_T_thm11_inParticular (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderA.readingT_thm11_inParticular := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  intro h
  exact hnp (h KK A (selfInjective_of_symmetric φ hφ) M
    fun i hi x => @Subsingleton.elim _ (hext i hi) x 0)

theorem closure_A_T_after_thm11 (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderA.readingT_after_thm11 := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  have := selfInjective_of_symmetric φ hφ
  exact ⟨A, rA, aA, M, gM, mk, mA, tw, ⟨hA, ⟨φ, hφ⟩, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i hi) x 0⟩,
    fun i hi x => @Subsingleton.elim _ (ext_prod_right M M A (hext i hi)
      (ext_injective_right M A i hi)) x 0⟩

theorem closure_A_T_after_thm11_AR_fails (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderA.readingT_after_thm11_AR_fails := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  have := selfInjective_of_symmetric φ hφ
  have := Module.Finite.of_restrictScalars_finite KK A M
  intro h
  exact hnp (h KK A M fun i hi x => @Subsingleton.elim _ (ext_prod_right M M A (hext i hi)
      (ext_injective_right M A i hi)) x 0)

theorem closure_B_T_thm_1_1 (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderB.readingTach_thm_1_1 := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, hsym, hnp, hext⟩ := tach_data hT
  exact ⟨A, rA, aA, M, gM, mA, mk, tw, ⟨hA, hsym, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i (by omega)) x 0⟩⟩

theorem closure_B_T_ext_with_A (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderB.readingTach_ext_with_A := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  have := selfInjective_of_symmetric φ hφ
  refine ⟨A, rA, aA, M, gM, mA, mk, tw, ⟨hA, ⟨φ, hφ⟩, hM, hnp,
    fun i hi x => @Subsingleton.elim _ (hext i (by omega)) x 0⟩, fun i hi x => ?_⟩
  have := hext i (by omega)
  have := ext_injective_right (Λ := A) M A i (by omega)
  have : Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M ⊞ ModuleCat.of A A) i) :=
    Abelian.Ext.addEquivBiprod.toEquiv.subsingleton
  exact Subsingleton.elim _ _

theorem closure_B_T_conjecture_false (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderB.readingTach_conjecture_false := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  have := selfInjective_of_symmetric φ hφ
  intro h
  exact hnp (h KK A (Module.injective_object_of_injective_module A A) (ModuleCat.of A M)
    (Module.Finite.of_restrictScalars_finite KK A M)
    fun i hi x => @Subsingleton.elim _ (hext i (by omega)) x 0)

theorem closure_B_T_AR_false (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderB.readingTach_AR_false := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  have := selfInjective_of_symmetric φ hφ
  intro h
  refine hnp (h KK A (ModuleCat.of A M) (Module.Finite.of_restrictScalars_finite KK A M) ?_)
  intro i hi x
  have := hext i (by omega)
  have := ext_injective_right (Λ := A) M A i (by omega)
  have : Subsingleton (Abelian.Ext (ModuleCat.of A M) (ModuleCat.of A M ⊞ ModuleCat.of A A) i) :=
    Abelian.Ext.addEquivBiprod.toEquiv.subsingleton
  exact Subsingleton.elim _ _

theorem closure_C_T_thm11 (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderC.reading_tach_thm11 := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, hsym, hnp, hext⟩ := tach_data hT
  exact ⟨A, rA, aA, hA, M, gM, mA, mk, tw, hM, hsym, hnp, fun i hi => hext i (by omega)⟩

/-- Unconditional (no frozen hypothesis needed). -/
theorem closure_C_T_sentence_after_thm11 : type_of% @ReaderC.reading_tach_sentence_after_thm11 := by
  intro K _ A _ _ _ hinj M _ _ _ _ _ hM i hi
  exact ext_prod_right M M A (hM i hi) (ext_injective_right M A i (by omega))

theorem closure_C_T_conjecture_false (hT : type_of% @OAI.Tachikawa.main_theorem) :
    type_of% @ReaderC.reading_tach_conjecture_false := by
  obtain ⟨A, rA, aA, M, gM, mA, mk, tw, hA, hM, ⟨φ, hφ⟩, hnp, hext⟩ := tach_data hT
  intro h
  exact hnp (h KK A (selfInjective_of_symmetric φ hφ) M fun i hi => hext i (by omega))

end ClosuresTach

end TargetO.AR

#print axioms TargetO.AR.closure_A_thm11_of_eight
#print axioms TargetO.AR.closure_A_thm11_persistence_of_eight
#print axioms TargetO.AR.closure_A_thm11_full_of_eight
#print axioms TargetO.AR.closure_A_generator_of_eight
#print axioms TargetO.AR.closure_A_conjectures_fail
#print axioms TargetO.AR.closure_A_generator_conjecture_fails
#print axioms TargetO.AR.closure_A_conjectures_fail_algebraicClosure
#print axioms TargetO.AR.closure_A_conjectures_fail_algClosed_char2
#print axioms TargetO.AR.closure_B_thm_1_1_existence
#print axioms TargetO.AR.closure_B_thm_1_1_persistence
#print axioms TargetO.AR.closure_B_thm_1_1_full
#print axioms TargetO.AR.closure_B_generator
#print axioms TargetO.AR.closure_B_conjectures_fail
#print axioms TargetO.AR.closure_B_conjectures_fail_algClosed
#print axioms TargetO.AR.closure_C_thm11_module
#print axioms TargetO.AR.closure_C_thm11_radical
#print axioms TargetO.AR.closure_C_thm11_persistence
#print axioms TargetO.AR.closure_C_thm11_together
#print axioms TargetO.AR.closure_C_ext_first_argument_lambda
#print axioms TargetO.AR.closure_C_conjectures_fail_alg_closed_char_two
#print axioms TargetO.AR.closure_C_conjectures_false
#print axioms TargetO.AR.closure_A_T_thm11
#print axioms TargetO.AR.closure_A_T_thm11_inParticular
#print axioms TargetO.AR.closure_A_T_after_thm11
#print axioms TargetO.AR.closure_A_T_after_thm11_AR_fails
#print axioms TargetO.AR.closure_B_T_thm_1_1
#print axioms TargetO.AR.closure_B_T_ext_with_A
#print axioms TargetO.AR.closure_B_T_conjecture_false
#print axioms TargetO.AR.closure_B_T_AR_false
#print axioms TargetO.AR.closure_C_T_thm11
#print axioms TargetO.AR.closure_C_T_sentence_after_thm11
#print axioms TargetO.AR.closure_C_T_conjecture_false
