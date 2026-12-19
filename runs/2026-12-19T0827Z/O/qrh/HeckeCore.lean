import Mathlib
import OAI.NumberTheory.DirichletL.Hecke.Nonvanishing

/-! # Target O, O1 (quasi-RH): ray-class characters over ℚ(√-3) as the release's `Character` (run 2026-12-19T0827Z)

The frozen `HeckeSevenEighths` statement is about OpenAI's own `HeckeFamily.Character` (a `MulChar (𝓞 ⧸ 𝔪) ℂ`
trivial on units) and `HeckeFamily.LFunction` (a theta-lattice Mellin construction divided by 6). The three blind
readers read "every finite-order Hecke L-function over ℚ(√-3)" as: a character of the ray class group mod a nonzero
ideal `𝔣`, extended by zero, and any `F` holomorphic on `ℂ ∖ {1}` equal to `∑_{𝔞 ≠ 0} η(𝔞) N𝔞^{-s}` for Re s > 1.

This module is the bridge, generic in the reader: `IdealChar 𝔣 η` keeps only what every reader's character gives on
principal ideals (𝓞 is a PID, the library's instance `instIsPrincipalIdealRingO`), namely zero off the coprime ideals,
`η ⊤ = 1`, multiplicativity on coprime principal ideals, and `η (a) = η (b)` when `a ≡ b mod 𝔣`. From it:

* `toCharacter`: the release's `Character` with modulus `𝔣` and residue `a ↦ η (lift a)` on units, 0 off units;
* `idealCoeff_toCharacter`: its ideal coefficients are `η` on every nonzero ideal;
* `eqOn_LFunction`: any `F` holomorphic on `ℂ ∖ {1}` with the reader's Dirichlet series on Re s > 1 equals the
  release's `LFunction` on `ℂ ∖ {0, 1}` (identity theorem; `ℂ ∖ {0,1}` is connected);
* `residue_eq_one_iff`: the residue is the trivial `MulChar` iff `η` is 1 on every nonzero coprime ideal;
* `reading_of_frozen`: the frozen statement implies "F s ≠ 0 for Re s > 7/8, s ≠ 1", and at s = 1 for a
  non-principal `η` whenever `F` is continuous at 1 (the release's `LFunction` is entire there).
-/

open Complex Filter Topology
open OAI.SevenEighths.HeckeFamily

noncomputable section

namespace TargetO.QRHHecke

/-- What every reader's ray-class character gives on principal ideals of `𝓞 = O`. -/
structure IdealChar (𝔣 : Ideal O) (η : Ideal O → ℂ) : Prop where
  zero : ∀ I : Ideal O, I ≠ ⊥ → I ⊔ 𝔣 ≠ ⊤ → η I = 0
  top : η ⊤ = 1
  mul : ∀ a b : O, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊔ 𝔣 = ⊤ → Ideal.span {b} ⊔ 𝔣 = ⊤ →
    η (Ideal.span {a * b}) = η (Ideal.span {a}) * η (Ideal.span {b})
  ray : ∀ a b : O, a ≠ 0 → b ≠ 0 → Ideal.span {a} ⊔ 𝔣 = ⊤ → Ideal.span {b} ⊔ 𝔣 = ⊤ → a - b ∈ 𝔣 →
    η (Ideal.span {a}) = η (Ideal.span {b})

variable {𝔣 : Ideal O}

theorem isUnit_mk_iff (z : O) : IsUnit (Ideal.Quotient.mk 𝔣 z) ↔ Ideal.span {z} ⊔ 𝔣 = ⊤ := by
  constructor
  · rintro ⟨u, hu⟩
    obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (↑u⁻¹ : O ⧸ 𝔣)
    have h1 : Ideal.Quotient.mk 𝔣 (z * w) = Ideal.Quotient.mk 𝔣 1 := by
      rw [map_mul, hw, ← hu, Units.mul_inv, map_one]
    have h2 : z * w - 1 ∈ 𝔣 := Ideal.Quotient.eq.mp h1
    rw [Ideal.eq_top_iff_one]
    have : (1 : O) = z * w - (z * w - 1) := by ring
    rw [this]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self z)))
      (Ideal.mem_sup_right h2)
  · intro h
    have h1 : (1 : O) ∈ Ideal.span {z} ⊔ 𝔣 := h ▸ Submodule.mem_top
    obtain ⟨y, hy, m, hm, hym⟩ := Submodule.mem_sup.mp h1
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hy
    refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk 𝔣 w, ?_⟩
    rw [← map_mul, ← map_one (Ideal.Quotient.mk 𝔣), Ideal.Quotient.eq]
    have : z * w - 1 = -m := by rw [← hym]; ring
    rw [this]; exact 𝔣.neg_mem hm

theorem exists_lift (h𝔣 : 𝔣 ≠ ⊥) (x : O ⧸ 𝔣) : ∃ z : O, z ≠ 0 ∧ Ideal.Quotient.mk 𝔣 z = x := by
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  by_cases hz : z = 0
  · obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h𝔣
    refine ⟨m, hm0, ?_⟩
    rw [hz, Ideal.Quotient.eq]; simpa using hm
  · exact ⟨z, hz, rfl⟩

/-- A nonzero lift of a residue class. -/
def lift (h𝔣 : 𝔣 ≠ ⊥) (x : O ⧸ 𝔣) : O := (exists_lift h𝔣 x).choose

theorem lift_ne_zero (h𝔣 : 𝔣 ≠ ⊥) (x : O ⧸ 𝔣) : lift h𝔣 x ≠ 0 := (exists_lift h𝔣 x).choose_spec.1

theorem mk_lift (h𝔣 : 𝔣 ≠ ⊥) (x : O ⧸ 𝔣) : Ideal.Quotient.mk 𝔣 (lift h𝔣 x) = x :=
  (exists_lift h𝔣 x).choose_spec.2

/-- `η` on the principal ideal of any nonzero representative of a unit class is the value at the chosen lift. -/
theorem eta_lift {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {z : O} (hz : z ≠ 0)
    (hu : IsUnit (Ideal.Quotient.mk 𝔣 z)) :
    η (Ideal.span {lift h𝔣 (Ideal.Quotient.mk 𝔣 z)}) = η (Ideal.span {z}) := by
  have hl := mk_lift h𝔣 (Ideal.Quotient.mk 𝔣 z)
  refine hη.ray _ _ (lift_ne_zero _ _) hz ?_ ((isUnit_mk_iff z).mp hu) (Ideal.Quotient.eq.mp hl)
  rw [← isUnit_mk_iff, hl]; exact hu

open Classical in
/-- The residue character of `η`: `a ↦ η (lift a)` on units of `O ⧸ 𝔣`, `0` off units. -/
def residueOf {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) : MulChar (O ⧸ 𝔣) ℂ where
  toFun x := if IsUnit x then η (Ideal.span {lift h𝔣 x}) else 0
  map_one' := by
    rw [if_pos isUnit_one]
    have h := eta_lift hη h𝔣 (z := 1) one_ne_zero (by rw [map_one]; exact isUnit_one)
    rw [map_one] at h
    rw [h, Ideal.span_singleton_one, hη.top]
  map_mul' x y := by
    by_cases hx : IsUnit x
    · by_cases hy : IsUnit y
      · have hxy : IsUnit (x * y) := hx.mul hy
        rw [if_pos hxy, if_pos hx, if_pos hy]
        set a := lift h𝔣 x; set b := lift h𝔣 y
        have ha := lift_ne_zero h𝔣 x; have hb := lift_ne_zero h𝔣 y
        have hma : Ideal.Quotient.mk 𝔣 a = x := mk_lift h𝔣 x
        have hmb : Ideal.Quotient.mk 𝔣 b = y := mk_lift h𝔣 y
        have hab : Ideal.Quotient.mk 𝔣 (a * b) = x * y := by rw [map_mul, hma, hmb]
        have h1 := eta_lift hη h𝔣 (mul_ne_zero ha hb) (by rw [hab]; exact hxy)
        rw [hab] at h1
        rw [h1, hη.mul a b ha hb ((isUnit_mk_iff a).mp (hma ▸ hx)) ((isUnit_mk_iff b).mp (hmb ▸ hy))]
      · have : ¬ IsUnit (x * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
        rw [if_neg this, if_neg hy, mul_zero]
    · have : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
      rw [if_neg this, if_neg hx, zero_mul]
  map_nonunit' x hx := by
    show (if IsUnit x then η (Ideal.span {lift h𝔣 x}) else 0) = 0
    rw [if_neg hx]

open Classical in
theorem residueOf_def {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) (x : O ⧸ 𝔣) :
    residueOf hη h𝔣 x = if IsUnit x then η (Ideal.span {lift h𝔣 x}) else 0 := rfl

theorem residueOf_apply {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {z : O} (hz : z ≠ 0) :
    residueOf hη h𝔣 (Ideal.Quotient.mk 𝔣 z) = η (Ideal.span {z}) := by
  rw [residueOf_def]
  by_cases hu : IsUnit (Ideal.Quotient.mk 𝔣 z)
  · rw [if_pos hu, eta_lift hη h𝔣 hz hu]
  · rw [if_neg hu, hη.zero _ (by simpa using hz) (fun h => hu ((isUnit_mk_iff z).mpr h))]

theorem residueOf_unit {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) (u : Oˣ) :
    residueOf hη h𝔣 (Ideal.Quotient.mk 𝔣 ↑u) = 1 := by
  rw [residueOf_apply hη h𝔣 u.ne_zero, Ideal.span_singleton_eq_top.mpr u.isUnit, hη.top]

/-- The release's `Character` built from a reader's character. -/
def toCharacter {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) : Character :=
  Character.ofResidue 𝔣 h𝔣 (residueOf hη h𝔣) (residueOf_unit hη h𝔣)

theorem toCharacter_residue {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) :
    (toCharacter hη h𝔣).residue = residueOf hη h𝔣 := rfl

theorem idealCoeff_toCharacter {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {I : Ideal O}
    (hI : I ≠ ⊥) : idealCoeff (toCharacter hη h𝔣) I = η I := by
  set z := Submodule.IsPrincipal.generator I
  have hzI : Ideal.span {z} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hz : z ≠ 0 := fun h => hI (by rw [← hzI, h, Ideal.span_singleton_eq_bot.mpr rfl])
  rw [← hzI, idealCoeff_span _ hz]
  exact residueOf_apply hη h𝔣 hz

/-- The residue is trivial iff `η` is `1` on every nonzero ideal coprime to `𝔣`. -/
theorem residue_eq_one_iff {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) :
    residueOf hη h𝔣 = 1 ↔ ∀ I : Ideal O, I ≠ ⊥ → I ⊔ 𝔣 = ⊤ → η I = 1 := by
  constructor
  · intro h I hI hcop
    set z := Submodule.IsPrincipal.generator I
    have hzI : Ideal.span {z} = I := Submodule.IsPrincipal.span_singleton_generator I
    have hz : z ≠ 0 := fun h => hI (by rw [← hzI, h, Ideal.span_singleton_eq_bot.mpr rfl])
    have hu : IsUnit (Ideal.Quotient.mk 𝔣 z) := (isUnit_mk_iff z).mpr (hzI ▸ hcop)
    rw [← hzI, ← residueOf_apply hη h𝔣 hz, h]
    exact MulChar.one_apply hu
  · intro h
    refine MulChar.ext fun a => ?_
    have hu : IsUnit (a : O ⧸ 𝔣) := a.isUnit
    rw [MulChar.one_apply hu]
    rw [residueOf_def, if_pos hu]
    have hl := mk_lift h𝔣 (a : O ⧸ 𝔣)
    have hu' : IsUnit (Ideal.Quotient.mk 𝔣 (lift h𝔣 (a : O ⧸ 𝔣))) := by rw [hl]; exact hu
    exact h _ (by simpa using lift_ne_zero h𝔣 _) ((isUnit_mk_iff _).mp hu')

/-- On Re s > 1 the reader's Dirichlet series sums to the release's `LFunction`. -/
theorem hasSum_LFunction {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {s : ℂ} (hs : 1 < s.re)
    {v : ℂ} (hv : HasSum (fun I : {I : Ideal O // I ≠ ⊥} => η I.1 / ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ s) v) :
    v = LFunction (toCharacter hη h𝔣) s := by
  rw [LFunction_eq_ideal_tsum _ hs]
  have hsupp : Function.support (idealTerm (toCharacter hη h𝔣) s) ⊆ {I | I ≠ ⊥} := by
    intro I hI h0
    apply hI
    have h0' : I = ⊥ := by simpa using h0
    rw [h0', idealTerm, ← Submodule.zero_eq_bot, idealCoeff_zero, zero_div]
  have hfun : (fun I : {I : Ideal O // I ≠ ⊥} => idealTerm (toCharacter hη h𝔣) s I.1) =
      (fun I : {I : Ideal O // I ≠ ⊥} => η I.1 / ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ s) := by
    funext I
    simp only [idealTerm]
    rw [idealCoeff_toCharacter hη h𝔣 I.2]
  have hv' : HasSum (fun I : {I : Ideal O // I ≠ ⊥} => idealTerm (toCharacter hη h𝔣) s I.1) v := hfun ▸ hv
  exact ((hasSum_subtype_iff_of_support_subset hsupp).mp hv').tsum_eq.symm

theorem isPreconnected_compl_zero_one : IsPreconnected ({0, 1}ᶜ : Set ℂ) :=
  (Set.Countable.isConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
    (Set.Finite.insert 0 (Set.finite_singleton 1)).countable).isPreconnected

/-- Identity theorem: `F` equals the release's `LFunction` on `ℂ ∖ {0, 1}`. -/
theorem eqOn_LFunction (χ : Character) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hser : ∀ s : ℂ, 1 < s.re → F s = LFunction χ s) : Set.EqOn F (LFunction χ) {0, 1}ᶜ := by
  have hU : IsOpen ({0, 1}ᶜ : Set ℂ) := (Set.toFinite _).isClosed.isOpen_compl
  have hFU : AnalyticOnNhd ℂ F {0, 1}ᶜ :=
    (hF.mono (by intro x hx h; exact hx (by simp [h]))).analyticOnNhd hU
  have hLU : AnalyticOnNhd ℂ (LFunction χ) {0, 1}ᶜ := by
    refine DifferentiableOn.analyticOnNhd (fun x hx => ?_) hU
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx
    exact (LFunction_differentiableAt χ hx.1 (Or.inl hx.2)).differentiableWithinAt
  have h2 : (2 : ℂ) ∈ ({0, 1}ᶜ : Set ℂ) := by norm_num
  refine hFU.eqOn_of_preconnected_of_eventuallyEq hLU isPreconnected_compl_zero_one h2 ?_
  have hopen : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  filter_upwards [hopen.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs using hser s hs

/-- Two functions continuous at `1` and equal on `ℂ ∖ {0, 1}` agree at `1`. -/
theorem eq_at_one {F G : ℂ → ℂ} (hF : ContinuousAt F 1) (hG : ContinuousAt G 1)
    (h : Set.EqOn F G {0, 1}ᶜ) : F 1 = G 1 := by
  have hev : F =ᶠ[𝓝[≠] (1 : ℂ)] G := by
    have : ({0}ᶜ : Set ℂ) ∈ 𝓝 (1 : ℂ) := isOpen_compl_singleton.mem_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds this] with s hs1 hs0
    exact h (by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hs0, hs1⟩)
  exact tendsto_nhds_unique (hF.tendsto.mono_left nhdsWithin_le_nhds)
    ((hG.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- The bridge: the frozen statement gives every reader's conclusion, for any reader character satisfying
`IdealChar` and any `F` holomorphic off 1 with the reader's series on Re s > 1. -/
theorem reading_of_frozen (hfrozen : type_of% @LFunction_ne_zero_of_seven_eighths_lt_re)
    {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hser : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : {I : Ideal O // I ≠ ⊥} => η I.1 / ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ s) (F s))
    {s : ℂ} (hs : 7 / 8 < s.re)
    (h1 : s = 1 → ¬ (∀ I : Ideal O, I ≠ ⊥ → I ⊔ 𝔣 = ⊤ → η I = 1) ∧ ContinuousAt F 1) : F s ≠ 0 := by
  set χ := toCharacter hη h𝔣
  have heq : Set.EqOn F (LFunction χ) {0, 1}ᶜ :=
    eqOn_LFunction χ hF (fun s hs => hasSum_LFunction hη h𝔣 hs (hser s hs))
  by_cases hs1 : s = 1
  · subst hs1
    obtain ⟨hnp, hc⟩ := h1 rfl
    have hres : χ.residue ≠ 1 := fun h => hnp ((residue_eq_one_iff hη h𝔣).mp h)
    rw [eq_at_one hc (LFunction_entire_nonprincipal χ hres).continuous.continuousAt heq]
    exact hfrozen χ hs (fun h => hres h.1)
  · have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    rw [heq (by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hs0, hs1⟩)]
    exact hfrozen χ hs (fun h => hs1 h.2)

/-! ## The principal pole (needed by reader B, who claims `F 1 ≠ 0` whenever `F` is continuous at 1)

`regularizedLatticeL w s = (s - 1) · latticeL w s` off `{0, 1}` and is differentiable at 1, with value
`π · 2 · dualScalar N · ∑ w` there; for the principal residue `∑ w` counts the unit classes among the
coordinates, so it is a positive integer. Hence `(s - 1) F(s)` has a nonzero limit at 1 and `F` is not
continuous there. -/

open OAI.SevenEighths.HeckeTheta in
theorem sum_coefficients_ne_zero (χ : Character) (h : χ.residue = 1) : ∑ a, coefficients χ a ≠ 0 := by
  classical
  have hterm : ∀ a, coefficients χ a =
      ((if IsUnit (Ideal.Quotient.mk χ.modulus (coordinateElement ↑↑a.1 ↑↑a.2)) then 1 else 0 : ℕ) : ℂ) := by
    intro a
    rw [coefficients, elementCoeff, h]
    split_ifs with hu
    · simp [MulChar.one_apply hu]
    · simp [MulChar.map_nonunit _ hu]
  simp_rw [hterm]
  rw [← Nat.cast_sum, Nat.cast_ne_zero, Finset.sum_boole]
  simp only [ne_eq, Nat.cast_id, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    true_implies, not_forall, not_not]
  have hN := χ.period_pos
  refine ⟨(⟨1 % χ.period, Nat.mod_lt _ hN⟩, ⟨0, hN⟩), ?_⟩
  have : Ideal.Quotient.mk χ.modulus (coordinateElement ((1 % χ.period : ℕ) : ℤ) ((0 : ℕ) : ℤ)) = 1 := by
    rw [← map_one (Ideal.Quotient.mk χ.modulus), Ideal.Quotient.eq]
    have hdiv : (1 % χ.period : ℕ) + χ.period * (1 / χ.period) = 1 := Nat.mod_add_div 1 χ.period
    have : coordinateElement ((1 % χ.period : ℕ) : ℤ) ((0 : ℕ) : ℤ) - 1 =
        -((χ.period : O) * ((1 / χ.period : ℕ) : O)) := by
      simp only [coordinateElement, Nat.cast_zero, Int.cast_zero, zero_mul, add_zero, Int.cast_natCast]
      have h' : ((1 % χ.period : ℕ) : O) + (χ.period : O) * ((1 / χ.period : ℕ) : O) = 1 := by
        exact_mod_cast congrArg (Nat.cast : ℕ → O) hdiv
      linear_combination h'
    rw [this]
    exact χ.modulus.neg_mem (χ.modulus.mul_mem_right _ χ.period_mem)
  simpa using this ▸ isUnit_one

open OAI.SevenEighths.HeckeTheta in
theorem regularized_one_ne_zero (χ : Character) (h : χ.residue = 1) :
    regularizedLatticeL (coefficients χ) 1 ≠ 0 := by
  rw [regularizedLatticeL, regularizedCompleted, pair_g₀]
  simp only [sub_self, zero_mul, zero_add, Complex.cpow_one, Complex.Gamma_one, inv_one, mul_one]
  have hN : (0 : ℝ) < χ.period := by exact_mod_cast χ.period_pos
  have hd : dualScalar χ.period ≠ 0 := by
    rw [dualScalar]
    refine mul_ne_zero ?_ ?_ <;> rw [Complex.ofReal_ne_zero] <;> exact (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have := sum_coefficients_ne_zero χ h
  simp only [ne_eq, mul_eq_zero, not_or, OfNat.ofNat_ne_zero, not_false_eq_true, true_and]
  exact ⟨hpi, hd, this⟩

/-- For the principal character, no `F` holomorphic off 1 with the series on Re s > 1 is continuous at 1. -/
theorem not_continuousAt_principal {η : Ideal O → ℂ} (hη : IdealChar 𝔣 η) (h𝔣 : 𝔣 ≠ ⊥) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hser : ∀ s : ℂ, 1 < s.re →
      HasSum (fun I : {I : Ideal O // I ≠ ⊥} => η I.1 / ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ s) (F s))
    (hp : ∀ I : Ideal O, I ≠ ⊥ → I ⊔ 𝔣 = ⊤ → η I = 1) : ¬ ContinuousAt F 1 := by
  intro hc
  set χ := toCharacter hη h𝔣
  have hres : χ.residue = 1 := (residue_eq_one_iff hη h𝔣).mpr hp
  have heq : Set.EqOn F (LFunction χ) {0, 1}ᶜ :=
    eqOn_LFunction χ hF (fun s hs => hasSum_LFunction hη h𝔣 hs (hser s hs))
  set G := OAI.SevenEighths.HeckeTheta.regularizedLatticeL (coefficients χ)
  have hG : ContinuousAt G 1 :=
    (OAI.SevenEighths.HeckeTheta.regularizedLatticeL_differentiableAt _ one_ne_zero).continuousAt
  have hH : ContinuousAt (fun s => 6 * ((s - 1) * F s)) 1 :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).mul hc)
  have hGH : Set.EqOn (fun s => 6 * ((s - 1) * F s)) G {0, 1}ᶜ := by
    intro s hs
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
    have hFs := heq (by simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact hs)
    simp only [G]
    rw [OAI.SevenEighths.HeckeTheta.regularizedLatticeL_eq _ hs.1 hs.2, hFs, LFunction, continuedLattice]
    ring
  have h1 := eq_at_one hH hG hGH
  simp only [sub_self, zero_mul, mul_zero] at h1
  exact regularized_one_ne_zero χ hres h1.symm

end TargetO.QRHHecke

#print axioms TargetO.QRHHecke.reading_of_frozen
#print axioms TargetO.QRHHecke.not_continuousAt_principal
