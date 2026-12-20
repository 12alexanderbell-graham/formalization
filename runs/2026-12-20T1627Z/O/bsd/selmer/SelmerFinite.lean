import Mathlib
/-!
# Finiteness of the Selmer group `K⟮S, n⟯` (run 2026-12-20T1627Z; Mathlib TODO at OpenAI's pin d13f23b)

A general tool.

Mathlib defines `IsDedekindDomain.selmerGroup` (`Mathlib/RingTheory/DedekindDomain/SelmerGroup.lean`) and lists
"proofs of finiteness for global fields" as a TODO. Proved here, Mathlib only (standard axioms at the pin):

* `SelmerFinite.finite_selmerGroup_empty`: for a Dedekind domain `R` with finite class group and finite `Rˣ/(Rˣ)ⁿ`,
  `K⟮∅, n⟯` is finite. Proof: a class all of whose valuations are divisible by `n` has `(x) = Iⁿ`
  (`exists_pow_eq_of_dvd_count`); two such with `I`, `J` in the same ideal class differ by a unit times an
  `n`-th power (`exists_unit_of_classGroup_eq`); so `K⟮∅, n⟯ / image(Rˣ)` injects into the class group.
* `SelmerFinite.finite_selmerGroup`: the same for any finite `S` (the valuation map to `S → ZMod n` has kernel
  `K⟮∅, n⟯`).
* `SelmerFinite.NumberField.finite_selmerGroup`: for the ring of integers of a number field (class number theorem
  and Dirichlet's unit theorem from Mathlib, `finite_quotient_pow`).

First use: weak Mordell–Weil over ℚ (O176, reader C's rank claim), where the Kummer image of `E(ℚ)` lies in
`K⟮S, 2⟯` of each factor field of `ℚ[T]/(T³ + aT + b)`.
-/
open IsDedekindDomain FractionalIdeal nonZeroDivisors

namespace SelmerFinite
variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma toAdd_valuationOfNeZero (v : HeightOneSpectrum R) (x : Kˣ) :
    Multiplicative.toAdd (v.valuationOfNeZero x) = - count K v (spanSingleton R⁰ (x : K)) := by
  classical
  set p := IsLocalization.sec R⁰ (x : K) with hp
  have hsnd : (algebraMap R K) (p.2 : R) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors p.2.2
  have hx : spanSingleton R⁰ (x : K) =
      spanSingleton R⁰ ((algebraMap R K) (p.2 : R))⁻¹ * ↑(Ideal.span {p.1}) := by
    rw [coeIdeal_span_singleton, spanSingleton_mul_spanSingleton]
    congr 1
    have := IsLocalization.sec_spec R⁰ (x : K)
    rw [← hp] at this
    rw [← this]; field_simp
  rw [count_well_defined K v (spanSingleton_ne_zero_iff.mpr x.ne_zero) hx]
  show Multiplicative.toAdd (v.valuationOfNeZeroToFun x) = _
  simp only [HeightOneSpectrum.valuationOfNeZeroToFun, toAdd_ofAdd]
  rw [← hp]; ring

lemma valuationOfNeZeroMod_mk_eq_one_iff (v : HeightOneSpectrum R) (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (QuotientGroup.mk x) = 1 ↔
      (n : ℤ) ∣ Multiplicative.toAdd (v.valuationOfNeZero x) := by
  erw [HeightOneSpectrum.valuationOfNeZeroMod, MonoidHom.comp_apply, ← QuotientGroup.coe_mk',
    QuotientGroup.map_mk' (G := Kˣ) (N := MonoidHom.range (powMonoidHom n))]
  change Multiplicative.ofAdd ((Int.quotientZMultiplesNatEquivZMod n)
    ((Multiplicative.toAdd (v.valuationOfNeZero x) : ℤ) : ℤ ⧸ AddSubgroup.zmultiples (n:ℤ))) = 1 ↔ _
  rw [ofAdd_eq_one, AddEquiv.map_eq_zero_iff, QuotientAddGroup.eq_zero_iff, Int.mem_zmultiples_iff]

/-- A nonzero fractional ideal all of whose `v`-counts are divisible by `n > 0` is an `n`-th power. -/
lemma exists_pow_eq_of_dvd_count (n : ℕ) (J : FractionalIdeal R⁰ K) (hJ : J ≠ 0)
    (h : ∀ v : HeightOneSpectrum R, (n : ℤ) ∣ count K v J) :
    ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧ I ^ n = J := by
  classical
  set e : HeightOneSpectrum R → ℤ := fun v => count K v J / n with he
  have hfin : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, e v = 0 := by
    filter_upwards [finite_factors J] with v hv
    simp [he, hv]
  set I : FractionalIdeal R⁰ K := ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ e v
  have hI0 : I ≠ 0 := by
    apply finprod_induction (p := fun J : FractionalIdeal R⁰ K => J ≠ 0)
    · exact one_ne_zero
    · intro a b ha hb; exact mul_ne_zero ha hb
    · intro v; exact zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)
  refine ⟨I, hI0, ?_⟩
  have hIn0 : I ^ n ≠ 0 := pow_ne_zero _ hI0
  rw [← finprod_heightOneSpectrum_factorization' K hIn0, ← finprod_heightOneSpectrum_factorization' K hJ]
  apply finprod_congr
  intro v
  congr 1
  rw [count_pow, count_finprod K v e hfin, he]
  exact Int.mul_ediv_cancel' (h v)

/-- Two `n`-th roots of principal ideals in the same ideal class: the generators differ by a unit times an
`n`-th power. -/
lemma exists_unit_of_classGroup_eq (n : ℕ) {x y : Kˣ} {I J : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hJ : J ≠ 0)
    (hIx : I ^ n = spanSingleton R⁰ (x : K)) (hJy : J ^ n = spanSingleton R⁰ (y : K))
    (hc : ClassGroup.mk K (Units.mk0 I hI) = ClassGroup.mk K (Units.mk0 J hJ)) :
    ∃ (u : Rˣ) (γ : Kˣ), (y : K) = algebraMap R K (u : R) * x * γ ^ n := by
  have h1 : ClassGroup.mk K ((Units.mk0 I hI)⁻¹ * Units.mk0 J hJ) = 1 := by
    rw [map_mul, map_inv, hc, inv_mul_cancel]
  rw [ClassGroup.mk_eq_one_iff] at h1
  have hval : (((Units.mk0 I hI)⁻¹ * Units.mk0 J hJ : (FractionalIdeal R⁰ K)ˣ) : FractionalIdeal R⁰ K) =
      I⁻¹ * J := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0]
  set L : FractionalIdeal R⁰ K := (((Units.mk0 I hI)⁻¹ * Units.mk0 J hJ : (FractionalIdeal R⁰ K)ˣ) :
    FractionalIdeal R⁰ K) with hL
  set γ0 := Submodule.IsPrincipal.generator (L : Submodule R K)
  have hLγ : L = spanSingleton R⁰ γ0 := eq_spanSingleton_of_principal L
  have hJI : J = I * spanSingleton R⁰ γ0 := by
    rw [← hLγ, hval, mul_inv_cancel_left₀ hI]
  have hγ0 : γ0 ≠ 0 := by
    intro h0
    rw [h0, spanSingleton_zero, mul_zero] at hJI
    exact hJ hJI
  have hspan : spanSingleton R⁰ (y : K) = spanSingleton R⁰ ((x : K) * γ0 ^ n) := by
    rw [← hJy, hJI, mul_pow, hIx, spanSingleton_pow, spanSingleton_mul_spanSingleton]
  obtain ⟨u, hu⟩ := (spanSingleton_eq_spanSingleton (S := R⁰)).mp hspan.symm
  refine ⟨u, Units.mk0 γ0 hγ0, ?_⟩
  rw [← hu, Units.smul_def, Algebra.smul_def, Units.val_mk0]
  ring

/-- Membership in `K⟮∅, n⟯` of the class of `x`, as divisibility of every count of `(x)`. -/
lemma dvd_count_of_mem_empty (n : ℕ) (x : Kˣ)
    (hx : (QuotientGroup.mk x : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
      selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n))
    (v : HeightOneSpectrum R) : (n : ℤ) ∣ count K v (spanSingleton R⁰ (x : K)) := by
  have := (valuationOfNeZeroMod_mk_eq_one_iff v n x).mp (hx v (Set.notMem_empty v))
  rw [toAdd_valuationOfNeZero] at this
  exact (dvd_neg).mp this

/-- **`K⟮∅, n⟯` is finite** when the class group of `R` and `Rˣ/(Rˣ)ⁿ` are finite (Mathlib TODO,
`Mathlib/RingTheory/DedekindDomain/SelmerGroup.lean`). -/
theorem finite_selmerGroup_empty (n : ℕ) [Fact (0 < n)] [Finite (ClassGroup R)]
    [Finite (Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range)] :
    Finite (selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)) := by
  classical
  set G := selmerGroup (R := R) (K := K) (S := (∅ : Set (HeightOneSpectrum R))) (n := n)
  set U : Subgroup G := (selmerGroup.fromUnit (R := R) (K := K) (n := n)).range with hU
  -- `U` is finite: `fromUnit` factors through the finite group `Rˣ/(Rˣ)ⁿ`.
  have hUfin : Finite U := by
    have hsub : U ≤ (selmerGroup.fromUnitLift (R := R) (K := K) (n := n)).range := by
      rintro _ ⟨u, rfl⟩
      exact ⟨QuotientGroup.mk u, rfl⟩
    have : Finite (selmerGroup.fromUnitLift (R := R) (K := K) (n := n)).range :=
      Set.finite_coe_iff.mpr (Set.finite_range _)
    exact Finite.Set.subset _ hsub
  -- representatives and `n`-th roots of their principal ideals
  have hrep : ∀ g : G, (QuotientGroup.mk ((g : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range).out) :
      Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = g := fun g => QuotientGroup.out_eq' _
  have hroot : ∀ g : G, ∃ I : FractionalIdeal R⁰ K, I ≠ 0 ∧
      I ^ n = spanSingleton R⁰ (((g : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range).out : Kˣ) : K) := by
    intro g
    apply exists_pow_eq_of_dvd_count n _ (spanSingleton_ne_zero_iff.mpr (Units.ne_zero _))
    intro v
    apply dvd_count_of_mem_empty n
    rw [hrep g]; exact g.2
  choose I hI0 hIn using hroot
  let F : G → ClassGroup R := fun g => ClassGroup.mk K (Units.mk0 (I g) (hI0 g))
  have key : ∀ g h : G, F g = F h → g⁻¹ * h ∈ U := by
    intro g h hgh
    obtain ⟨u, γ, hy⟩ := exists_unit_of_classGroup_eq n (hI0 g) (hI0 h) (hIn g) (hIn h) hgh
    refine ⟨u, ?_⟩
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_inv, ← hrep g, ← hrep h, ← QuotientGroup.mk_inv,
      ← QuotientGroup.mk_mul]
    show (QuotientGroup.mk (Units.map (algebraMap R K).toMonoidHom u) :
      Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) = _
    rw [QuotientGroup.eq]
    refine ⟨γ, ?_⟩
    apply Units.ext
    simp only [powMonoidHom_apply, Units.val_pow_eq_pow_val, Units.val_mul, Units.val_inv_eq_inv_val,
      Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe]
    rw [hy]
    field_simp
  have hQ : Finite (G ⧸ U) := by
    refine Finite.of_injective (fun q : G ⧸ U => F q.out) ?_
    intro q1 q2 h
    rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
    exact QuotientGroup.eq.mpr (key _ _ h)
  exact (Subgroup.finite_iff_finite_and_finiteIndex U).mpr ⟨hUfin, Subgroup.finiteIndex_of_finite_quotient⟩

/-- **`K⟮S, n⟯` is finite** for a finite set `S` of primes, when the class group of `R` and `Rˣ/(Rˣ)ⁿ` are
finite. -/
theorem finite_selmerGroup (n : ℕ) [Fact (0 < n)] [Finite (ClassGroup R)]
    [Finite (Rˣ ⧸ (powMonoidHom n : Rˣ →* Rˣ).range)] {S : Set (HeightOneSpectrum R)} (hS : S.Finite) :
    Finite (selmerGroup (R := R) (K := K) (S := S) (n := n)) := by
  have h0 := finite_selmerGroup_empty (R := R) (K := K) n
  have : Finite S := hS.to_subtype
  have : NeZero n := ⟨(Fact.out : 0 < n).ne'⟩
  rw [MonoidHom.finite_iff_finite_ker_range (selmerGroup.valuation (R := R) (K := K) (S := S) (n := n))]
  constructor
  · rw [selmerGroup.valuation_ker_eq]
    exact Finite.of_injective _ (Subgroup.subgroupOfEquivOfLe
      (selmerGroup.monotone (R := R) (K := K) (n := n) (Set.empty_subset S))).injective
  · infer_instance

/-- A finitely generated commutative group modulo `n`-th powers (`n > 0`) is finite. -/
theorem finite_quotient_pow (G : Type*) [CommGroup G] [Monoid.FG G] (n : ℕ) [Fact (0 < n)] :
    Finite (G ⧸ (powMonoidHom n : G →* G).range) := by
  haveI : Group.FG G := Group.fg_iff_monoid_fg.mpr inferInstance
  apply CommGroup.finite_of_fg_isMulTorsion
  intro q
  induction q using QuotientGroup.induction_on with
  | H g =>
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Fact.out, ?_⟩
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨g, rfl⟩

end SelmerFinite

namespace SelmerFinite.NumberField
open _root_.NumberField

variable (L : Type*) [Field L] [NumberField L]

instance finite_units_mod_pow (n : ℕ) [Fact (0 < n)] :
    Finite ((𝓞 L)ˣ ⧸ (powMonoidHom n : (𝓞 L)ˣ →* (𝓞 L)ˣ).range) :=
  SelmerFinite.finite_quotient_pow _ n

/-- **`K⟮S, n⟯` is finite for a number field `K` and a finite set `S` of primes.** -/
theorem finite_selmerGroup (n : ℕ) [Fact (0 < n)] {S : Set (HeightOneSpectrum (𝓞 L))} (hS : S.Finite) :
    Finite (selmerGroup (R := 𝓞 L) (K := L) (S := S) (n := n)) :=
  SelmerFinite.finite_selmerGroup n hS

end SelmerFinite.NumberField
