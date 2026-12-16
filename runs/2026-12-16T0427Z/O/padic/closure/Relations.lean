import Mathlib
import Readings.PadicA
import Readings.PadicB
import Readings.PadicC
import ComparatorChallenges.PadicLogarithms
import Closure.PadicLogBridge

/-!
# Closure: claims 2 (`reading_prime_logs`) and 3 (`reading_log_relations`), family 382, target O

Part 1 copies (and adapts to the challenge's `PadicComplex.IsLog`) the description of the kernel of
the logarithm from OpenAI's library (`OAI/NumberTheory/Transcendence/PadicLogarithms/Log/Exp.lean`,
lemmas `norm_hasSum_le`, `error_le`, `norm_of_quadratic`, `norm_log_error`, `norm_log`, `kernel`).
-/

noncomputable section

namespace TargetO.PadicRel

open PadicComplex MvPolynomial
open TargetO.PadicLog TargetO.PadicLog.LogTheory
open OAI.NumberTheory.Transcendence.PadicLogarithms

/-! ## The kernel of `log` -/

section Kernel
variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NormedField K]

lemma norm_hasSum_le [IsUltrametricDist K] {f : ℕ → K} {y : K} (hf : HasSum f y)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ n, ‖f n‖ ≤ r) : ‖y‖ ≤ r := by
  refine le_of_tendsto' hf.tendsto_sum_nat.norm fun n => ?_
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ih (hb n))

lemma error_le {x : K} (hx : ‖x‖ < expRadius p)
    (n : ℕ) {d : K} (hd : expRadius p ^ (n+1) ≤ ‖d‖) :
    ‖x‖^(n+2) / ‖d‖ ≤ ‖x‖^2 / expRadius p := by
  have hp' := TargetO.PadicLog.expRadius_pos p
  rw [div_le_div_iff₀ ((pow_pos hp' _).trans_le hd) hp', pow_add, mul_comm (‖x‖^n), mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ hd) (sq_nonneg _)
  rw [pow_succ]
  gcongr

lemma norm_of_quadratic [IsUltrametricDist K] {x z : K} (hx : ‖x‖ < expRadius p)
    (hz : ‖z-x‖ ≤ ‖x‖^2 / expRadius p) : ‖z‖ = ‖x‖ := by
  by_cases h : x = 0
  · simpa [h] using hz
  refine norm_eq_of_sub_lt (hz.trans_lt ?_)
  rw [div_lt_iff₀ (TargetO.PadicLog.expRadius_pos p), sq]
  gcongr

variable [NormedAlgebra ℚ_[p] K] [IsUltrametricDist K] {f : K → K}

lemma norm_log_error (hf : IsLog p f) {x : K} (hx : ‖x‖ < expRadius p) :
    ‖f (1+x) - x‖ ≤ ‖x‖^2 / expRadius p := by
  have h := (hasSum_nat_add_iff' 1).mpr
    (hf.series (hx.trans (TargetO.PadicLog.expRadius_lt_one p)))
  simp only [Finset.sum_range_one, pow_zero, zero_add, pow_one, one_mul, Nat.cast_zero,
    div_one] at h
  refine norm_hasSum_le h (div_nonneg (sq_nonneg _) (TargetO.PadicLog.expRadius_pos p).le)
    fun n => ?_
  rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow,
    ← Nat.cast_add_one]
  refine error_le hx n ((TargetO.PadicLog.le_norm_factorial p K (n+2)).trans ?_)
  rw [Nat.factorial_succ, Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)

lemma norm_log (hf : IsLog p f) {x : K} (hx : ‖x-1‖ < expRadius p) :
    ‖f x‖ = ‖x-1‖ := by
  simpa only [add_sub_cancel] using norm_of_quadratic hx (norm_log_error hf hx)

lemma kernel [CharZero K] (hf : IsLog p f) (ha : Approximation p K)
    {x : K} (hx : x ≠ 0) :
    f x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : K)^z := by
  constructor
  · intro h
    obtain ⟨m, hm, z, hz⟩ := ha _ (TargetO.PadicLog.expRadius_pos p) x hx
    refine ⟨m, hm, -z, ?_⟩
    have := (norm_log hf hz).symm
    rw [TargetO.PadicLog.IsLog.balanced hf hx, h, mul_zero, norm_zero, norm_eq_zero,
      sub_eq_zero] at this
    rw [zpow_neg]
    exact eq_inv_of_mul_eq_one_left this
  · rintro ⟨m, hm, z, h⟩
    apply_fun f at h
    rw [TargetO.PadicLog.IsLog.pow hf, TargetO.PadicLog.IsLog.zpow hf, hf.at_p, mul_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

end Kernel

variable (p : ℕ) [Fact p.Prime]

/-- The kernel of the challenge's `log` (OpenAI's `PadicComplex.log_eq_zero`). -/
theorem log_eq_zero {x : ℂ_[p]} (hx : x ≠ 0) :
    PadicComplex.log x = 0 ↔ ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, x ^ m = (p : ℂ_[p])^z :=
  kernel (TargetO.PadicLog.isLog p) (approximation_cp p) hx

theorem log_prod_zpow {κ : Type*} (s : Finset κ) (a : κ → ℂ_[p]) (ha : ∀ i, a i ≠ 0)
    (n : κ → ℤ) :
    PadicComplex.log (∏ i ∈ s, a i ^ n i) = ∑ i ∈ s, (n i : ℂ_[p]) * PadicComplex.log (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [TargetO.PadicLog.IsLog.one (TargetO.PadicLog.isLog p)]
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      (TargetO.PadicLog.isLog p).mul (zpow_ne_zero _ (ha j))
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ha i)),
      TargetO.PadicLog.IsLog.zpow (TargetO.PadicLog.isLog p), ih]

/-! ## Claim 3: frozen ⇒ readings -/

/-- A ring isomorphism between two subrings of `ℂ_[p]` with the same elements. -/
def inclEquiv {S T : Type*} [SetLike S ℂ_[p]] [SetLike T ℂ_[p]] [SubringClass S ℂ_[p]]
    [SubringClass T ℂ_[p]] (A : S) (B : T) (h : ∀ y, y ∈ A ↔ y ∈ B) : A ≃+* B :=
  RingEquiv.ofBijective (incl p A B fun y hy => (h y).mp hy)
    ⟨incl_injective p _ _ _, fun b => ⟨⟨b, (h b).mpr b.2⟩, rfl⟩⟩

/-- Generic form: the frozen ideal statement gives the readers' ideal statement over any
coefficient ring `R` identified with `cpAlg p` compatibly with the inclusions into `ℂ_[p]`. -/
theorem relations_of_frozen
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal)
    {R : Type*} [CommRing R] [Algebra R ℂ_[p]] (e : R ≃+* cpAlg p)
    (he : ∀ r, ((e r : cpAlg p) : ℂ_[p]) = algebraMap R ℂ_[p] r)
    (cR : ℚ → R) (hc : ∀ q, algebraMap R ℂ_[p] (cR q) = (q : ℂ_[p]))
    {s : ℕ} (a : Fin s → ℂ_[p]) (ha : ∀ i, a i ≠ 0) (halg : ∀ i, IsAlgebraic ℚ (a i))
    (V : (Fin s → ℚ) → Prop)
    (hV : ∀ c, V c ↔ ∑ i, (c i : ℂ_[p]) * PadicComplex.log (a i) = 0) :
    RingHom.ker (aeval (R := R) (PadicComplex.log ∘ a)) =
      Ideal.span {P | ∃ c : Fin s → ℚ, V c ∧ P = ∑ i, C (cR (c i)) * X i} := by
  have hinj : Function.Injective (algebraMap R ℂ_[p]) := by
    intro x y hxy
    apply e.injective
    apply Subtype.ext
    rw [he, he]
    exact hxy
  have hcomp : (algebraMap (cpAlg p) ℂ_[p]).comp (e : R →+* cpAlg p) = algebraMap R ℂ_[p] :=
    RingHom.ext he
  have hev : ∀ P : MvPolynomial (Fin s) R,
      aeval (R := cpAlg p) (PadicComplex.log ∘ a) (map (e : R →+* cpAlg p) P) =
        aeval (R := R) (PadicComplex.log ∘ a) P := by
    intro P
    rw [aeval_def, aeval_def, eval₂_map, hcomp]
  have hint : ∀ n : ℤ, cR (n : ℚ) = (n : R) := fun n => hinj (by rw [hc, map_intCast]; push_cast; rfl)
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro P hP
    have hQ : map (e : R →+* cpAlg p) P ∈ RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ a)) := by
      rw [RingHom.mem_ker, hev]
      exact hP
    rw [h p (Fin s) a ha halg] at hQ
    have hP' : P = map (e.symm : cpAlg p →+* R) (map (e : R →+* cpAlg p) P) := by
      have hid : (e.symm : cpAlg p →+* R).comp (e : R →+* cpAlg p) = RingHom.id R :=
        RingHom.ext fun r => e.symm_apply_apply r
      rw [map_map, hid, map_id]
    rw [hP']
    have hm := Ideal.mem_map_of_mem (MvPolynomial.map (e.symm : cpAlg p →+* R)) hQ
    rw [Ideal.map_span] at hm
    refine Ideal.span_mono ?_ hm
    rintro _ ⟨A, ⟨n, rfl, m, hm0, z, hz⟩, rfl⟩
    refine ⟨fun i => (n i : ℚ), (hV _).mpr ?_, ?_⟩
    · have hne : ∀ i ∈ (Finset.univ : Finset (Fin s)), a i ^ n i ≠ 0 :=
        fun i _ => zpow_ne_zero _ (ha i)
      have hl := congrArg PadicComplex.log hz
      rw [TargetO.PadicLog.IsLog.pow (TargetO.PadicLog.isLog p),
        TargetO.PadicLog.IsLog.zpow (TargetO.PadicLog.isLog p), (TargetO.PadicLog.isLog p).at_p,
        mul_zero, log_prod_zpow p _ a ha] at hl
      have := (mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr hm0.ne')
      simpa using this
    · simp [map_sum, hint]
  · rintro _ ⟨c, hc0, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sum, map_mul, aeval_X, aeval_C, hc, Function.comp_apply]
    exact (hV c).mp hc0

theorem fieldRange_equiv_spec (ι : AlgebraicClosure ℚ →+* ℂ_[p]) :
    ∀ y, y ∈ ι.fieldRange ↔ y ∈ cpAlg p := fun _ => mem_fieldRange_iff p ι

theorem log_relations_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal) :
    type_of% @ReaderPadicA.reading_log_relations := by
  intro p _ ι s α hα
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  rw [logA_eq_log]
  exact relations_of_frozen p h (inclEquiv p _ _ (fieldRange_equiv_spec p ι)) (fun _ => rfl)
    (algebraMap ℚ ι.fieldRange) (fun q => by simp) (fun i => ι (α i)) hne
    (fun i => isAlgebraic_of_mem_range p ι (α i)) _ (fun c => Iff.rfl)

/-- The `ℚ`-action on `ℂ_[p]` found by instance search (the completion's action, as used in
reader B's statement) is multiplication by the rational cast. -/
theorem rat_smul_eq (c : ℚ) (x : ℂ_[p]) : c • x = (c : ℂ_[p]) * x := by
  have hU : UniformContinuousConstSMul ℚ (PadicAlgCl p) := ⟨fun c => by
    have h1 : (fun y : PadicAlgCl p => c • y) = fun y => (c : PadicAlgCl p) * y :=
      funext fun y => (Algebra.smul_def c y).trans (by rw [eq_ratCast])
    rw [h1]
    exact uniformContinuous_const_smul (c : PadicAlgCl p)⟩
  have h := @map_rat_smul ℂ_[p] ℂ_[p] _ _
    (@UniformSpace.Completion.instModule ℚ (PadicAlgCl p) _ _ _ _ _ hU)
    (@Algebra.toModule ℚ ℂ_[p] _ _ DivisionRing.toRatAlgebra) _ _ _
    (AddMonoidHom.id ℂ_[p]) c x
  exact h.trans (Rat.smul_def c x)

theorem log_relations_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal) :
    type_of% @ReaderPadicB.reading_log_relations := by
  intro p _ ι s α hα
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  rw [logB_eq_log]
  exact relations_of_frozen p h (inclEquiv p _ _ (fieldRange_equiv_spec p ι)) (fun _ => rfl)
    (algebraMap ℚ ι.fieldRange) (fun q => by simp) (fun i => ι (α i)) hne
    (fun i => isAlgebraic_of_mem_range p ι (α i)) _ (fun c => by simp only [rat_smul_eq p])

theorem range_equiv_spec (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ_[p]) :
    ∀ y, y ∈ (ι.range : Subalgebra ℚ ℂ_[p]) ↔ y ∈ cpAlg p := by
  intro y
  have hmem : y ∈ ι.range ↔ y ∈ ι.toRingHom.fieldRange :=
    ⟨fun ⟨a, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, ha⟩⟩
  exact hmem.trans (mem_fieldRange_iff p ι.toRingHom)

theorem log_relations_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal) :
    type_of% @ReaderPadicC.reading_log_relations := by
  intro p _ ι log hlog s α hα
  have hne : ∀ i, ι (α i) ≠ 0 := fun i => (map_ne_zero ι).mpr (hα i)
  have hfun : ∀ i, log (ι (α i)) = PadicComplex.log (ι (α i)) := fun i => logC_eq p hlog (hne i)
  simp only [hfun]
  exact relations_of_frozen p h (inclEquiv p _ _ (range_equiv_spec p ι)) (fun _ => rfl)
    (algebraMap ℚ (ι.range : Subalgebra ℚ ℂ_[p]))
    (fun q => (IsScalarTower.algebraMap_apply ℚ _ ℂ_[p] q).symm.trans (eq_ratCast _ q))
    (fun i => ι (α i)) hne
    (fun i => isAlgebraic_of_mem_range p ι.toRingHom (α i)) _
    (fun c => by simp only [eq_ratCast])

/-! ## Claim 2: frozen ⇒ readings -/

theorem padicValRat_prod_zpow (ℓ : ℕ) [Fact ℓ.Prime] {κ : Type*} (s : Finset κ) (b : κ → ℚ)
    (hb : ∀ i, b i ≠ 0) (n : κ → ℤ) :
    padicValRat ℓ (∏ i ∈ s, b i ^ n i) = ∑ i ∈ s, n i * padicValRat ℓ (b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj,
      padicValRat.mul (zpow_ne_zero _ (hb j))
        (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hb i)), padicValRat.zpow, ih]

theorem padicValRat_prime {ℓ q : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) :
    padicValRat ℓ (q : ℚ) = if ℓ = q then 1 else 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have : Fact q.Prime := ⟨hq⟩
  split_ifs with h
  · subst h; exact padicValRat.self hℓ.one_lt
  · rw [padicValRat.of_nat, padicValNat_primes h]; rfl

/-- The logarithms of the primes `ℓ ≠ p` are `ℚ`-linearly independent (by the kernel of `log` and
unique factorization in `ℚ`). -/
theorem linIndep_log_primes :
    LinearIndependent ℚ
      (fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => PadicComplex.log ((ℓ.1 : ℂ_[p]))) := by
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  intro s n hn j hj
  have hne : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}, ((ℓ.1 : ℚ)) ≠ 0 :=
    fun ℓ => Nat.cast_ne_zero.mpr ℓ.2.1.ne_zero
  have hne' : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}, ((ℓ.1 : ℂ_[p])) ≠ 0 :=
    fun ℓ => Nat.cast_ne_zero.mpr ℓ.2.1.ne_zero
  have hsum : ∑ i ∈ s, (n i : ℂ_[p]) * PadicComplex.log (i.1 : ℂ_[p]) = 0 := by
    simpa [zsmul_eq_mul] using hn
  rw [← log_prod_zpow p s _ hne' n] at hsum
  obtain ⟨m, hm, z, hz⟩ := (log_eq_zero p
    (Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (hne' i))).mp hsum
  have hq : (∏ i ∈ s, ((i.1 : ℚ)) ^ n i) ^ m = (p : ℚ) ^ z := by
    apply Rat.cast_injective (α := ℂ_[p])
    push_cast
    exact hz
  have hv := congrArg (padicValRat j.1) hq
  have : Fact j.1.Prime := ⟨j.2.1⟩
  rw [padicValRat.pow, padicValRat_prod_zpow _ s _ hne n, padicValRat.zpow,
    padicValRat_prime j.2.1 (Fact.out : p.Prime), ite_eq_right_iff.mpr (fun h => absurd h j.2.2),
    mul_zero] at hv
  have hs : ∑ i ∈ s, n i * padicValRat j.1 (i.1 : ℚ) = n j := by
    rw [Finset.sum_eq_single j]
    · rw [padicValRat_prime j.2.1 j.2.1, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b _ hb
      rw [padicValRat_prime j.2.1 b.2.1,
        ite_eq_right_iff.mpr (fun h => absurd (Subtype.ext h.symm) hb), mul_zero]
    · intro h; exact absurd hj h
  rw [hs] at hv
  have hm' : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  exact (mul_eq_zero.mp hv).resolve_left hm'

theorem frozen_primes
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    AlgebraicIndependent (cpAlg p)
      (fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => PadicComplex.log ((ℓ.1 : ℂ_[p]))) :=
  h p _ (fun ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p} => (ℓ.1 : ℂ_[p]))
    (fun ℓ => Nat.cast_ne_zero.mpr ℓ.2.1.ne_zero) (fun _ => isAlgebraic_natCast _)
    (linIndep_log_primes p)

theorem prime_logs_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicA.reading_prime_logs := by
  intro p _ ι
  rw [logA_eq_log]
  simp only [map_natCast]
  exact (algIndep_fieldRange_iff p ι).mpr (frozen_primes p h)

theorem prime_logs_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicB.reading_prime_logs := by
  intro p _ ι
  rw [logB_eq_log]
  simp only [map_natCast]
  exact (algIndep_fieldRange_iff p ι).mpr (frozen_primes p h)

theorem prime_logs_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.algebraicIndependent_logarithms) :
    type_of% @ReaderPadicC.reading_prime_logs := by
  intro p _ ι log hlog
  have hfun : ∀ ℓ : {ℓ : ℕ // ℓ.Prime ∧ ℓ ≠ p}, log ((ℓ.1 : ℕ) : ℂ_[p]) =
      PadicComplex.log ((ℓ.1 : ℕ) : ℂ_[p]) :=
    fun ℓ => logC_eq p hlog (Nat.cast_ne_zero.mpr ℓ.2.1.ne_zero)
  simp only [hfun]
  exact (algIndep_range_iff p ι).mpr (frozen_primes p h)

/-! ## Claim 3 converses (readings ⇒ frozen), for `Fin s`-indexed families -/

/-- Transport of the rational-forms description between two compatible coefficient rings. -/
theorem transport_ratForms {R R' : Type*} [CommRing R] [Algebra R ℂ_[p]] [CommRing R']
    [Algebra R' ℂ_[p]] (e : R ≃+* R') (he : ∀ r, algebraMap R' ℂ_[p] (e r) = algebraMap R ℂ_[p] r)
    (hinj' : Function.Injective (algebraMap R' ℂ_[p]))
    (cR : ℚ → R) (cR' : ℚ → R') (hc : ∀ q, algebraMap R ℂ_[p] (cR q) = (q : ℂ_[p]))
    (hc' : ∀ q, algebraMap R' ℂ_[p] (cR' q) = (q : ℂ_[p]))
    {s : ℕ} (L : Fin s → ℂ_[p])
    (h : RingHom.ker (aeval (R := R) L) =
      Ideal.span {P | ∃ c : Fin s → ℚ, ∑ i, (c i : ℂ_[p]) * L i = 0 ∧
        P = ∑ i, C (cR (c i)) * X i}) :
    RingHom.ker (aeval (R := R') L) =
      Ideal.span {P | ∃ c : Fin s → ℚ, ∑ i, (c i : ℂ_[p]) * L i = 0 ∧
        P = ∑ i, C (cR' (c i)) * X i} := by
  have hcomp : (algebraMap R' ℂ_[p]).comp (e : R →+* R') = algebraMap R ℂ_[p] := RingHom.ext he
  have hcomp' : (algebraMap R ℂ_[p]).comp (e.symm : R' →+* R) = algebraMap R' ℂ_[p] := by
    refine RingHom.ext fun r => ?_
    rw [RingHom.comp_apply, ← he]
    simp
  have hev : ∀ P : MvPolynomial (Fin s) R',
      aeval (R := R) L (map (e.symm : R' →+* R) P) = aeval (R := R') L P := by
    intro P
    rw [aeval_def, aeval_def, eval₂_map, hcomp']
  refine le_antisymm ?_ (Ideal.span_le.mpr ?_)
  · intro P hP
    have hQ : map (e.symm : R' →+* R) P ∈ RingHom.ker (aeval (R := R) L) := by
      rw [RingHom.mem_ker, hev]
      exact hP
    rw [h] at hQ
    have hP' : P = map (e : R →+* R') (map (e.symm : R' →+* R) P) := by
      have hid : (e : R →+* R').comp (e.symm : R' →+* R) = RingHom.id R' :=
        RingHom.ext fun r => e.apply_symm_apply r
      rw [map_map, hid, map_id]
    rw [hP']
    have hm := Ideal.mem_map_of_mem (MvPolynomial.map (e : R →+* R')) hQ
    rw [Ideal.map_span] at hm
    refine Ideal.span_mono ?_ hm
    rintro _ ⟨A, ⟨c, hc0, rfl⟩, rfl⟩
    refine ⟨c, hc0, ?_⟩
    have hq : ∀ q, (e : R →+* R') (cR q) = cR' q := fun q => hinj' (by
      rw [RingEquiv.coe_toRingHom, he, hc, hc'])
    simp [map_sum, hq]
  · rintro _ ⟨c, hc0, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [map_sum, map_mul, aeval_X, aeval_C, hc']
    exact hc0

/-- Over `cpAlg p`, the rational-forms description implies the frozen (integer forms with a
multiplicative relation) description; the crux is the kernel of `log`. -/
theorem frozen_of_ratForms {s : ℕ} (a : Fin s → ℂ_[p]) (ha : ∀ i, a i ≠ 0)
    (hrat : RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ a)) =
      Ideal.span {P | ∃ c : Fin s → ℚ, ∑ i, (c i : ℂ_[p]) * PadicComplex.log (a i) = 0 ∧
        P = ∑ i, C (algebraMap ℚ (cpAlg p) (c i)) * X i}) :
    RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ a)) =
      Ideal.span {A | ∃ n : Fin s → ℤ, A = ∑ i, (n i : MvPolynomial (Fin s) (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} := by
  have hprod : ∀ n : Fin s → ℤ, (∏ i, a i ^ n i) ≠ 0 :=
    fun n => Finset.prod_ne_zero_iff.mpr fun i _ => zpow_ne_zero _ (ha i)
  rw [hrat]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨c, hc, rfl⟩
    set D : ℕ := ∏ i, (c i).den with hDdef
    have hD : (D : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (c i).den_nz)
    let n : Fin s → ℤ := fun i => (c i).num * ((D / (c i).den : ℕ) : ℤ)
    have hn : ∀ i, (n i : ℚ) = c i * D := by
      intro i
      have hdvd : (c i).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      have hden : ((c i).den : ℚ) ≠ 0 := by exact_mod_cast (c i).den_nz
      simp only [n]
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_div hdvd hden, ← Rat.mul_den_eq_num]
      field_simp
    have hrel : ∑ i, (n i : ℂ_[p]) * PadicComplex.log (a i) = 0 := by
      have : ∑ i, (n i : ℂ_[p]) * PadicComplex.log (a i) =
          (D : ℂ_[p]) * ∑ i, (c i : ℂ_[p]) * PadicComplex.log (a i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ((n i : ℚ) : ℂ_[p]) = ((c i * D : ℚ) : ℂ_[p]) := by rw [hn]
        push_cast at h1
        rw [h1]
        ring
      rw [this, hc, mul_zero]
    obtain ⟨m, hm, z, hz⟩ := (log_eq_zero p (hprod n)).mp (by rw [log_prod_zpow p _ a ha]; exact hrel)
    have hmem : (∑ i, (n i : MvPolynomial (Fin s) (cpAlg p)) * X i) ∈
        Ideal.span {A | ∃ n : Fin s → ℤ, A = ∑ i, (n i : MvPolynomial (Fin s) (cpAlg p)) * X i ∧
          ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z} :=
      Ideal.subset_span ⟨n, rfl, m, hm, z, hz⟩
    have heq : ∑ i, C (algebraMap ℚ (cpAlg p) (c i)) * X i =
        C (algebraMap ℚ (cpAlg p) (D : ℚ)⁻¹) *
          ∑ i, (n i : MvPolynomial (Fin s) (cpAlg p)) * X i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← mul_assoc]
      congr 1
      rw [← map_intCast (C : cpAlg p →+* MvPolynomial (Fin s) (cpAlg p)), ← map_mul C,
        ← map_intCast (algebraMap ℚ (cpAlg p)), ← map_mul, hn i]
      congr 2
      field_simp
    rw [SetLike.mem_coe, heq]
    exact Ideal.mul_mem_left _ _ hmem
  · rw [Ideal.span_le]
    rintro _ ⟨n, rfl, m, hm0, z, hz⟩
    apply Ideal.subset_span
    refine ⟨fun i => (n i : ℚ), ?_, ?_⟩
    · have hl := congrArg PadicComplex.log hz
      rw [TargetO.PadicLog.IsLog.pow (TargetO.PadicLog.isLog p),
        TargetO.PadicLog.IsLog.zpow (TargetO.PadicLog.isLog p), (TargetO.PadicLog.isLog p).at_p,
        mul_zero, log_prod_zpow p _ a ha] at hl
      have := (mul_eq_zero.mp hl).resolve_left (Nat.cast_ne_zero.mpr hm0.ne')
      simpa using this
    · simp [map_intCast]

/-- The frozen claim 3 restricted to `Fin s`-indexed families. -/
def RelationsFin (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (s : ℕ) (a : Fin s → ℂ_[p]), (∀ i, a i ≠ 0) → (∀ i, IsAlgebraic ℚ (a i)) →
    RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ a)) =
      Ideal.span {A | ∃ n : Fin s → ℤ, A = ∑ i, (n i : MvPolynomial (Fin s) (cpAlg p)) * X i ∧
        ∃ m : ℕ, 0 < m ∧ ∃ z : ℤ, (∏ i, a i ^ n i)^m = (p : ℂ_[p]) ^ z}

theorem cpAlg_hc (q : ℚ) : algebraMap (cpAlg p) ℂ_[p] (algebraMap ℚ (cpAlg p) q) = (q : ℂ_[p]) :=
  (IsScalarTower.algebraMap_apply ℚ _ ℂ_[p] q).symm.trans (eq_ratCast _ q)

theorem log_relations_fin_of_A (hr : type_of% @ReaderPadicA.reading_log_relations) :
    RelationsFin p := by
  intro s b hb halg
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have r := hr p j α hα
  rw [logA_eq_log] at r
  exact frozen_of_ratForms p _ hb (transport_ratForms p (inclEquiv p _ _ (fieldRange_equiv_spec p j))
    (fun _ => rfl) Subtype.val_injective (algebraMap ℚ j.fieldRange) (algebraMap ℚ (cpAlg p))
    (fun q => by simp) (cpAlg_hc p) _ r)

theorem log_relations_fin_of_B (hr : type_of% @ReaderPadicB.reading_log_relations) :
    RelationsFin p := by
  intro s b hb halg
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  set j := (emb p).toRingHom
  have r := hr p j s α hα
  rw [logB_eq_log] at r
  simp only [rat_smul_eq p] at r
  exact frozen_of_ratForms p _ hb (transport_ratForms p (inclEquiv p _ _ (fieldRange_equiv_spec p j))
    (fun _ => rfl) Subtype.val_injective (algebraMap ℚ j.fieldRange) (algebraMap ℚ (cpAlg p))
    (fun q => by simp) (cpAlg_hc p) _ r)

theorem log_relations_fin_of_C (hr : type_of% @ReaderPadicC.reading_log_relations) :
    RelationsFin p := by
  intro s b hb halg
  obtain ⟨α, hα, rfl⟩ := exists_preimage p b hb halg
  have r := hr p (emb p) PadicComplex.log (isPadicLog_log p) s α hα
  simp only [eq_ratCast (algebraMap ℚ ℂ_[p])] at r
  exact frozen_of_ratForms p _ hb (transport_ratForms p (inclEquiv p _ _ (range_equiv_spec p (emb p)))
    (fun _ => rfl) Subtype.val_injective (algebraMap ℚ ((emb p).range : Subalgebra ℚ ℂ_[p]))
    (algebraMap ℚ (cpAlg p))
    (fun q => (IsScalarTower.algebraMap_apply ℚ _ ℂ_[p] q).symm.trans (eq_ratCast _ q))
    (cpAlg_hc p) _ r)

/-- Reindexing: the `Fin s` case of the frozen claim 3 gives the general `Fintype` case. -/
theorem frozen_relations_of_fin (P : ∀ (p : ℕ) [Fact p.Prime], RelationsFin p) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal := by
  intro p _ ι _ a ha halg
  classical
  let e := Fintype.equivFin ι
  have hF := P p _ (a ∘ e.symm) (fun _ => ha _) (fun _ => halg _)
  have hker : ∀ Q, Q ∈ RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ a)) ↔
      rename e Q ∈ RingHom.ker (aeval (R := cpAlg p) (PadicComplex.log ∘ (a ∘ e.symm))) := by
    intro Q
    rw [RingHom.mem_ker, RingHom.mem_ker, aeval_rename]
    have : (PadicComplex.log ∘ (a ∘ e.symm)) ∘ e = PadicComplex.log ∘ a := by
      funext i; simp
    rw [this]
  ext Q
  rw [hker, hF]
  constructor
  · intro hQ
    have hQQ : Q = rename e.symm (rename e Q) := by
      rw [rename_rename]; simp
    rw [hQQ]
    have hm := Ideal.mem_map_of_mem
      (rename e.symm : MvPolynomial (Fin _) (cpAlg p) →ₐ[cpAlg p] MvPolynomial ι (cpAlg p)) hQ
    rw [Ideal.map_span] at hm
    refine Ideal.span_mono ?_ hm
    rintro _ ⟨A, ⟨n, rfl, m, hm, z, hz⟩, rfl⟩
    refine ⟨n ∘ e, ?_, m, hm, z, ?_⟩
    · rw [← e.symm.sum_comp]
      simp [map_sum, rename_X]
    · rw [← hz, ← e.symm.prod_comp]
      simp
  · intro hQ
    have hm := Ideal.mem_map_of_mem
      (rename e : MvPolynomial ι (cpAlg p) →ₐ[cpAlg p] MvPolynomial (Fin _) (cpAlg p)) hQ
    rw [Ideal.map_span] at hm
    refine Ideal.span_mono ?_ hm
    rintro _ ⟨A, ⟨n, rfl, m, hm, z, hz⟩, rfl⟩
    refine ⟨n ∘ e.symm, ?_, m, hm, z, ?_⟩
    · rw [← e.sum_comp]
      simp [map_sum, rename_X]
    · rw [← hz, ← e.prod_comp]
      simp

theorem log_relations_of_A (hr : type_of% @ReaderPadicA.reading_log_relations) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal :=
  frozen_relations_of_fin fun p _ => log_relations_fin_of_A p hr

theorem log_relations_of_B (hr : type_of% @ReaderPadicB.reading_log_relations) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal :=
  frozen_relations_of_fin fun p _ => log_relations_fin_of_B p hr

theorem log_relations_of_C (hr : type_of% @ReaderPadicC.reading_log_relations) :
    type_of% @OAI.NumberTheory.Transcendence.PadicLogarithms.logarithmRelationIdeal :=
  frozen_relations_of_fin fun p _ => log_relations_fin_of_C p hr

end TargetO.PadicRel
