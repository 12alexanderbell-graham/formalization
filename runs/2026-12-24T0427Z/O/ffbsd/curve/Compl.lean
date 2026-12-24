import Mathlib

/-!
# The topological completion of a Dedekind domain's fraction field at a height-one prime maps into the algebraic
# adic completion (general tool, Mathlib only)

Run 2026-12-24T0427Z, O176 FunctionFieldBSD, piece P4-i (`../../../../2026-12-24T0227Z/O/ffbsd/ROUTE.md`).

Reader B's local field is Mathlib's `v.adicCompletion K` (the uniform completion of `K` for the `v`-adic valuation);
OpenAI's is `FractionRing (AdicCompletion 𝔪 O)` (the inverse limit `lim O/𝔪ⁿ`). At the pin Mathlib has no map between
the two. Here, for any Dedekind domain `R`, fraction field `K`, height-one prime `v`:

* `exists_approx`: every `a` in the valuation ring `Ov` of `v.adicCompletion K` is `vⁿ`-close to an element of `R`;
* `lev n : Ov →+* R ⧸ vⁿ` (the class of any approximant, `lev_spec`), compatible in `n`;
* `theta : Ov →+* AdicCompletion v.asIdeal R` (Mathlib's `AdicCompletion.liftRingHom`), `theta_coe` (`theta r = r`
  for `r : R`), `theta_injective`.
-/

open IsDedekindDomain HeightOneSpectrum WithZero

noncomputable section

namespace FFBSDCompl

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- The coercion of `r : R` into the completion, as an element of the valuation ring. -/
def ofR (r : R) : v.adicCompletionIntegers K :=
  ⟨algebraMap K (v.adicCompletion K) (algebraMap R K r), coe_algebraMap_mem R K v r⟩

lemma valued_algebraMap (k : K) : Valued.v (algebraMap K (v.adicCompletion K) k) = v.valuation K k :=
  valuedAdicCompletion_eq_valuation' v k

lemma valued_ofR (r : R) : Valued.v ((ofR (K := K) v r : v.adicCompletion K)) = v.intValuation r := by
  rw [ofR, valued_algebraMap, valuation_of_algebraMap]

/-- Approximation of a local integer by a global one. -/
theorem exists_approx (a : v.adicCompletion K) (ha : Valued.v a ≤ 1) (n : ℕ) :
    ∃ r : R, Valued.v (a - algebraMap K (v.adicCompletion K) (algebraMap R K r)) < exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  set t : v.adicCompletion K := algebraMap K (v.adicCompletion K) (π ^ n)
  have ht : Valued.v t = exp (-(n : ℤ)) := by
    rw [valued_algebraMap, map_pow, hπ, ← exp_nsmul]; simp
  let w : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hopen : IsOpen {y : v.adicCompletion K | w.restrict (y - a) < w.restrict t} :=
    (Valued.isOpen_ball (v.adicCompletion K) (w.restrict t)).preimage (continuous_id.sub continuous_const)
  have ht0 : t ≠ 0 := by
    intro h; rw [h, map_zero] at ht; exact exp_ne_zero ht.symm
  have hne : ({y : v.adicCompletion K | w.restrict (y - a) < w.restrict t}).Nonempty :=
    ⟨a, by
      simp only [Set.mem_ofPred_eq, sub_self, map_zero]
      exact (Valuation.pos_iff _).mpr ht0⟩
  obtain ⟨k, hk⟩ := (denseRange_algebraMap K v).exists_mem_open hopen hne
  have hk' : Valued.v (algebraMap K (v.adicCompletion K) k - a) < exp (-(n : ℤ)) := by
    rw [← ht]; exact (Valuation.isEquiv_restrict w).lt_iff_lt.mpr hk
  have hk1 : v.valuation K k ≤ 1 := by
    rw [← valued_algebraMap]
    calc Valued.v (algebraMap K (v.adicCompletion K) k)
        = Valued.v ((algebraMap K (v.adicCompletion K) k - a) + a) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (algebraMap K (v.adicCompletion K) k - a)) (Valued.v a) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (hk'.le.trans (exp_le_one_iff.mpr (by simp))) ha
  obtain ⟨r, hr⟩ := exists_valuation_sub_lt_of_integer v hk1 (Units.mk0 (exp (-(n : ℤ))) exp_ne_zero)
  refine ⟨r, ?_⟩
  have hr' : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r) -
      algebraMap K (v.adicCompletion K) k) < exp (-(n : ℤ)) := by
    rw [← map_sub, valued_algebraMap]; exact hr
  calc Valued.v (a - algebraMap K (v.adicCompletion K) (algebraMap R K r))
      = Valued.v (-(algebraMap K (v.adicCompletion K) k - a) - (algebraMap K (v.adicCompletion K) (algebraMap R K r) -
          algebraMap K (v.adicCompletion K) k)) := by congr 1; abel
    _ ≤ max (Valued.v (-(algebraMap K (v.adicCompletion K) k - a))) (Valued.v (algebraMap K (v.adicCompletion K)
          (algebraMap R K r) - algebraMap K (v.adicCompletion K) k)) := Valuation.map_sub _ _ _
    _ < exp (-(n : ℤ)) := by rw [Valuation.map_neg]; exact max_lt hk' hr'

/-- Two `vⁿ`-approximants of the same local integer agree modulo `vⁿ`. -/
lemma approx_unique {a : v.adicCompletion K} {n : ℕ} {r r' : R}
    (h : Valued.v (a - algebraMap K (v.adicCompletion K) (algebraMap R K r)) ≤ exp (-(n : ℤ)))
    (h' : Valued.v (a - algebraMap K (v.adicCompletion K) (algebraMap R K r')) ≤ exp (-(n : ℤ))) :
    Ideal.Quotient.mk (v.asIdeal ^ n) r = Ideal.Quotient.mk (v.asIdeal ^ n) r' := by
  have key : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r) -
        algebraMap K (v.adicCompletion K) (algebraMap R K r')) ≤ exp (-(n : ℤ)) := by
    calc Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r) -
          algebraMap K (v.adicCompletion K) (algebraMap R K r'))
        = Valued.v ((a - algebraMap K (v.adicCompletion K) (algebraMap R K r')) -
            (a - algebraMap K (v.adicCompletion K) (algebraMap R K r))) := by congr 1; abel
      _ ≤ max _ _ := Valuation.map_sub _ _ _
      _ ≤ exp (-(n : ℤ)) := max_le h' h
  rw [Ideal.Quotient.eq, ← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := K), ← valued_algebraMap]
  convert key using 2
  simp [map_sub]

/-- A chosen approximant. -/
def apx (n : ℕ) (a : v.adicCompletionIntegers K) : R := (exists_approx v (a : v.adicCompletion K) a.2 n).choose

lemma apx_spec (n : ℕ) (a : v.adicCompletionIntegers K) :
    Valued.v ((a : v.adicCompletion K) - algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a)))
      ≤ exp (-(n : ℤ)) :=
  (exists_approx v (a : v.adicCompletion K) a.2 n).choose_spec.le

/-- The level-`n` map: the class of an approximant. -/
def levFun (n : ℕ) (a : v.adicCompletionIntegers K) : R ⧸ v.asIdeal ^ n :=
  Ideal.Quotient.mk _ (apx v n a)

lemma levFun_spec {n : ℕ} {a : v.adicCompletionIntegers K} {r : R}
    (h : Valued.v ((a : v.adicCompletion K) - algebraMap K (v.adicCompletion K) (algebraMap R K r))
      ≤ exp (-(n : ℤ))) : levFun v n a = Ideal.Quotient.mk _ r :=
  approx_unique v (apx_spec v n a) h

lemma le_one_int (a : v.adicCompletionIntegers K) : Valued.v (a : v.adicCompletion K) ≤ 1 := a.2

lemma le_one_R (r : R) : Valued.v (algebraMap K (v.adicCompletion K) (algebraMap R K r)) ≤ 1 := by
  rw [valued_algebraMap]; exact valuation_le_one v r

/-- The level-`n` ring map `Ov →+* R ⧸ vⁿ`. -/
def lev (n : ℕ) : v.adicCompletionIntegers K →+* R ⧸ v.asIdeal ^ n where
  toFun := levFun v n
  map_one' := by
    rw [levFun_spec v (r := 1)]
    · rfl
    · simp
  map_mul' a b := by
    rw [levFun_spec v (r := apx v n a * apx v n b), map_mul]; rfl
    set A : v.adicCompletion K := (a : v.adicCompletion K)
    set B : v.adicCompletion K := (b : v.adicCompletion K)
    set ra := algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a))
    set rb := algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n b))
    have e : ((a * b : v.adicCompletionIntegers K) : v.adicCompletion K) -
        algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a * apx v n b)) =
        A * (B - rb) + (A - ra) * rb := by
      rw [show ((a * b : v.adicCompletionIntegers K) : v.adicCompletion K) = A * B from rfl, map_mul, map_mul]
      ring
    rw [e]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      exact (mul_le_mul' (le_one_int v a) (apx_spec v n b)).trans (by rw [one_mul])
    · rw [Valuation.map_mul]
      exact (mul_le_mul' (apx_spec v n a) (le_one_R v _)).trans (by rw [mul_one])
  map_zero' := by
    rw [levFun_spec v (r := 0)]
    · rfl
    · simp
  map_add' a b := by
    rw [levFun_spec v (r := apx v n a + apx v n b), map_add]; rfl
    have e : ((a + b : v.adicCompletionIntegers K) : v.adicCompletion K) -
        algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a + apx v n b)) =
        ((a : v.adicCompletion K) - algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a))) +
        ((b : v.adicCompletion K) - algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n b))) := by
      rw [show ((a + b : v.adicCompletionIntegers K) : v.adicCompletion K) = (a : v.adicCompletion K) + b from rfl,
        map_add, map_add]
      ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (apx_spec v n a) (apx_spec v n b))

lemma lev_apply (n : ℕ) (a : v.adicCompletionIntegers K) : lev v n a = Ideal.Quotient.mk _ (apx v n a) := rfl

lemma lev_compat {m n : ℕ} (hle : m ≤ n) :
    (Ideal.Quotient.factorPow v.asIdeal hle).comp (lev (K := K) v n) = lev v m := by
  ext a
  rw [RingHom.comp_apply, lev_apply, Ideal.Quotient.factor_mk]
  symm
  apply levFun_spec
  exact (apx_spec v n a).trans (exp_le_exp.mpr (by omega))

/-- **The comparison map** `Ov →+* lim R/vⁿ`. -/
def theta : v.adicCompletionIntegers K →+* AdicCompletion v.asIdeal R :=
  AdicCompletion.liftRingHom v.asIdeal (lev v) (fun hle => lev_compat v hle)

theorem theta_ofR (r : R) : theta (K := K) v (ofR v r) = algebraMap R (AdicCompletion v.asIdeal R) r := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [theta, AdicCompletion.evalₐ_liftRingHom]
  have : algebraMap R (AdicCompletion v.asIdeal R) r = AdicCompletion.of v.asIdeal R r := rfl
  rw [this, AdicCompletion.evalₐ_of]
  apply levFun_spec
  simp [ofR]

theorem theta_injective : Function.Injective (theta (K := K) v) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hn : ∀ n : ℕ, Valued.v (a : v.adicCompletion K) ≤ exp (-(n : ℤ)) := by
    intro n
    have h0 : lev v n a = 0 := by
      have := congrArg (AdicCompletion.evalₐ v.asIdeal n) ha
      rwa [theta, AdicCompletion.evalₐ_liftRingHom, map_zero] at this
    rw [lev_apply, Ideal.Quotient.eq_zero_iff_mem, ← intValuation_le_pow_iff_mem,
      ← valuation_of_algebraMap (K := K), ← valued_algebraMap] at h0
    calc Valued.v (a : v.adicCompletion K)
        = Valued.v (((a : v.adicCompletion K) - algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a))) +
            algebraMap K (v.adicCompletion K) (algebraMap R K (apx v n a))) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ exp (-(n : ℤ)) := max_le (apx_spec v n a) h0
  by_contra hne
  have hv0 : Valued.v (a : v.adicCompletion K) ≠ 0 := by
    rw [ne_eq, Valuation.zero_iff]; exact fun h => hne (Subtype.ext h)
  set z := log (Valued.v (a : v.adicCompletion K)) with hz
  have := hn (z.natAbs + 1)
  rw [← exp_log hv0, ← hz, exp_le_exp] at this
  omega

end FFBSDCompl
