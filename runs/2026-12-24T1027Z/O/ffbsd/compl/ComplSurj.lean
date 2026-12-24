import Closure.FFBSDCompl

/-!
# Mathlib's `v`-adic completion's integers ARE the algebraic adic completion (general tool, Mathlib only)

Run 2026-12-24T1027Z, O176 FunctionFieldBSD, the field link under reader B's Galois data
(`../../../../2026-12-24T0827Z/O/ffbsd/ROUTE.md` step 1).

Run 0427Z built `FFBSDCompl.theta : v.adicCompletionIntegers K →+* AdicCompletion v.asIdeal R` (reader B's local
integers into OpenAI's) and proved it injective. Here, for any Dedekind domain `R` with fraction field `K` and any
height-one prime `v`:

* `cauchySeq_of_le`: a sequence of `v.adicCompletion K` with `v(u n - u m) ≤ exp(-m)` for `m ≤ n` is Cauchy;
* `le_of_tendsto`: its limit `a` satisfies `v(a - u n) ≤ exp(-n)`;
* **`theta_surjective`**: every element of `lim R/vⁿ` is `theta` of a local integer;
* **`thetaEquiv`**: `v.adicCompletionIntegers K ≃+* AdicCompletion v.asIdeal R`, equal to `theta` (`thetaEquiv_apply`).

So the two completions of a Dedekind domain at a height-one prime (the uniform completion of the valued field, which
Mathlib's `HeightOneSpectrum.adicCompletion` is, and the inverse limit, which `AdicCompletion` is) have isomorphic
rings of integers; at the pin Mathlib has neither the map nor the isomorphism.
-/

open IsDedekindDomain HeightOneSpectrum WithZero Filter Topology

noncomputable section

namespace FFBSDComplSurj

open FFBSDCompl

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K] [Algebra R K]
  [IsFractionRing R K] (v : HeightOneSpectrum R)

/-- Below every nonzero value of `ℤᵐ⁰` there is some `exp (-N)`. -/
lemma exists_exp_lt {c : ℤᵐ⁰} (hc : c ≠ 0) : ∃ N : ℕ, exp (-(N : ℤ)) < c := by
  refine ⟨(log c).natAbs + 1, ?_⟩
  calc exp (-(((log c).natAbs + 1 : ℕ) : ℤ)) < exp (log c) := exp_lt_exp.mpr (by omega)
    _ = c := exp_log hc

/-- A sequence whose consecutive tails are `vᵐ`-close is Cauchy. -/
theorem cauchySeq_of_le {u : ℕ → v.adicCompletion K}
    (h : ∀ m n : ℕ, m ≤ n → Valued.v (u n - u m) ≤ exp (-(m : ℤ))) : CauchySeq u := by
  rw [(Valued.hasBasis_uniformity (v.adicCompletion K) ℤᵐ⁰).cauchySeq_iff]
  intro γ _
  have hγ : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := by
    intro h0
    exact γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective (by simp at h0))
  obtain ⟨N, hN⟩ := exists_exp_lt hγ
  refine ⟨N, fun m hm n hn => ?_⟩
  show Valued.v.restrict (u n - u m) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  rcases le_total m n with hmn | hnm
  · exact (h m n hmn).trans_lt (lt_of_le_of_lt (exp_le_exp.mpr (by omega)) hN)
  · rw [← neg_sub, Valuation.map_neg]
    exact (h n m hnm).trans_lt (lt_of_le_of_lt (exp_le_exp.mpr (by omega)) hN)

/-- An element of the completion of valuation exactly `exp (-n)`. -/
lemma exists_val_eq (n : ℕ) : ∃ t : v.adicCompletion K, Valued.v t = exp (-(n : ℤ)) := by
  obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer K
  refine ⟨algebraMap K (v.adicCompletion K) (π ^ n), ?_⟩
  rw [valued_algebraMap, map_pow, hπ, ← exp_nsmul]; simp

/-- The limit keeps the bounds: `v(a - u n) ≤ exp(-n)`. -/
theorem le_of_tendsto {u : ℕ → v.adicCompletion K}
    (h : ∀ m n : ℕ, m ≤ n → Valued.v (u n - u m) ≤ exp (-(m : ℤ))) {a : v.adicCompletion K}
    (ha : Tendsto u atTop (𝓝 a)) (n : ℕ) : Valued.v (a - u n) ≤ exp (-(n : ℤ)) := by
  obtain ⟨t, ht⟩ := exists_val_eq (K := K) v n
  let w : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  have hopen : IsOpen {y : v.adicCompletion K | w.restrict (y - a) < w.restrict t} :=
    (Valued.isOpen_ball (v.adicCompletion K) (w.restrict t)).preimage (continuous_id.sub continuous_const)
  have ht0 : t ≠ 0 := by
    intro h0; rw [h0, map_zero] at ht; exact exp_ne_zero ht.symm
  have hmem : a ∈ {y : v.adicCompletion K | w.restrict (y - a) < w.restrict t} := by
    simp only [Set.mem_ofPred_eq, sub_self, map_zero]
    exact (Valuation.pos_iff _).mpr ht0
  obtain ⟨M, hM⟩ := (tendsto_atTop'.mp ha) _ (hopen.mem_nhds hmem)
  have hm := hM (max M n) (le_max_left _ _)
  simp only [Set.mem_ofPred_eq] at hm
  have hm' : Valued.v (u (max M n) - a) < exp (-(n : ℤ)) := by
    rw [← ht]; exact (Valuation.isEquiv_restrict w).lt_iff_lt.mpr hm
  calc Valued.v (a - u n)
      = Valued.v (-(u (max M n) - a) + (u (max M n) - u n)) := by congr 1; abel
    _ ≤ max (Valued.v (-(u (max M n) - a))) (Valued.v (u (max M n) - u n)) := Valuation.map_add _ _ _
    _ ≤ exp (-(n : ℤ)) := by
      rw [Valuation.map_neg]
      exact max_le hm'.le (h n (max M n) (le_max_right _ _))

/-- **`theta` is surjective**: every compatible system of residues mod `vⁿ` comes from a local integer. -/
theorem theta_surjective : Function.Surjective (theta (K := K) v) := by
  intro x
  obtain ⟨f, rfl⟩ := AdicCompletion.mk_surjective v.asIdeal R x
  let r : ℕ → R := f.val
  let u : ℕ → v.adicCompletion K := fun n => algebraMap K (v.adicCompletion K) (algebraMap R K (r n))
  have hu : ∀ m n : ℕ, m ≤ n → Valued.v (u n - u m) ≤ exp (-(m : ℤ)) := by
    intro m n hmn
    have hq := AdicCompletion.Ideal.mk_eq_mk v.asIdeal hmn f
    rw [Ideal.Quotient.eq, ← intValuation_le_pow_iff_mem, ← valuation_of_algebraMap (K := K),
      ← valued_algebraMap] at hq
    simpa [u, map_sub] using hq
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le v hu)
  have hb := le_of_tendsto v hu ha
  have hint : Valued.v a ≤ 1 := by
    calc Valued.v a = Valued.v ((a - u 0) + u 0) := by rw [sub_add_cancel]
      _ ≤ max (Valued.v (a - u 0)) (Valued.v (u 0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le ((hb 0).trans (by simp)) (le_one_R v (r 0))
  refine ⟨⟨a, hint⟩, ?_⟩
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [theta, AdicCompletion.evalₐ_liftRingHom, AdicCompletion.evalₐ_mk]
  exact levFun_spec v (hb n)

theorem theta_bijective : Function.Bijective (theta (K := K) v) :=
  ⟨theta_injective v, theta_surjective v⟩

/-- **The two completions agree on integers.** -/
def thetaEquiv : v.adicCompletionIntegers K ≃+* AdicCompletion v.asIdeal R :=
  RingEquiv.ofBijective (theta (K := K) v) (theta_bijective v)

theorem thetaEquiv_apply (a : v.adicCompletionIntegers K) : thetaEquiv v a = theta v a := rfl

end FFBSDComplSurj
