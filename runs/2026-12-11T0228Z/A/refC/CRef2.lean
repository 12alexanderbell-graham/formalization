import Readings.Lat2C

/-! Referee check (run 2026-12-11T0228Z, paper 2 = "Approximate search SVP reduces to SIS and SIVP…").

Reader C's `ClassAlg In I O Out` is a structure with two *free* fields, `run : (I → PMF O) → In → PMF Out`
and `time : In → ℕ`, and nothing ties them together (the reader flags this itself: "the `run` field is
unconstrained … the only constraints are the `time` polynomial bounds, which are fields chosen by the
algorithm and are NOT tied to the semantics of `run`"). So a "classical randomized algorithm with oracle
access" in this reading is an arbitrary (noncomputable) function from inputs to distributions, together
with an unrelated hand-written step count.

Below, reader C's Theorem A(b) (`ReaderLat2C.reading_thm_A_b`) is proved outright with such an object:
`run` ignores the SIS oracle entirely and returns, by classical choice, a lattice vector that is within
the required factor of the optimum; `time` is the constant `0`, so the polynomial bound is met by `p = 0`.
No property of SIS, of the oracle's success probability `δ`, of `q ≥ Cβ√(n log n)`, or even of
nonsingularity of the input basis is used. The only mathematical content needed is that an approximately
optimal lattice vector *exists* when the approximation factor exceeds `1`, which holds because
`γ = C·β·√(n log(nmβ²/δ)) ≥ √2 > 1` under the reading's own hypotheses, and because a rational basis
generates a subset of `(1/d)ℤ^n` (`grid`), which gives the attainment needed in the degenerate case
`dist(t, L) = 0`.

Standard axioms only; nothing from `ReaderLat2C` is used except its definitions. -/

namespace RefC2

open ReaderLat2C
open scoped Classical

noncomputable section

/-! ## 1. A rational basis generates a subset of `(1/d)ℤ^n` -/

/-- A common denominator for the entries of a rational matrix. -/
def denomM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) : ℕ := ∏ i, ∏ j, (B i j).den

lemma denomM_pos {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) : 0 < denomM B :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (B i j).pos

lemma den_dvd_denomM {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) (i j : Fin N) :
    (B i j).den ∣ denomM B :=
  dvd_trans (Finset.dvd_prod_of_mem (fun j => (B i j).den) (Finset.mem_univ j))
    (Finset.dvd_prod_of_mem (fun i => ∏ j, (B i j).den) (Finset.mem_univ i))

lemma exists_num_div {d : ℕ} (hd : 0 < d) (q : ℚ) (h : q.den ∣ d) :
    ∃ k : ℤ, (q : ℝ) = (k : ℝ) / (d : ℝ) := by
  obtain ⟨c, hc⟩ := h
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp [hc] at hd
  refine ⟨q.num * c, ?_⟩
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  rw [Rat.cast_def, hc]
  push_cast
  rw [mul_div_mul_right _ _ hcR]

/-- The `ℤ`-submodule `(1/d)·ℤ^N` of `ℝ^N`. -/
def grid (N d : ℕ) : Submodule ℤ (Vec N) where
  carrier := {x : Vec N | ∀ i, ∃ k : ℤ, x i = (k : ℝ) / (d : ℝ)}
  add_mem' := by
    intro x y hx hy i
    obtain ⟨k, hk⟩ := hx i
    obtain ⟨l, hl⟩ := hy i
    refine ⟨k + l, ?_⟩
    simp only [Pi.add_apply, hk, hl]
    push_cast
    ring
  zero_mem' := by
    intro i
    exact ⟨0, by simp⟩
  smul_mem' := by
    intro c x hx i
    obtain ⟨k, hk⟩ := hx i
    refine ⟨c * k, ?_⟩
    simp only [Pi.smul_apply, hk, zsmul_eq_mul]
    push_cast
    ring

lemma mem_grid {N d : ℕ} {x : Vec N} :
    x ∈ grid N d ↔ ∀ i, ∃ k : ℤ, x i = (k : ℝ) / (d : ℝ) := Iff.rfl

lemma latOf_le_grid {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) :
    latOf B ≤ grid N (denomM B) := by
  rw [latOf, Submodule.span_le]
  rintro x ⟨i, rfl⟩
  intro j
  obtain ⟨k, hk⟩ := exists_num_div (denomM_pos B) (B j i) (den_dvd_denomM B j i)
  refine ⟨k, ?_⟩
  show ((ofRat B).mulVec (Pi.single i (1 : ℝ))) j = (k : ℝ) / (denomM B : ℝ)
  rw [← hk]
  simp [ofRat]

/-! ## 2. Elementary facts about `eucl` -/

lemma eucl_nonneg {N : ℕ} (x : Vec N) : 0 ≤ eucl x := Real.sqrt_nonneg _

lemma abs_le_eucl {N : ℕ} (x : Vec N) (i : Fin N) : |x i| ≤ eucl x := by
  rw [eucl, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

/-- A nonzero vector of a rational lattice has a coordinate of absolute value at least `1/d`. -/
lemma exists_coord_ge {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) {x : Vec N} (hx : x ∈ latOf B)
    (hx0 : x ≠ 0) : ∃ i, 1 / (denomM B : ℝ) ≤ |x i| := by
  have hg := latOf_le_grid B hx
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hx0 (funext h)
  obtain ⟨k, hk⟩ := (mem_grid.1 hg) i
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [hk] at hi
    simp at hi
  have hdR : (0 : ℝ) < (denomM B : ℝ) := by
    exact_mod_cast denomM_pos B
  have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hk0
  refine ⟨i, ?_⟩
  rw [hk, abs_div, abs_of_pos hdR]
  gcongr

/-! ## 3. An approximately optimal lattice vector exists when the factor exceeds `1` -/

lemma exists_cvp {N : ℕ} (B : Matrix (Fin N) (Fin N) ℚ) (t : Fin N → ℚ) {γ : ℝ} (hγ : 1 < γ) :
    ∃ v : Vec N, IsCVPSol γ (latOf B) (fun i => (t i : ℝ)) v := by
  set T : Vec N := fun i => (t i : ℝ) with hT
  set S : Set ℝ := {r : ℝ | ∃ z ∈ latOf B, r = eucl (z - T)} with hS
  have hne : S.Nonempty := ⟨eucl (0 - T), 0, Submodule.zero_mem _, rfl⟩
  have hlb : ∀ r ∈ S, (0 : ℝ) ≤ r := by
    rintro r ⟨z, _, rfl⟩
    exact eucl_nonneg _
  have hbdd : BddBelow S := ⟨0, hlb⟩
  have hI0 : 0 ≤ sInf S := le_csInf hne hlb
  rcases eq_or_lt_of_le hI0 with hI | hI
  · -- degenerate case: the infimum is `0`, and it is attained (the lattice is `1/d`-separated)
    have hd : (0 : ℝ) < (denomM B : ℝ) := by exact_mod_cast denomM_pos B
    have hhalf : (0 : ℝ) < 1 / (2 * (denomM B : ℝ)) := by positivity
    obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt hne (by rw [← hI]; exact hhalf)
    obtain ⟨z, hz, rfl⟩ := hrS
    refine ⟨z, hz, ?_⟩
    have hzero : eucl (z - T) = 0 := by
      by_contra hne0
      have hpos : 0 < eucl (z - T) := lt_of_le_of_ne (eucl_nonneg _) (Ne.symm hne0)
      obtain ⟨r', hr'S, hr'⟩ := exists_lt_of_csInf_lt hne (by rw [← hI]; exact hpos)
      obtain ⟨z', hz', rfl⟩ := hr'S
      have hzz : z - z' ≠ 0 := by
        intro h
        have : z = z' := by
          have := sub_eq_zero.1 h
          exact this
        rw [this] at hr'
        exact absurd hr' (lt_irrefl _)
      obtain ⟨i, hi⟩ := exists_coord_ge B (sub_mem hz hz') hzz
      have e1 : |(z - T) i| ≤ eucl (z - T) := abs_le_eucl _ i
      have e2 : |(z' - T) i| ≤ eucl (z' - T) := abs_le_eucl _ i
      have e3 : |(z - z') i| ≤ |(z - T) i| + |(z' - T) i| := by
        have hrw : (z - z') i = (z - T) i + -((z' - T) i) := by
          simp only [Pi.sub_apply]
          ring
        calc |(z - z') i| = |(z - T) i + -((z' - T) i)| := by rw [hrw]
          _ ≤ |(z - T) i| + |-((z' - T) i)| := abs_add_le _ _
          _ = |(z - T) i| + |(z' - T) i| := by rw [abs_neg]
      have hlt : eucl (z' - T) < 1 / (2 * (denomM B : ℝ)) := lt_trans hr' hr
      have : 1 / (denomM B : ℝ) < 1 / (denomM B : ℝ) := by
        calc 1 / (denomM B : ℝ) ≤ |(z - z') i| := hi
          _ ≤ |(z - T) i| + |(z' - T) i| := e3
          _ ≤ eucl (z - T) + eucl (z' - T) := add_le_add e1 e2
          _ < 1 / (2 * (denomM B : ℝ)) + 1 / (2 * (denomM B : ℝ)) := add_lt_add hr hlt
          _ = 1 / (denomM B : ℝ) := by field_simp; ring
      exact absurd this (lt_irrefl _)
    rw [hzero, ← hI]
    simp
  · -- main case: the infimum is positive, so some lattice vector beats `γ · inf`
    have hgt : sInf S < γ * sInf S := by nlinarith
    obtain ⟨r, hrS, hr⟩ := exists_lt_of_csInf_lt hne hgt
    obtain ⟨z, hz, rfl⟩ := hrS
    exact ⟨z, hz, le_of_lt hr⟩

/-! ## 4. The "algorithm": classical choice for `run`, a hand-written `0` for `time` -/

/-- The output: an approximately optimal lattice vector, picked by classical choice; junk if none. -/
def cvpWit {N : ℕ} (γ : ℝ) (B : Matrix (Fin N) (Fin N) ℚ) (t : Fin N → ℚ) : Vec N :=
  if h : ∃ v : Vec N, IsCVPSol γ (latOf B) (fun i => (t i : ℝ)) v then h.choose else 0

lemma cvpWit_spec {N : ℕ} {γ : ℝ} (hγ : 1 < γ) (B : Matrix (Fin N) (Fin N) ℚ) (t : Fin N → ℚ) :
    IsCVPSol γ (latOf B) (fun i => (t i : ℝ)) (cvpWit γ B t) := by
  have h : ∃ v : Vec N, IsCVPSol γ (latOf B) (fun i => (t i : ℝ)) v := exists_cvp B t hγ
  rw [cvpWit, dif_pos h]
  exact h.choose_spec

/-- Theorem A(b)'s approximation factor with `C = 1`. -/
def gamAb (n m : ℕ) (β2 : ℤ) (δ : ℚ) : ℝ :=
  1 * betaOf β2 * Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) * (m : ℝ) * (β2 : ℝ) / (δ : ℝ)))

lemma one_lt_gamAb {n m : ℕ} {β2 : ℤ} {δ : ℚ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hβ : 1 ≤ β2)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : 1 < gamAb n m β2 δ := by
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hβR : (1 : ℝ) ≤ (β2 : ℝ) := by exact_mod_cast hβ
  have hδR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ0
  have hδR1 : (δ : ℝ) ≤ 1 := by exact_mod_cast hδ1
  have hb : (1 : ℝ) ≤ betaOf β2 := by
    rw [betaOf, show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hβR
  have harg : (2 : ℝ) ≤ (n : ℝ) * (m : ℝ) * (β2 : ℝ) / (δ : ℝ) := by
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnm : (2 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hmR hn0]
    have hnm0 : (0 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by linarith
    have hprod : (2 : ℝ) ≤ (n : ℝ) * (m : ℝ) * (β2 : ℝ) := by
      nlinarith [mul_le_mul_of_nonneg_left hβR hnm0]
    rw [le_div_iff₀ hδR]
    linarith
  have hlog : (1 : ℝ) ≤ Real.logb 2 ((n : ℝ) * (m : ℝ) * (β2 : ℝ) / (δ : ℝ)) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
    exact Real.log_le_log (by norm_num) harg
  have h2 : (2 : ℝ) ≤ (n : ℝ) * Real.logb 2 ((n : ℝ) * (m : ℝ) * (β2 : ℝ) / (δ : ℝ)) := by
    nlinarith
  have hs : Real.sqrt 2 ≤ Real.sqrt ((n : ℝ) * Real.logb 2 ((n : ℝ) * (m : ℝ) * (β2 : ℝ) / (δ : ℝ))) :=
    Real.sqrt_le_sqrt h2
  have h1s : (1 : ℝ) < Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [gamAb]
  nlinarith

/-- The witness: on every input, "output the answer, in zero steps". The SIS oracle is ignored. -/
def algAb (n m q : ℕ) (β2 : ℤ) (δ : ℚ) :
    ClassAlg (Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ × (Fin (n - 1) → ℚ)) (SISInst n m q)
      (Fin m → ℤ) (Fin (n - 1) → ℝ) where
  run := fun _ x => PMF.pure (cvpWit (gamAb n m β2 δ) x.1 x.2)
  time := fun _ => 0

/-! ## 5. Probability bookkeeping -/

lemma probOf_pure_eq_one {α : Type} (a : α) (E : α → Prop) (h : E a) :
    probOf (PMF.pure a) E = 1 := by
  rw [probOf]
  refine Eq.trans (tsum_eq_single a ?_) ?_
  · intro b hb
    simp [PMF.pure_apply, hb]
  · simp [h, PMF.pure_apply]

lemma atLeast_of_one (n : ℕ) : AtLeastOneMinusTwoPow n 1 := by
  rw [AtLeastOneMinusTwoPow]
  exact tsub_le_self

/-! ## 6. Reader C's Theorem A(b), proved outright -/

theorem readerC2_thm_A_b_vacuous :
    ∃ (C : ℝ) (p : Polynomial ℕ) (A : (n m q : ℕ) → (β2 : ℤ) → (δ : ℚ) →
        ClassAlg (Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ × (Fin (n - 1) → ℚ)) (SISInst n m q)
          (Fin m → ℤ) (Fin (n - 1) → ℝ)),
      0 < C ∧
      ∀ (n m q : ℕ) (β2 : ℤ) (δ : ℚ), 2 ≤ n → 1 ≤ m → 2 ≤ q → 1 ≤ β2 → 0 < δ → δ ≤ 1 →
        (q : ℝ) ≥ C * betaOf β2 * Real.sqrt (n * Real.logb 2 n) →
        (∀ x : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ × (Fin (n - 1) → ℚ),
          (A n m q β2 δ).time x ≤
            p.eval (bitLenMat x.1 + (∑ i, bitLenQ (x.2 i)) + m + ⌈(1 / δ : ℚ)⌉₊ + β2.natAbs)) ∧
        ∀ (Or : SISInst n m q → PMF (Fin m → ℤ)), SISOracleOK n m q (betaOf β2) (ENNReal.ofReal (δ : ℝ)) Or →
          ∀ (B₀ : Matrix (Fin (n - 1)) (Fin (n - 1)) ℚ) (t : Fin (n - 1) → ℚ), IsNonsingular B₀ →
            AtLeastOneMinusTwoPow n
              (probOf ((A n m q β2 δ).run Or (B₀, t)) fun v =>
                IsCVPSol (C * betaOf β2 * Real.sqrt (n * Real.logb 2 (n * m * (β2 : ℝ) / (δ : ℝ))))
                  (latOf B₀) (fun i => (t i : ℝ)) v) := by
  refine ⟨1, 0, algAb, by norm_num, ?_⟩
  intro n m q β2 δ hn hm hq hβ hδ0 hδ1 _
  refine ⟨fun x => by simp [algAb], ?_⟩
  intro Or _ B₀ t _
  have key : IsCVPSol (gamAb n m β2 δ) (latOf B₀) (fun i => (t i : ℝ))
      (cvpWit (gamAb n m β2 δ) B₀ t) :=
    cvpWit_spec (one_lt_gamAb hn hm hβ hδ0 hδ1) B₀ t
  have hrun : ((algAb n m q β2 δ).run Or (B₀, t)) = PMF.pure (cvpWit (gamAb n m β2 δ) B₀ t) := rfl
  have h1 : probOf ((algAb n m q β2 δ).run Or (B₀, t))
      (fun v => IsCVPSol (gamAb n m β2 δ) (latOf B₀) (fun i => (t i : ℝ)) v) = 1 := by
    rw [hrun]
    exact probOf_pure_eq_one _ _ key
  have h2 := atLeast_of_one n
  rw [← h1] at h2
  exact h2

/-- The reading itself, closed by the vacuous witness. -/
theorem readerC2_proved : type_of% @ReaderLat2C.reading_thm_A_b := readerC2_thm_A_b_vacuous

end

end RefC2

#print axioms RefC2.readerC2_proved
