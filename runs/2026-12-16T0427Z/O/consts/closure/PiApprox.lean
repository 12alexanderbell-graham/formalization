import Mathlib
import Readings.ConstA
import Readings.ConstB
import Readings.ConstC
import ComparatorChallenges.PiPolynomialApproximation

/-!
Closures for the claims `reading_pi_polynomial` and `reading_pi_simultaneous` of readers A, B, C
against OpenAI's frozen statements
`OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and
`.simultaneous_approximation`.
-/

namespace TargetO.PiApprox

open Filter Polynomial

/-! ## Auxiliary lemmas -/

/-- `supNorm` of an integer polynomial is `≤ H` iff every coefficient has absolute value `≤ H`. -/
lemma supNorm_le_iff (P : ℤ[X]) (H : ℝ) :
    P.supNorm ≤ H ↔ ∀ i, |((P.coeff i : ℤ) : ℝ)| ≤ H := by
  constructor
  · intro h i
    have := P.le_supNorm i
    rw [Int.norm_eq_abs] at this
    exact this.trans h
  · intro h
    obtain ⟨i, hi⟩ := P.exists_eq_supNorm
    rw [hi, Int.norm_eq_abs]
    exact h i

lemma abs_le_floor_iff (c : ℤ) (H : ℝ) (hH : 0 ≤ H) :
    |(c : ℝ)| ≤ H ↔ |c| ≤ (⌊H⌋₊ : ℤ) := by
  have e : |(c : ℝ)| = ((c.natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [e, ← Nat.le_floor_iff hH, Int.abs_eq_natAbs]
  exact Nat.cast_le.symm

lemma supNorm_le_natCast_iff (P : ℤ[X]) (N : ℕ) :
    P.supNorm ≤ (N : ℝ) ↔ ∀ i, |P.coeff i| ≤ (N : ℤ) := by
  rw [supNorm_le_iff]
  have := fun i => abs_le_floor_iff (P.coeff i) (N : ℝ) (Nat.cast_nonneg N)
  simp only [Nat.floor_natCast] at this
  simp only [this]

lemma height_le_iff (P : ℤ[X]) (H : ℝ) (hH : 0 ≤ H) :
    ((ReaderConstB.height P : ℕ) : ℝ) ≤ H ↔ ∀ i, |((P.coeff i : ℤ) : ℝ)| ≤ H := by
  rw [← Nat.le_floor_iff hH]
  unfold ReaderConstB.height
  rw [Finset.sup_le_iff]
  simp only [abs_le_floor_iff _ _ hH]
  constructor
  · intro h i
    by_cases hi : i ∈ P.support
    · have := h i hi
      rw [Int.abs_eq_natAbs]
      exact_mod_cast this
    · rw [Polynomial.notMem_support_iff.1 hi]
      simp
  · intro h i _
    have := h i
    rw [Int.abs_eq_natAbs] at this
    exact_mod_cast this

lemma one_supNorm_le (H : ℝ) (hH : 1 ≤ H) : (1 : ℤ[X]).supNorm ≤ H := by
  rw [supNorm_le_iff]
  intro i
  rw [Polynomial.coeff_one]
  split_ifs <;> simp <;> linarith

/-- A coordinate distance to the nearest integer is at most the sup norm of any integer
approximation error vector. -/
lemma coord_le_norm {d : ℕ} (x : ℕ → ℝ) (p : Fin d → ℤ) (j : ℕ) (hj : j ∈ Finset.Icc 1 d) :
    |x j - round (x j)| ≤ ‖fun i : Fin d => x (i.val + 1) - (p i : ℝ)‖ := by
  obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.1 hj
  have hi : j - 1 < d := by omega
  have h2 := norm_le_pi_norm (fun i : Fin d => x (i.val + 1) - (p i : ℝ)) ⟨j - 1, hi⟩
  simp only [Real.norm_eq_abs, Nat.sub_add_cancel hj1] at h2
  exact (round_le _ _).trans h2

/-- If every coordinate distance is `≤ L`, the rounding error vector has sup norm `≤ L`. -/
lemma norm_round_le {d : ℕ} (x : ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ j ∈ Finset.Icc 1 d, |x j - round (x j)| ≤ L) :
    ‖fun i : Fin d => x (i.val + 1) - ((round (x (i.val + 1)) : ℤ) : ℝ)‖ ≤ L := by
  rw [pi_norm_le_iff_of_nonneg hL]
  intro i
  rw [Real.norm_eq_abs]
  exact h (i.val + 1) (Finset.mem_Icc.2 ⟨by omega, by have := i.isLt; omega⟩)

/-- If the rounding error vector has sup norm `≥ L > 0`, some coordinate distance is `≥ L`. -/
lemma exists_coord_ge {d : ℕ} (x : ℕ → ℝ) (L : ℝ) (hL : 0 < L)
    (h : L ≤ ‖fun i : Fin d => x (i.val + 1) - ((round (x (i.val + 1)) : ℤ) : ℝ)‖) :
    ∃ j ∈ Finset.Icc 1 d, L ≤ |x j - round (x j)| := by
  by_contra hcon
  simp only [not_exists, not_and, not_le] at hcon
  have : ‖fun i : Fin d => x (i.val + 1) - ((round (x (i.val + 1)) : ℤ) : ℝ)‖ < L := by
    rw [pi_norm_lt_iff hL]
    intro i
    rw [Real.norm_eq_abs]
    exact hcon (i.val + 1) (Finset.mem_Icc.2 ⟨by omega, by have := i.isLt; omega⟩)
  linarith

lemma iSup_le_norm {d : ℕ} (hd : 1 ≤ d) (x : ℕ → ℝ) (p : Fin d → ℤ) :
    (⨆ k : Fin d, |x (k.val + 1) - round (x (k.val + 1))|) ≤
      ‖fun i : Fin d => x (i.val + 1) - (p i : ℝ)‖ := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  refine ciSup_le fun k => (round_le _ (p k)).trans ?_
  have := norm_le_pi_norm (fun i : Fin d => x (i.val + 1) - (p i : ℝ)) k
  rwa [Real.norm_eq_abs] at this

lemma norm_round_le_iSup {d : ℕ} (x : ℕ → ℝ) :
    ‖fun i : Fin d => x (i.val + 1) - ((round (x (i.val + 1)) : ℤ) : ℝ)‖ ≤
      ⨆ k : Fin d, |x (k.val + 1) - round (x (k.val + 1))| := by
  rw [pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  intro i
  rw [Real.norm_eq_abs]
  exact le_ciSup (f := fun k : Fin d => |x (k.val + 1) - round (x (k.val + 1))|)
    (Set.finite_range _).bddAbove i

lemma natCast_toNat (q : ℤ) (hq : 0 ≤ q) : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hq]

/-- Comparing `⌊H⌋₊ ^ (-c + ε/2)` with `H ^ (-c + ε)`. -/
lemma floor_rpow_le (c ε : ℝ) (_hc : 0 ≤ c) (hε : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, (⌊H⌋₊ : ℝ) ^ (-c + ε / 2) ≤ H ^ (-c + ε) := by
  have ht : Tendsto (fun H : ℝ => H ^ (ε / 2)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [ht.eventually_ge_atTop ((2 : ℝ) ^ c), eventually_ge_atTop (1 : ℝ)] with H h2 hH1
  have hH0 : 0 < H := by linarith
  have hN1 : (1 : ℝ) ≤ ⌊H⌋₊ := by
    have : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH1)
    exact_mod_cast this
  have hNH : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0.le
  have hHN : H / 2 ≤ ⌊H⌋₊ := by have := Nat.lt_floor_add_one H; linarith
  have hsplit : H ^ (-c + ε) = H ^ (-c + ε / 2) * H ^ (ε / 2) := by
    rw [← Real.rpow_add hH0]; congr 1; ring
  rcases le_or_gt 0 (-c + ε / 2) with ha | ha
  · calc (⌊H⌋₊ : ℝ) ^ (-c + ε / 2) ≤ H ^ (-c + ε / 2) := Real.rpow_le_rpow (by positivity) hNH ha
      _ ≤ H ^ (-c + ε) := Real.rpow_le_rpow_of_exponent_le hH1 (by linarith)
  · calc (⌊H⌋₊ : ℝ) ^ (-c + ε / 2) ≤ (H / 2) ^ (-c + ε / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hHN ha.le
      _ = H ^ (-c + ε / 2) * 2 ^ (-(-c + ε / 2)) := by
          rw [Real.div_rpow hH0.le (by norm_num), Real.rpow_neg (by norm_num), div_eq_mul_inv]
      _ ≤ H ^ (-c + ε / 2) * H ^ (ε / 2) := by
          gcongr
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans h2
      _ = H ^ (-c + ε) := hsplit.symm

/-! ## Polynomial approximation: frozen ⇒ readings -/

theorem poly_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation) :
    type_of% @ReaderConstA.reading_pi_polynomial := by
  intro d hd ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h d hd ε hε)] with N hN
  obtain ⟨h1, P, hP0, hPd, hPH, hPv⟩ := hN
  refine ⟨fun Q hQ => h1 Q hQ.1 hQ.2.1 ((supNorm_le_natCast_iff Q N).2 hQ.2.2),
    P, ⟨hP0, hPd, (supNorm_le_natCast_iff P N).1 hPH⟩, hPv⟩

theorem poly_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation) :
    type_of% @ReaderConstB.reading_pi_polynomial := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε, eventually_ge_atTop (1 : ℝ)] with H hH hH1
  obtain ⟨h1, P, hP0, hPd, hPH, hPv⟩ := hH
  have hmem : ∀ Q, Q ∈ ReaderConstB.polySet d H ↔
      Q ≠ 0 ∧ Q.natDegree ≤ d ∧ Q.supNorm ≤ H := by
    intro Q
    rw [ReaderConstB.polySet, Set.mem_ofPred_eq, height_le_iff Q H (by linarith), supNorm_le_iff]
  have hne : ((fun P : ℤ[X] => |aeval Real.pi P|) '' ReaderConstB.polySet d H).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ ((hmem 1).2 ⟨one_ne_zero, by simp, one_supNorm_le H hH1⟩)⟩
  have hbdd : BddBelow ((fun P : ℤ[X] => |aeval Real.pi P|) '' ReaderConstB.polySet d H) :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact abs_nonneg _⟩
  unfold ReaderConstB.minPoly
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨P, (hmem P).2 ⟨hP0, hPd, hPH⟩, rfl⟩).trans hPv⟩
  rintro _ ⟨Q, hQ, rfl⟩
  obtain ⟨a, b, c⟩ := (hmem Q).1 hQ
  exact h1 Q a b c

theorem poly_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation) :
    type_of% @ReaderConstC.reading_pi_polynomial := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε] with H hH
  obtain ⟨h1, P, hP0, hPd, hPH, hPv⟩ := hH
  exact ⟨fun Q hQ => h1 Q hQ.1 hQ.2.1 ((supNorm_le_iff Q H).2 hQ.2.2),
    P, ⟨hP0, hPd, (supNorm_le_iff P H).1 hPH⟩, hPv⟩

/-! ## Simultaneous approximation: frozen ⇒ readings -/

theorem sim_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation) :
    type_of% @ReaderConstA.reading_pi_simultaneous := by
  intro d hd ε hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (h d hd ε hε),
    eventually_ge_atTop 1] with N hN hN1
  obtain ⟨h1, q, p, hq1, hqH, hv⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  refine ⟨fun n hn1 hnN => ?_, q.toNat, by omega, ?_, ?_⟩
  · have := h1 (n : ℤ) (by exact_mod_cast hn1) (by exact_mod_cast hnN)
      (fun i => round ((n : ℝ) * Real.pi ^ (i.val + 1)))
    simp only [Int.cast_natCast] at this
    exact exists_coord_ge (fun k => (n : ℝ) * Real.pi ^ k) _ (Real.rpow_pos_of_pos hNpos _) this
  · have : ((q : ℝ)) ≤ ((N : ℤ) : ℝ) := by simpa using hqH
    have : q ≤ (N : ℤ) := by exact_mod_cast this
    omega
  · intro k hk
    show |((q.toNat : ℕ) : ℝ) * Real.pi ^ k - round (((q.toNat : ℕ) : ℝ) * Real.pi ^ k)| ≤ _
    rw [natCast_toNat q (by omega)]
    exact (coord_le_norm (fun k => (q : ℝ) * Real.pi ^ k) p k hk).trans hv

theorem sim_closes_B
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation) :
    type_of% @ReaderConstB.reading_pi_simultaneous := by
  intro d hd ε hε
  simp only [neg_div]
  filter_upwards [h d hd ε hε, eventually_ge_atTop (1 : ℝ)] with H hH hH1
  obtain ⟨h1, q, p, hq1, hqH, hv⟩ := hH
  have hne : (ReaderConstB.simErr d '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H}).Nonempty :=
    ⟨_, 1, ⟨le_rfl, by simpa using hH1⟩, rfl⟩
  have hbdd : BddBelow (ReaderConstB.simErr d '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H}) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact Real.iSup_nonneg fun _ => abs_nonneg _⟩
  have hcast := natCast_toNat q (by omega)
  unfold ReaderConstB.minSim
  refine ⟨le_csInf hne ?_, (csInf_le hbdd ⟨q.toNat, ⟨by omega, ?_⟩, rfl⟩).trans ?_⟩
  · rintro _ ⟨n, ⟨hn1, hnH⟩, rfl⟩
    have := h1 (n : ℤ) (by exact_mod_cast hn1) (by exact_mod_cast hnH)
      (fun i => round ((n : ℝ) * Real.pi ^ (i.val + 1)))
    simp only [Int.cast_natCast] at this
    exact this.trans (norm_round_le_iSup (fun k => (n : ℝ) * Real.pi ^ k))
  · rw [hcast]; exact hqH
  · unfold ReaderConstB.simErr ReaderConstB.distInt
    rw [hcast]
    exact (iSup_le_norm hd (fun k => (q : ℝ) * Real.pi ^ k) p).trans hv

theorem sim_closes_C
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation) :
    type_of% @ReaderConstC.reading_pi_simultaneous := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε, eventually_gt_atTop (0 : ℝ)] with H hH hH0
  obtain ⟨h1, q, p, hq1, hqH, hv⟩ := hH
  refine ⟨fun n hn1 hnH => ?_, q, hq1, hqH, fun j hj => ?_⟩
  · exact exists_coord_ge (fun k => (n : ℝ) * Real.pi ^ k) _ (Real.rpow_pos_of_pos hH0 _)
      (h1 n hn1 hnH (fun i => round ((n : ℝ) * Real.pi ^ (i.val + 1))))
  · exact (coord_le_norm (fun k => (q : ℝ) * Real.pi ^ k) p j hj).trans hv

/-! ## Converses: readings ⇒ frozen -/

theorem poly_converse_A
    (h : type_of% @ReaderConstA.reading_pi_polynomial) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation := by
  intro d hd ε hε
  filter_upwards [tendsto_nat_floor_atTop.eventually (h d hd ε hε),
    tendsto_nat_floor_atTop.eventually (h d hd (ε / 2) (by positivity)),
    eventually_ge_atTop (1 : ℝ), floor_rpow_le (d : ℝ) ε (Nat.cast_nonneg d) hε]
    with H hA1 hA2 hH1 hfl
  obtain ⟨l1, -⟩ := hA1
  obtain ⟨-, P, hP, hPv⟩ := hA2
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hNpos : (0 : ℝ) < ⌊H⌋₊ := by
    have : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH1)
    exact_mod_cast this
  have hNH : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
  have hiff : ∀ Q : ℤ[X], Q.supNorm ≤ H ↔ ReaderConstA.heightLE Q ⌊H⌋₊ := by
    intro Q
    rw [supNorm_le_iff]
    exact forall_congr' fun i => abs_le_floor_iff _ _ hH0
  refine ⟨fun Q hQ0 hQd hQH => ?_, P, hP.1, hP.2.1, (hiff P).2 hP.2.2, hPv.trans hfl⟩
  exact (Real.rpow_le_rpow_of_nonpos hNpos hNH
    (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)).trans
    (l1 Q ⟨hQ0, hQd, (hiff Q).1 hQH⟩)

theorem poly_converse_B
    (h : type_of% @ReaderConstB.reading_pi_polynomial) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε, h d hd (ε / 2) (by positivity), eventually_gt_atTop (1 : ℝ)]
    with H hB1 hB2 hH1
  obtain ⟨l2, -⟩ := hB1
  obtain ⟨-, u1⟩ := hB2
  have hmem : ∀ Q, Q ∈ ReaderConstB.polySet d H ↔
      Q ≠ 0 ∧ Q.natDegree ≤ d ∧ Q.supNorm ≤ H := by
    intro Q
    rw [ReaderConstB.polySet, Set.mem_ofPred_eq, height_le_iff Q H (by linarith), supNorm_le_iff]
  have hne : ((fun P : ℤ[X] => |aeval Real.pi P|) '' ReaderConstB.polySet d H).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ ((hmem 1).2 ⟨one_ne_zero, by simp, one_supNorm_le H hH1.le⟩)⟩
  have hbdd : BddBelow ((fun P : ℤ[X] => |aeval Real.pi P|) '' ReaderConstB.polySet d H) :=
    ⟨0, by rintro _ ⟨Q, _, rfl⟩; exact abs_nonneg _⟩
  unfold ReaderConstB.minPoly at l2 u1
  constructor
  · intro P hP0 hPd hPH
    exact l2.trans (csInf_le hbdd ⟨P, (hmem P).2 ⟨hP0, hPd, hPH⟩, rfl⟩)
  · have hlt := u1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hH1 (by linarith : -(d : ℝ) + ε / 2 < -(d : ℝ) + ε))
    obtain ⟨_, ⟨P, hP, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    obtain ⟨a, b, c⟩ := (hmem P).1 hP
    exact ⟨P, a, b, c, hlt'.le⟩

theorem poly_converse_C
    (h : type_of% @ReaderConstC.reading_pi_polynomial) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε] with H hH
  obtain ⟨h1, P, hP, hPv⟩ := hH
  exact ⟨fun Q hQ0 hQd hQH => h1 Q ⟨hQ0, hQd, (supNorm_le_iff Q H).1 hQH⟩,
    P, hP.1, hP.2.1, (supNorm_le_iff P H).2 hP.2.2, hPv⟩

theorem sim_converse_A
    (h : type_of% @ReaderConstA.reading_pi_simultaneous) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation := by
  intro d hd ε hε
  filter_upwards [tendsto_nat_floor_atTop.eventually (h d hd ε hε),
    tendsto_nat_floor_atTop.eventually (h d hd (ε / 2) (by positivity)),
    eventually_ge_atTop (1 : ℝ), floor_rpow_le (1 / (d : ℝ)) ε (by positivity) hε]
    with H hA1 hA2 hH1 hfl
  obtain ⟨l1, -⟩ := hA1
  obtain ⟨-, n, hn1, hnH, hn⟩ := hA2
  have hH0 : (0 : ℝ) ≤ H := by linarith
  have hNpos : (0 : ℝ) < ⌊H⌋₊ := by
    have : 1 ≤ ⌊H⌋₊ := Nat.le_floor (by simpa using hH1)
    exact_mod_cast this
  have hNH : (⌊H⌋₊ : ℝ) ≤ H := Nat.floor_le hH0
  refine ⟨fun q hq1 hqH p => ?_, (n : ℤ), fun i => round ((n : ℝ) * Real.pi ^ (i.val + 1)),
    by exact_mod_cast hn1, ?_, ?_⟩
  · have hcast := natCast_toNat q (by omega)
    have hqN : q.toNat ≤ ⌊H⌋₊ := Nat.le_floor (by rw [hcast]; exact hqH)
    obtain ⟨k, hk, hL⟩ := l1 q.toNat (by omega) hqN
    change _ ≤ |((q.toNat : ℕ) : ℝ) * Real.pi ^ k - round (((q.toNat : ℕ) : ℝ) * Real.pi ^ k)| at hL
    rw [hcast] at hL
    exact (Real.rpow_le_rpow_of_nonpos hNpos hNH
      (by have : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
          linarith)).trans (hL.trans (coord_le_norm (fun k => (q : ℝ) * Real.pi ^ k) p k hk))
  · rw [Int.cast_natCast]
    exact (Nat.cast_le.2 hnH).trans hNH
  · simp only [Int.cast_natCast]
    exact (norm_round_le (fun k => (n : ℝ) * Real.pi ^ k) _ (by positivity) hn).trans hfl

theorem sim_converse_B
    (h : type_of% @ReaderConstB.reading_pi_simultaneous) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation := by
  intro d hd ε hε
  have hB1 := h d hd ε hε
  have hB2 := h d hd (ε / 2) (by positivity)
  simp only [neg_div] at hB1 hB2
  filter_upwards [hB1, hB2, eventually_gt_atTop (1 : ℝ)] with H hB1 hB2 hH1
  obtain ⟨l2, -⟩ := hB1
  obtain ⟨-, u1⟩ := hB2
  have hne : (ReaderConstB.simErr d '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H}).Nonempty :=
    ⟨_, 1, ⟨le_rfl, by simpa using hH1.le⟩, rfl⟩
  have hbdd : BddBelow (ReaderConstB.simErr d '' {q : ℕ | 1 ≤ q ∧ (q : ℝ) ≤ H}) :=
    ⟨0, by rintro _ ⟨q, _, rfl⟩; exact Real.iSup_nonneg fun _ => abs_nonneg _⟩
  unfold ReaderConstB.minSim at l2 u1
  constructor
  · intro q hq1 hqH p
    have hcast := natCast_toNat q (by omega)
    refine l2.trans ((csInf_le hbdd ⟨q.toNat, ⟨by omega, by rw [hcast]; exact hqH⟩, rfl⟩).trans ?_)
    unfold ReaderConstB.simErr ReaderConstB.distInt
    rw [hcast]
    exact iSup_le_norm hd (fun k => (q : ℝ) * Real.pi ^ k) p
  · have hlt := u1.trans_lt (Real.rpow_lt_rpow_of_exponent_lt hH1
      (by linarith : -(1 / (d : ℝ)) + ε / 2 < -(1 / (d : ℝ)) + ε))
    obtain ⟨_, ⟨n, ⟨hn1, hnH⟩, rfl⟩, hlt'⟩ := exists_lt_of_csInf_lt hne hlt
    refine ⟨(n : ℤ), fun i => round ((n : ℝ) * Real.pi ^ (i.val + 1)),
      by exact_mod_cast hn1, by exact_mod_cast hnH, ?_⟩
    simp only [Int.cast_natCast]
    exact (norm_round_le_iSup (fun k => (n : ℝ) * Real.pi ^ k)).trans hlt'.le

theorem sim_converse_C
    (h : type_of% @ReaderConstC.reading_pi_simultaneous) :
    type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation := by
  intro d hd ε hε
  filter_upwards [h d hd ε hε, eventually_gt_atTop (0 : ℝ)] with H hH hH0
  obtain ⟨h1, q, hq1, hqH, hq⟩ := hH
  refine ⟨fun n hn1 hnH p => ?_, q, fun i => round ((q : ℝ) * Real.pi ^ (i.val + 1)), hq1, hqH,
    norm_round_le (fun k => (q : ℝ) * Real.pi ^ k) _ (Real.rpow_nonneg hH0.le _) hq⟩
  obtain ⟨j, hj, hL⟩ := h1 n hn1 hnH
  exact hL.trans (coord_le_norm (fun k => (n : ℝ) * Real.pi ^ k) p j hj)

end TargetO.PiApprox
