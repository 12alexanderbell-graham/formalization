import Mathlib
import Readings.borsukhigh
import ComparatorChallenges.BorsukNine
import Closure.BorsukLemmas

/-! # Target O, family O36: Corollary cor:higher-dimensions (every d ≥ 9) from the frozen nine-dimensional theorem
(run 2026-12-16T2227Z).

Frozen statement (taken by name, never retyped): `OAI.BorsukNine.main_theorem`. Its fourth conjunct
(`¬ HasTenSmallCover`) is the only hard input; everything else is the paper's own proof of the corollary
(conclusion.tex, proof of cor:higher-dimensions): `Y = phi '' projectorSet ⊆ ℝ⁹` (from `Closure.BorsukLemmas`)
is centred at `0 = phi (I/4)` with `‖y‖² = 3/4`; in `ℝ^(9+s)` we adjoin `s` points `w j = (0, e_j + c·𝟙)` with
`s c² + 2c = 1/4`, so `‖w j‖² = 5/4`, every new point is at distance `√2` from `Y × {0}` and from every other
new point. A cover by `10 + s` pieces of diameter `< √2` uses `s` distinct pieces for the new points, none of
which meets `Y × {0}`, leaving ten pieces for `Y`: `Y_no_cover`. -/

namespace TargetO.BorsukHigh

open OAI.BorsukNine Metric TargetO.BorsukLemmas

abbrev R (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ## Euclidean distances of concatenated vectors -/

lemma dist_sq_eq {ι : Type*} [Fintype ι] (x y : EuclideanSpace ℝ ι) : dist x y ^ 2 = ∑ i, (x i - y i) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Real.dist_eq, sq_abs]

lemma dist_append_sq {m n : ℕ} (a a' : Fin m → ℝ) (b b' : Fin n → ℝ) :
    dist (WithLp.toLp 2 (Fin.append a b) : R (m + n)) (WithLp.toLp 2 (Fin.append a' b')) ^ 2
      = ∑ i, (a i - a' i) ^ 2 + ∑ i, (b i - b' i) ^ 2 := by
  rw [dist_sq_eq, Fin.sum_univ_add]
  simp [Fin.append_left, Fin.append_right]

lemma dist_eq_of_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x + y)]

/-! ## The centre of `Y` -/

/-- `I/4` -/
noncomputable def quarter : Matrix4 := WithLp.toLp 2 (fun ij => if ij.1 = ij.2 then (1 / 4 : ℝ) else 0)

lemma quarter_mem : quarter ∈ traceOneSymmetric := by
  refine ⟨fun i j => ?_, ?_⟩
  · simp [quarter, eq_comm]
  · simp [quarter]

lemma phi_quarter : phi quarter = 0 := by
  ext i
  fin_cases i <;> simp [phi, quarter] <;> ring

lemma dist_quarter_sq {x : Matrix4} (hx : x ∈ projectorSet) : dist x quarter ^ 2 = 3 / 4 := by
  obtain ⟨u, hu, rfl⟩ := hx
  have h1 : ∑ i, u i ^ 2 = 1 := by
    have := congrArg (· ^ 2) hu
    simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, one_pow] at this
    rwa [Real.sq_sqrt (by positivity)] at this
  rw [dist_sq_eq]
  simp only [Fin.sum_univ_four] at h1
  simp [projector, quarter, Fintype.sum_prod_type, Fin.sum_univ_four]
  linear_combination (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 + u 3 ^ 2 + 1 / 2) * h1

section main

variable (F : type_of% @main_theorem)
include F

lemma Y_norm_sq {y : R 9} (hy : y ∈ phi '' projectorSet) : ∑ i, y i ^ 2 = 3 / 4 := by
  obtain ⟨x, hx, rfl⟩ := hy
  have h := phi_dist (F.2.1 hx) quarter_mem
  rw [phi_quarter] at h
  have h2 := dist_sq_eq (phi x) 0
  rw [h, dist_quarter_sq hx] at h2
  simpa using h2.symm

/-! ## The set in `ℝ^(9+s)` -/

variable {s : ℕ}

/-- `y ↦ (y, 0)` -/
noncomputable def emb (s : ℕ) (y : R 9) : R (9 + s) := WithLp.toLp 2 (Fin.append (fun i => y i) 0)

/-- the new points `(0, e_j + c·𝟙)` -/
noncomputable def w (s : ℕ) (c : ℝ) (j : Fin s) : R (9 + s) :=
  WithLp.toLp 2 (Fin.append 0 (fun i => (if i = j then 1 else 0) + c))

omit F in
lemma dist_emb (y y' : R 9) : dist (emb s y) (emb s y') = dist y y' := by
  refine dist_eq_of_sq dist_nonneg dist_nonneg ?_
  rw [emb, emb, dist_append_sq, dist_sq_eq]
  simp

omit F in
lemma isometry_emb : Isometry (emb s) := Isometry.of_dist_eq dist_emb

omit F in
lemma sum_new_sq (c : ℝ) (j : Fin s) :
    ∑ i : Fin s, (0 - ((if i = j then 1 else 0) + c)) ^ 2 = 1 + 2 * c + s * c ^ 2 := by
  have : ∀ i : Fin s, (0 - ((if i = j then (1 : ℝ) else 0) + c)) ^ 2
      = (if i = j then 1 + 2 * c else 0) + c ^ 2 := by
    intro i; split_ifs <;> ring
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma dist_emb_w {c : ℝ} (hc : s * c ^ 2 + 2 * c = 1 / 4) {y : R 9} (hy : y ∈ phi '' projectorSet)
    (j : Fin s) : dist (emb s y) (w s c j) = Real.sqrt 2 := by
  refine dist_eq_of_sq dist_nonneg (Real.sqrt_nonneg _) ?_
  rw [emb, w, dist_append_sq]
  simp only [Pi.zero_apply, sub_zero]
  rw [sum_new_sq, Real.sq_sqrt (by norm_num)]
  rw [Y_norm_sq F hy]
  linarith

omit F in
lemma dist_w_w (c : ℝ) {j j' : Fin s} (h : j ≠ j') : dist (w s c j) (w s c j') = Real.sqrt 2 := by
  refine dist_eq_of_sq dist_nonneg (Real.sqrt_nonneg _) ?_
  rw [w, w, dist_append_sq, Real.sq_sqrt (by norm_num)]
  simp only [Pi.zero_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, zero_add, add_sub_add_right_eq_sub]
  rw [Fintype.sum_eq_add j j' h]
  · simp [h, Ne.symm h]; norm_num
  · rintro x ⟨h1, h2⟩; simp [h1, h2]

/-- the set `Z = (Y × {0}) ∪ {(0, v_j)}` -/
noncomputable def Z (s : ℕ) (c : ℝ) : Set (R (9 + s)) :=
  emb s '' (phi '' projectorSet) ∪ Set.range (w s c)

lemma Z_compact (c : ℝ) : IsCompact (Z s c) := by
  refine IsCompact.union ?_ (Set.finite_range _).isCompact
  refine IsCompact.image ?_ isometry_emb.continuous
  refine F.1.image_of_continuousOn (LipschitzOnWith.continuousOn (K := 1) ?_)
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [phi_dist_P F hx hy]; simp

lemma Z_ediam {c : ℝ} (hc : s * c ^ 2 + 2 * c = 1 / 4) :
    ediam (Z s c) = ENNReal.ofReal (Real.sqrt 2) := by
  apply le_antisymm
  · refine ediam_le ?_
    have hY : ∀ y ∈ phi '' projectorSet, ∀ y' ∈ phi '' projectorSet, dist y y' ≤ Real.sqrt 2 := by
      intro y hy y' hy'
      rw [← Y_diam F]; exact dist_le_diam_of_mem (Y_bounded F) hy hy'
    rintro x (⟨y, hy, rfl⟩ | ⟨j, rfl⟩) x' (⟨y', hy', rfl⟩ | ⟨j', rfl⟩) <;> rw [edist_dist] <;>
      refine ENNReal.ofReal_le_ofReal ?_
    · rw [dist_emb]; exact hY y hy y' hy'
    · rw [dist_emb_w F hc hy]
    · rw [dist_comm, dist_emb_w F hc hy']
    · by_cases h : j = j'
      · subst h; simp
      · rw [dist_w_w c h]
  · calc ENNReal.ofReal (Real.sqrt 2) = ediam (emb s '' (phi '' projectorSet)) := by
          rw [isometry_emb.ediam_image, Y_ediam F]
      _ ≤ ediam (Z s c) := ediam_mono Set.subset_union_left

omit F in
lemma not_both {α : Type*} [PseudoMetricSpace α] {U : Set α} (hU : ediam U < ENNReal.ofReal (Real.sqrt 2))
    {x y : α} (hx : x ∈ U) (hy : y ∈ U) (hxy : dist x y = Real.sqrt 2) : False := by
  have := edist_le_ediam_of_mem hx hy
  rw [edist_dist, hxy] at this
  exact absurd (lt_of_le_of_lt this hU) (lt_irrefl _)

lemma Z_no_cover {c : ℝ} (hc : s * c ^ 2 + 2 * c = 1 / 4) (U : Fin (9 + s + 1) → Set (R (9 + s)))
    (hcov : Z s c ⊆ ⋃ i, U i) : ∃ i, ENNReal.ofReal (Real.sqrt 2) ≤ ediam (U i) := by
  by_contra hcon
  simp only [not_exists, not_le] at hcon
  have hw : ∀ j, ∃ i, w s c j ∈ U i := fun j =>
    Set.mem_iUnion.1 (hcov (Set.mem_union_right _ ⟨j, rfl⟩))
  choose f hf using hw
  have finj : Function.Injective f := by
    intro j j' h
    by_contra hne
    exact not_both (hcon (f j)) (hf j) (h ▸ hf j') (dist_w_w c hne)
  set T : Finset (Fin (9 + s + 1)) := (Finset.univ.image f)ᶜ with hT
  have hcard : T.card = 10 := by
    rw [hT, Finset.card_compl, Finset.card_image_of_injective _ finj]
    simp; omega
  let g := T.orderIsoOfFin hcard
  refine Y_no_cover F (fun k => emb s ⁻¹' U (g k)) ?_ ?_
  · intro y hy
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 (hcov (Set.mem_union_left _ (Set.mem_image_of_mem _ hy)))
    have hiT : i ∈ T := by
      rw [hT, Finset.mem_compl, Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      exact not_both (hcon (f j)) hi (hf j) (dist_emb_w F hc hy j)
    obtain ⟨k, hk⟩ := g.surjective ⟨i, hiT⟩
    refine Set.mem_iUnion.2 ⟨k, ?_⟩
    show emb s y ∈ U (g k)
    rw [hk]; exact hi
  · intro k
    rw [← isometry_emb.ediam_image]
    refine lt_of_le_of_lt (ediam_mono ?_) (hcon (g k))
    rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
    exact hy

omit F in
lemma exists_c (s : ℕ) : ∃ c : ℝ, s * c ^ 2 + 2 * c = 1 / 4 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨1 / 8, by norm_num⟩
  · have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    refine ⟨(Real.sqrt (4 + s) - 2) / (2 * s), ?_⟩
    have hq : Real.sqrt (4 + s) ^ 2 = 4 + s := Real.sq_sqrt (by positivity)
    field_simp
    linear_combination 4 * hq

/-- The corollary, in one strong form: every `d ≥ 9` has a compact set of extended diameter `√2` such that any
`d + 1` sets covering it include one of extended diameter `≥ √2`. -/
theorem higher (d : ℕ) (hd : 9 ≤ d) :
    ∃ K : Set (R d), IsCompact K ∧ ediam K = ENNReal.ofReal (Real.sqrt 2) ∧
      ∀ U : Fin (d + 1) → Set (R d), K ⊆ ⋃ i, U i → ∃ i, ENNReal.ofReal (Real.sqrt 2) ≤ ediam (U i) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨c, hc⟩ := exists_c s
  exact ⟨Z s c, Z_compact F c, Z_ediam F hc, Z_no_cover F hc⟩

end main

/-! ## Closures of the three blind readings -/

theorem closure_HA (F : type_of% @main_theorem) : type_of% @ReaderHA.reading_higher := by
  have hdiam : ∀ {d : ℕ} (S : Set (R d)), ReaderHA.diamE S = ediam S := by
    intro d S
    have h : ∀ x y : R d, ReaderHA.eucDist x y = dist x y := by
      intro x y
      rw [EuclideanSpace.dist_eq]; simp [ReaderHA.eucDist, Real.dist_eq, sq_abs]
    simp only [ReaderHA.diamE, h, ← edist_dist]
    rfl
  intro d hd
  obtain ⟨K, hK, hKd, hno⟩ := higher F d hd
  refine ⟨K, hK, by rw [hdiam, hKd], ?_⟩
  rintro ⟨A, hcov, hA⟩
  obtain ⟨i, hi⟩ := hno A hcov
  have := hA i
  rw [hdiam, hdiam, hKd] at this
  exact absurd hi (not_le.2 this)

theorem closure_HB (F : type_of% @main_theorem) : type_of% @ReaderHB.reading_higher := by
  intro d hd
  obtain ⟨K, hK, hKd, hno⟩ := higher F d hd
  refine ⟨K, hK, by rw [Metric.diam, hKd, ENNReal.toReal_ofReal (Real.sqrt_nonneg 2)], ?_⟩
  rintro ⟨U, hcov, hU⟩
  obtain ⟨i, hi⟩ := hno U hcov
  exact absurd hi (not_le.2 (hU i))

theorem closure_HC (F : type_of% @main_theorem) : type_of% @ReaderHC.reading_higher := by
  intro d hd
  obtain ⟨K, hK, hKd, hno⟩ := higher F d hd
  refine ⟨K, hK, hKd, ?_⟩
  rintro ⟨U, hcov, hU⟩
  obtain ⟨i, hi⟩ := hno U hcov
  exact absurd hi (not_le.2 (hU i))

end TargetO.BorsukHigh

#print axioms TargetO.BorsukHigh.closure_HA
#print axioms TargetO.BorsukHigh.closure_HB
#print axioms TargetO.BorsukHigh.closure_HC
