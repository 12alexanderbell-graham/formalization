import Readings.sparsecut
import ComparatorChallenges.UniformSparsestCut

/-! # Target O, family O73 (scope document 117): uniform sparsest cut, Goemans–Linial integrality gaps. Closures of
the three blind readings of Theorem 1.1 against the frozen comparator statement `OAI.UniformSparsestCut.mainGap`
(run 2026-12-02T0028Z).

Bridges: (L3, `embed`) any `n` points of a real inner product space have an isometric copy in `EuclideanSpace ℝ (Fin n)`
(an orthonormal basis of their span, coordinates padded by zeros), so readers' negative-type semimetrics "in some
Hilbert space" are OpenAI's, which take the points in `ℝⁿ`; the readers' sums over `i < j` are OpenAI's `pairSum`; their
capacities are OpenAI's without the diagonal field. -/

open OAI.UniformSparsestCut Finset

namespace TargetO.SparseCut

/-! ## L3: n points of an inner product space embed isometrically in ℝⁿ -/

theorem embed {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : Fin n → H) :
    ∃ y : Fin n → EuclideanSpace ℝ (Fin n), ∀ i j, ‖y i - y j‖ = ‖x i - x j‖ := by
  set K : Submodule ℝ H := Submodule.span ℝ (Set.range x)
  haveI : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (Set.finite_range x)
  set k := Module.finrank ℝ K
  have hk : k ≤ n := by
    have := finrank_range_le_card (R := ℝ) x
    simpa [Set.finrank] using this
  let b := stdOrthonormalBasis ℝ K
  let φ : K → EuclideanSpace ℝ (Fin n) := fun v =>
    WithLp.toLp 2 (fun j : Fin n => if h : (j : ℕ) < k then b.repr v ⟨j, h⟩ else 0)
  have φ_sub : ∀ u w, φ (u - w) = φ u - φ w := by
    intro u w
    ext j
    simp only [φ, PiLp.toLp_apply, PiLp.sub_apply, map_sub]
    split_ifs <;> simp
  have φ_norm : ∀ v, ‖φ v‖ = ‖v‖ := by
    intro v
    rw [← b.repr.norm_map v, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let e : Fin k ↪ Fin n := (Fin.castLEEmb hk)
    rw [← Finset.sum_subset (s₁ := univ.map e) (subset_univ _) ?_, Finset.sum_map]
    · refine Finset.sum_congr rfl fun i _ => ?_
      simp only [φ, PiLp.toLp_apply, e, Fin.castLEEmb_apply, Fin.coe_castLE, i.isLt, dite_true, Fin.eta]
    · intro j _ hj
      have : ¬ ((j : ℕ) < k) := by
        intro hlt
        exact hj (mem_map.mpr ⟨⟨j, hlt⟩, mem_univ _, Fin.ext (by simp [e])⟩)
      simp [φ, this]
  refine ⟨fun i => φ ⟨x i, Submodule.subset_span (Set.mem_range_self i)⟩, fun i j => ?_⟩
  rw [← φ_sub, φ_norm]
  rfl

/-! ## Sums over pairs -/

theorem pairSum_Ioi {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i, f i j) = pairSum f := by
  unfold pairSum
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  congr 1
  ext j; simp

/-! ## Reader C -/

def capC {n : ℕ} (C : Capacity n) : ReaderC.Capacity n := ⟨C.cap, C.symm, C.nonneg⟩

theorem negTypeC_iff {n : ℕ} (d : Fin n → Fin n → ℝ) : ReaderC.IsNegTypeSemimetric d ↔ NegativeType d := by
  constructor
  · rintro ⟨⟨H, _, _, x, hx⟩, -, htri⟩
    obtain ⟨y, hy⟩ := embed x
    exact ⟨⟨y, fun i j => by rw [hy, hx]⟩, htri⟩
  · rintro ⟨⟨x, hx⟩, htri⟩
    exact ⟨⟨_, inferInstance, inferInstance, x, hx⟩, fun i j => by rw [hx, hx, norm_sub_rev], htri⟩

theorem glC {n : ℕ} (C : Capacity n) : ReaderC.GLval (capC C) = glValue C := by
  unfold ReaderC.GLval glValue
  congr 1
  ext r
  simp only [Set.mem_setOf_eq, Feasible, ReaderC.pairSum, pairSum_Ioi, negTypeC_iff, capC]
  constructor
  · rintro ⟨d, hd, h1, rfl⟩; exact ⟨d, ⟨hd, h1⟩, rfl⟩
  · rintro ⟨d, ⟨hd, h1⟩, rfl⟩; exact ⟨d, hd, h1, rfl⟩

theorem optC {n : ℕ} (C : Capacity n) : ReaderC.OPT (capC C) = OPT C := rfl

theorem closure_C (hF : type_of% @mainGap) : type_of% @ReaderC.reading_O73_thm11 := by
  obtain ⟨c, hc, n, C, h2, hT, hpos, hev⟩ := hF
  refine ⟨c, hc, n, fun j => capC (C j), hT, h2, fun j => by rw [glC]; exact hpos j, ?_⟩
  filter_upwards [hev] with j hj
  rw [glC, optC]
  exact hj

/-! ## L1: OPT is attained -/

theorem opt_isLeast {n : ℕ} (hn : 2 ≤ n) (C : Capacity n) :
    IsLeast {r | ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C B} (OPT C) := by
  set S := {r | ∃ B : Finset (Fin n), B.Nonempty ∧ B ≠ Finset.univ ∧ r = cutRatio C B}
  have hfin : S.Finite := (Set.finite_range (cutRatio C)).subset (by rintro r ⟨B, -, -, rfl⟩; exact ⟨B, rfl⟩)
  have hne : S.Nonempty := by
    refine ⟨_, {⟨0, by omega⟩}, singleton_nonempty _, ?_, rfl⟩
    intro h
    have : (⟨1, by omega⟩ : Fin n) ∈ ({⟨0, by omega⟩} : Finset (Fin n)) := h ▸ mem_univ _
    simp [Fin.ext_iff] at this
  exact ⟨hne.csInf_mem hfin, fun r hr => csInf_le hfin.bddBelow hr⟩

/-! ## L2: GL is attained (compactness) -/

section GLsec

variable {n : ℕ}

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

noncomputable def d2 (x : Fin n → E n) (i j : Fin n) : ℝ := ‖x i - x j‖ ^ 2

theorem d2_nonneg (x : Fin n → E n) (i j : Fin n) : 0 ≤ d2 x i j := sq_nonneg _

theorem pairSum_mul (c : ℝ) (f : Fin n → Fin n → ℝ) : pairSum (fun i j => c * f i j) = c * pairSum f := by
  unfold pairSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

theorem pairSum_le_of_nonneg (f : Fin n → Fin n → ℝ) (hf : ∀ i j, 0 ≤ f i j) {a b : Fin n} (hab : a < b) :
    f a b ≤ pairSum f := by
  unfold pairSum
  have h1 : (if a < b then f a b else 0) ≤ ∑ j, (if a < j then f a j else 0) :=
    Finset.single_le_sum (f := fun j => if a < j then f a j else 0)
      (fun j _ => by split_ifs <;> simp [hf]) (mem_univ b)
  have h2 : (∑ j, (if a < j then f a j else 0)) ≤ ∑ i, ∑ j, (if i < j then f i j else 0) :=
    Finset.single_le_sum (f := fun i => ∑ j, (if i < j then f i j else 0))
      (fun i _ => Finset.sum_nonneg fun j _ => by split_ifs <;> simp [hf]) (mem_univ a)
  rw [if_pos hab] at h1
  linarith

theorem continuous_pairSum (g : (Fin n → E n) → Fin n → Fin n → ℝ) (hg : ∀ i j, Continuous fun x => g x i j) :
    Continuous fun x => pairSum (g x) := by
  unfold pairSum
  refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
  by_cases h : i < j
  · simp only [h, if_true]; exact hg i j
  · simp only [h, if_false]; exact continuous_const

theorem continuous_d2 (i j : Fin n) : Continuous fun x : Fin n → E n => d2 x i j := by
  unfold d2; fun_prop

/-- The normalized configurations based at the origin. -/
def Xset (n : ℕ) (h0 : 0 < n) : Set (Fin n → E n) :=
  {x | x ⟨0, h0⟩ = 0 ∧ (∀ i j k, d2 x i k ≤ d2 x i j + d2 x j k) ∧ pairSum (d2 x) = 1}

theorem Xset_compact (h0 : 0 < n) : IsCompact (Xset n h0) := by
  apply Metric.isCompact_of_isClosed_isBounded
  · refine IsClosed.inter (isClosed_eq (continuous_apply _) continuous_const) (IsClosed.inter ?_ ?_)
    · have hset : {x : Fin n → E n | ∀ i j k, d2 x i k ≤ d2 x i j + d2 x j k} =
          ⋂ i, ⋂ j, ⋂ k, {x : Fin n → E n | d2 x i k ≤ d2 x i j + d2 x j k} := by
        ext x; simp [Set.mem_iInter]
      show IsClosed {x : Fin n → E n | ∀ i j k, d2 x i k ≤ d2 x i j + d2 x j k}
      rw [hset]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun k =>
        isClosed_le (continuous_d2 i k) ((continuous_d2 i j).add (continuous_d2 j k))
    · exact isClosed_eq (continuous_pairSum _ fun i j => continuous_d2 i j) continuous_const
  · refine (Metric.isBounded_closedBall (x := (0 : Fin n → E n)) (r := 1)).subset ?_
    rintro x ⟨hx0, -, hsum⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    by_cases hi : i = ⟨0, h0⟩
    · rw [hi, hx0, norm_zero]; exact zero_le_one
    · have hlt : (⟨0, h0⟩ : Fin n) < i := by
        rw [Fin.lt_def]; exact Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
      have := pairSum_le_of_nonneg (d2 x) (d2_nonneg x) hlt
      rw [hsum] at this
      unfold d2 at this
      rw [hx0, zero_sub, norm_neg] at this
      nlinarith [norm_nonneg (x i)]

theorem Xset_nonempty (hn : 2 ≤ n) : (Xset n (by omega)).Nonempty := by
  have h0 : 0 < n := by omega
  let v : E n := EuclideanSpace.single ⟨0, h0⟩ 1
  let x' : Fin n → E n := fun i => if i = ⟨0, h0⟩ then 0 else v
  have hv : ‖v‖ = 1 := by simp [v]
  have htri : ∀ i j k, d2 x' i k ≤ d2 x' i j + d2 x' j k := by
    intro i j k
    unfold d2
    by_cases hi : i = ⟨0, h0⟩ <;> by_cases hj : j = ⟨0, h0⟩ <;> by_cases hk : k = ⟨0, h0⟩ <;>
      simp [x', hi, hj, hk, hv]
  set S := pairSum (d2 x')
  have hS : 0 < S := by
    have h01 : (⟨0, h0⟩ : Fin n) < ⟨1, by omega⟩ := by rw [Fin.lt_def]; simp
    have := pairSum_le_of_nonneg (d2 x') (d2_nonneg x') h01
    have hval : d2 x' ⟨0, h0⟩ ⟨1, by omega⟩ = 1 := by
      unfold d2; simp [x', Fin.ext_iff, hv]
    linarith
  let x : Fin n → E n := fun i => (Real.sqrt S)⁻¹ • x' i
  have hd : ∀ i j, d2 x i j = S⁻¹ * d2 x' i j := by
    intro i j
    unfold d2
    simp only [x, ← smul_sub, norm_smul, mul_pow, norm_inv, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg S), inv_pow, Real.sq_sqrt hS.le]
  refine ⟨x, ?_, ?_, ?_⟩
  · simp [x, x']
  · intro i j k
    rw [hd, hd, hd, ← mul_add]
    exact mul_le_mul_of_nonneg_left (htri i j k) (inv_nonneg.mpr hS.le)
  · rw [show d2 x = fun i j => S⁻¹ * d2 x' i j from funext fun i => funext fun j => hd i j, pairSum_mul]
    exact inv_mul_cancel₀ hS.ne'

theorem gl_isLeast (hn : 2 ≤ n) (C : Capacity n) :
    ∃ m, IsLeast {r | ∃ d : Fin n → Fin n → ℝ, Feasible d ∧ r = pairSum (fun i j => C.cap i j * d i j)} m := by
  have h0 : 0 < n := by omega
  have hcont : Continuous fun x : Fin n → E n => pairSum (fun i j => C.cap i j * d2 x i j) :=
    continuous_pairSum _ fun i j => continuous_const.mul (continuous_d2 i j)
  obtain ⟨xs, hxs, hmin⟩ := (Xset_compact h0).exists_isMinOn (Xset_nonempty hn) hcont.continuousOn
  refine ⟨_, ⟨d2 xs, ⟨⟨⟨xs, fun i j => rfl⟩, hxs.2.1⟩, hxs.2.2⟩, rfl⟩, ?_⟩
  rintro r ⟨d, ⟨⟨⟨y, hy⟩, htri⟩, hsum⟩, rfl⟩
  let x : Fin n → E n := fun i => y i - y ⟨0, h0⟩
  have hdx : d2 x = d := by
    funext i j; unfold d2; rw [hy]; simp [x]
  have hx : x ∈ Xset n h0 := ⟨by simp [x], by rw [hdx]; exact htri, by rw [hdx]; exact hsum⟩
  have := hmin hx
  simp only [Set.mem_setOf_eq] at this
  rw [hdx] at this
  exact this

theorem glValue_eq (hn : 2 ≤ n) (C : Capacity n) {m : ℝ}
    (hm : IsLeast {r | ∃ d : Fin n → Fin n → ℝ, Feasible d ∧ r = pairSum (fun i j => C.cap i j * d i j)} m) :
    glValue C = m := hm.csInf_eq

end GLsec

/-! ## Reader A -/

def capA {n : ℕ} (C : Capacity n) : ReaderA.Capacities n := ⟨C.cap, fun i j _ => C.symm i j, fun i j _ => C.nonneg i j⟩

theorem negTypeA_iff {n : ℕ} (d : Fin n → Fin n → ℝ) : ReaderA.IsNegTypeSemimetric d ↔ NegativeType d := by
  constructor
  · rintro ⟨⟨H, _, _, _, x, hx⟩, htri⟩
    obtain ⟨y, hy⟩ := embed x
    exact ⟨⟨y, fun i j => by rw [hy, hx]⟩, htri⟩
  · rintro ⟨⟨x, hx⟩, htri⟩
    exact ⟨⟨_, inferInstance, inferInstance, inferInstance, x, hx⟩, htri⟩

theorem isGLA_iff {n : ℕ} (C : Capacity n) (v : ℝ) :
    ReaderA.IsGL (capA C) v ↔
      IsLeast {r | ∃ d : Fin n → Fin n → ℝ, Feasible d ∧ r = pairSum (fun i j => C.cap i j * d i j)} v := by
  unfold ReaderA.IsGL ReaderA.GLFeasible ReaderA.GLObjective ReaderA.sumLt
  simp only [pairSum_Ioi, negTypeA_iff, capA, IsLeast, lowerBounds, Set.mem_setOf_eq, Feasible]
  constructor
  · rintro ⟨⟨d, ⟨h1, hd⟩, rfl⟩, hle⟩
    exact ⟨⟨d, ⟨hd, h1⟩, rfl⟩, by rintro r ⟨d', ⟨hd', h1'⟩, rfl⟩; exact hle d' ⟨h1', hd'⟩⟩
  · rintro ⟨⟨d, ⟨hd, h1⟩, rfl⟩, hle⟩
    exact ⟨⟨d, ⟨h1, hd⟩, rfl⟩, fun d' ⟨h1', hd'⟩ => hle ⟨d', ⟨hd', h1'⟩, rfl⟩⟩

theorem sparsityA {n : ℕ} (C : Capacity n) (B : Finset (Fin n)) : ReaderA.sparsity (capA C) B = cutRatio C B := by
  unfold ReaderA.sparsity cutRatio
  rw [card_compl, Nat.cast_sub (card_le_univ B), Fintype.card_fin]
  rfl

theorem isOPTA {n : ℕ} (hn : 2 ≤ n) (C : Capacity n) : ReaderA.IsOPT (capA C) (OPT C) := by
  obtain ⟨⟨B, hB, hBu, hr⟩, hle⟩ := opt_isLeast hn C
  refine ⟨⟨B, ⟨hB, hBu⟩, by rw [sparsityA, hr]⟩, fun B' hB' => ?_⟩
  rw [sparsityA]
  exact hle ⟨B', hB'.1, hB'.2, rfl⟩

theorem closure_A (hF : type_of% @mainGap) : type_of% @ReaderA.reading_thm_1_1 := by
  obtain ⟨c, hc, n, C, h2, hT, hpos, hev⟩ := hF
  have hGL : ∀ j, ReaderA.IsGL (capA (C j)) (glValue (C j)) := fun j => by
    obtain ⟨m, hm⟩ := gl_isLeast (h2 j) (C j)
    rw [glValue_eq (h2 j) (C j) hm]
    exact (isGLA_iff _ _).2 hm
  refine ⟨c, hc, n, fun j => capA (C j), hT, fun j => ⟨_, hGL j, hpos j⟩, ?_⟩
  filter_upwards [hev] with j hj
  exact ⟨_, _, isOPTA (h2 j) (C j), hGL j, hj⟩

/-! ## Reader B -/

def capB {n : ℕ} (C : Capacity n) : ReaderB.Capacity n := ⟨C.cap, C.symm, C.nonneg⟩

theorem pairsB {n : ℕ} (f : Fin n → Fin n → ℝ) : (∑ p ∈ ReaderB.pairs n, f p.1 p.2) = pairSum f := by
  unfold ReaderB.pairs pairSum
  rw [Finset.sum_filter, Fintype.sum_prod_type]

theorem closure_B (hF : type_of% @mainGap) : type_of% @ReaderB.readingTheorem1_1 := by
  obtain ⟨c, hc, n, C, h2, hT, hpos, hev⟩ := hF
  refine ⟨c, hc, n, hT, fun j => capB (C j), ?_⟩
  filter_upwards [hev, Filter.tendsto_atTop.mp hT 3] with j hj h3
  obtain ⟨m, hm⟩ := gl_isLeast (h2 j) (C j)
  have hgl := glValue_eq (h2 j) (C j) hm
  refine ⟨OPT (C j), glValue (C j), ?_, ?_, hpos j, h3, ?_⟩
  · obtain ⟨⟨B, hB, hBu, hr⟩, hle⟩ := opt_isLeast (h2 j) (C j)
    exact ⟨⟨B, ⟨hB, hBu⟩, hr⟩, fun r ⟨B', ⟨h1, h2'⟩, hr'⟩ => hle ⟨B', h1, h2', hr'⟩⟩
  · rw [hgl]
    have hobj : ∀ d : Fin (n j) → Fin (n j) → ℝ,
        (∑ p ∈ ReaderB.pairs (n j), (capB (C j)).c p.1 p.2 * d p.1 p.2) =
          pairSum (fun a b => (C j).cap a b * d a b) := fun d => pairsB (fun a b => (C j).cap a b * d a b)
    obtain ⟨⟨d, ⟨hd, h1⟩, hr⟩, hle⟩ := hm
    refine ⟨⟨d, hd, by rw [pairsB]; exact h1, by rw [hobj]; exact hr⟩, ?_⟩
    rintro r ⟨d', hd', h1', rfl⟩
    rw [pairsB] at h1'
    rw [hobj]
    exact hle ⟨d', ⟨hd', h1'⟩, rfl⟩
  · rw [← mul_div_assoc]; exact hj

end TargetO.SparseCut

#print axioms TargetO.SparseCut.embed
#print axioms TargetO.SparseCut.closure_C
#print axioms TargetO.SparseCut.closure_A
#print axioms TargetO.SparseCut.closure_B
