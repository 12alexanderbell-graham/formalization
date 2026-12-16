import Mathlib

namespace TargetO.CurveCover

open Matrix

/-- Columns realising the rank: `r = rank A` linearly independent columns. -/
theorem exists_li_cols {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℂ) (r : ℕ) (hr : A.rank = r) :
    ∃ c : Fin r → Fin q, Function.Injective c ∧ LinearIndependent ℂ (fun j => A.col (c j)) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℂ A.col
  have : Finite κ := Finite.of_injective a ha
  obtain ⟨_⟩ := nonempty_fintype κ
  have hcard : Fintype.card κ = r := by
    rw [← hr, Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let f : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ f, ha.comp f.injective, ?_⟩
  exact hli.comp f f.injective

theorem exists_minor {m N : ℕ} (M : Matrix (Fin m) (Fin N) ℂ) (hN : 1 ≤ N) (hM : M.rank = N - 1) :
    ∃ (n : ℕ) (σ : Fin N ≃ Fin n ⊕ Unit) (e : Fin n → Fin m),
      (Matrix.of fun i j : Fin n => M (e i) (σ.symm (Sum.inl j))).det ≠ 0 := by
  classical
  obtain ⟨c, hc, hli⟩ := exists_li_cols M (N - 1) hM
  -- the submatrix of the chosen columns
  set A : Matrix (Fin m) (Fin (N - 1)) ℂ := Matrix.of fun i j => M i (c j) with hA
  have hArank : A.rank = N - 1 := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : A.col = fun j => M.col (c j) := by
      funext j i; rfl
    rw [this, finrank_span_eq_card hli, Fintype.card_fin]
  have hATrank : Aᵀ.rank = N - 1 := by rw [Matrix.rank_transpose, hArank]
  obtain ⟨e, -, hlie⟩ := exists_li_cols Aᵀ (N - 1) hATrank
  -- the leftover column
  let P : Fin N → Prop := fun x => x ∈ Set.range c
  have hcardc : Fintype.card {x // ¬ P x} = 1 := by
    rw [Fintype.card_subtype_compl]
    have : Fintype.card {x // P x} = N - 1 := by
      simp only [P]
      rw [Set.card_range_of_injective hc, Fintype.card_fin]
    rw [this, Fintype.card_fin]
    omega
  let u : {x // ¬ P x} ≃ Unit := Fintype.equivOfCardEq (by rw [hcardc, Fintype.card_unit])
  let σ : Fin N ≃ Fin (N - 1) ⊕ Unit :=
    (Equiv.sumCompl P).symm.trans (Equiv.sumCongr (Equiv.ofInjective c hc).symm u)
  have hσ : ∀ j, σ.symm (Sum.inl j) = c j := by
    intro j
    simp [σ, Equiv.sumCongr_symm]
    rfl
  refine ⟨N - 1, σ, e, ?_⟩
  have hB : (Matrix.of fun i j : Fin (N - 1) => M (e i) (σ.symm (Sum.inl j))) =
      Matrix.of fun i j => M (e i) (c j) := by
    ext i j; simp [hσ]
  rw [hB]
  have hrows : LinearIndependent ℂ (fun i => (Matrix.of fun i j : Fin (N - 1) => M (e i) (c j)) i) := by
    convert hlie using 1
    funext i j
    rfl
  have hU := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hU).ne_zero

theorem exists_partition {X : Type*} [MetricSpace X] (γ : ℝ → X) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U (γ t)) :
    ∃ (k : ℕ) (t : ℕ → ℝ), t 0 = 0 ∧ t k = 1 ∧ (∀ i, i < k → t i < t (i + 1)) ∧
      ∀ i, i < k → ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (t i) (t (i + 1)), γ u ∈ U (γ s) := by
  have hV : ∀ s : Set.Icc (0 : ℝ) 1, ∃ V : Set ℝ, IsOpen V ∧
      γ ⁻¹' U (γ s) ∩ Set.Icc 0 1 = V ∩ Set.Icc 0 1 :=
    fun s => (continuousOn_iff'.mp hγ) _ (hU _)
  choose V hVo hVeq using hV
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ s, V s := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⟨x, hx⟩, ?_⟩
    have : x ∈ γ ⁻¹' U (γ x) ∩ Set.Icc 0 1 := ⟨hxU x hx, hx⟩
    rw [hVeq ⟨x, hx⟩] at this
    exact this.1
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hVo hcov
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  have hK : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  refine ⟨n + 1, fun i => (i : ℝ) / ((n : ℝ) + 1), by simp, ?_, ?_, ?_⟩
  · simp only [Nat.cast_add, Nat.cast_one]
    exact div_self hK.ne'
  · intro i _
    simp only [Nat.cast_add, Nat.cast_one]
    exact div_lt_div_of_pos_right (by linarith) hK
  · intro i hi
    have hi' : (i : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast hi
    have h0 : (0 : ℝ) ≤ (i : ℝ) / ((n : ℝ) + 1) := by positivity
    have h1 : ((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one hK]; push_cast; exact hi'
    have hti : (i : ℝ) / ((n : ℝ) + 1) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨h0, le_trans (div_le_div_of_nonneg_right (by push_cast; linarith) hK.le) h1⟩
    obtain ⟨s, hs⟩ := hleb _ hti
    refine ⟨s, s.2, ?_⟩
    intro u hu
    have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans h0 hu.1, le_trans hu.2 h1⟩
    have huV : u ∈ V s := by
      apply hs
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have e1 : ((i + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = (i : ℝ) / ((n : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
        push_cast; ring
      have := hu.2
      simp only at this
      rw [e1] at this
      have hu1 := hu.1
      simp only at hu1
      constructor <;> linarith
    have : u ∈ V s ∩ Set.Icc 0 1 := ⟨huV, huI⟩
    rw [← hVeq s] at this
    exact this.1

/-- Variant recording `0 < k`. -/
theorem exists_partition' {X : Type*} [MetricSpace X] (γ : ℝ → X) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (U : X → Set X) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U (γ t)) :
    ∃ (k : ℕ) (t : ℕ → ℝ), 0 < k ∧ t 0 = 0 ∧ t k = 1 ∧ (∀ i, i < k → t i < t (i + 1)) ∧
      ∀ i, i < k → ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ u ∈ Set.Icc (t i) (t (i + 1)), γ u ∈ U (γ s) := by
  obtain ⟨k, t, h0, hk, hmono, hcov⟩ := exists_partition γ hγ U hU hxU
  refine ⟨k, t, Nat.pos_of_ne_zero ?_, h0, hk, hmono, hcov⟩
  rintro rfl
  rw [h0] at hk
  exact zero_ne_one hk


end TargetO.CurveCover
