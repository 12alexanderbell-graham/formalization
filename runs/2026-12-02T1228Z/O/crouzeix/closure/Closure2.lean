import Readings.crouzeix
import ComparatorChallenges.CrouzeixHilbert

/-!
# Closure of the crouzeix family, second file: the Hilbert tensor bridge (target O)

Frozen statement used: `OAI.CrouzeixHilbert.hilbert`.

Links in plain words:
* the map sending a family of `m` vectors of `H` to the sum of the tensors of the `j`-th vector
  with the `j`-th standard unit vector of Euclidean `m`-space preserves inner products, hence
  norms, from the readers' `ℓ²` sum of `m` copies of `H` into the frozen algebraic tensor product,
  and then into its completion;
* this map carries the readers' blockwise action of the polynomial (block `i, l` equal to the sum
  over `k` of the `i, l` entry of the `k`-th coefficient times the `k`-th power of `A`) to the
  frozen completed tensor evaluation, base factor first;
* hence the readers' operator is bounded by the frozen operator norm, which the frozen theorem
  bounds by twice the frozen supremum norm on the numerical range; for a nonzero space that
  supremum norm (supremum of the values with zero inserted) is the least upper bound of the
  values, and is at most every nonnegative upper bound.
-/

open scoped TensorProduct InnerProductSpace Matrix.Norms.L2Operator

namespace TargetO.Crouzeix.Bridge

universe u

section Bridge

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- `x ↦ ∑ j, x j ⊗ e_j`. -/
noncomputable def ιfun {m : ℕ} (x : PiLp 2 (fun _ : Fin m => H)) :
    H ⊗[ℂ] EuclideanSpace ℂ (Fin m) :=
  ∑ j, x j ⊗ₜ EuclideanSpace.single j (1 : ℂ)

lemma inner_single_single {m : ℕ} (j k : Fin m) :
    inner ℂ (EuclideanSpace.single j (1 : ℂ)) (EuclideanSpace.single k (1 : ℂ)) =
      if j = k then 1 else 0 := by
  rw [EuclideanSpace.inner_single_left]
  by_cases h : j = k
  · subst h; simp
  · simp [h]

lemma inner_ι {m : ℕ} (x y : PiLp 2 (fun _ : Fin m => H)) :
    inner ℂ (ιfun x) (ιfun y) = inner ℂ x y := by
  simp only [ιfun, sum_inner, inner_sum, TensorProduct.inner_tmul, inner_single_single,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [PiLp.inner_apply]

lemma norm_ι {m : ℕ} (x : PiLp 2 (fun _ : Fin m => H)) : ‖ιfun x‖ = ‖x‖ := by
  have h3 : ((‖ιfun x‖ : ℂ)) ^ 2 = inner ℂ (ιfun x) (ιfun x) :=
    (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (ιfun x)).symm
  have h4 : inner ℂ x x = ((‖x‖ : ℂ)) ^ 2 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) x
  have h1 : ((‖ιfun x‖ : ℂ)) ^ 2 = ((‖x‖ : ℂ)) ^ 2 := h3.trans ((inner_ι x x).trans h4)
  have h2 : ‖ιfun x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

lemma ι_sum {m : ℕ} {κ : Type*} (s : Finset κ) (g : κ → Fin m → H) :
    ιfun (WithLp.toLp 2 (fun i => ∑ k ∈ s, g k i) : PiLp 2 (fun _ : Fin m => H)) =
      ∑ k ∈ s, ιfun (WithLp.toLp 2 (g k) : PiLp 2 (fun _ : Fin m => H)) := by
  simp only [ιfun, PiLp.toLp_apply, TensorProduct.sum_tmul]
  exact Finset.sum_comm

lemma col_eq {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) (l : Fin m) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) C (EuclideanSpace.single l (1 : ℂ)) =
      ∑ i, C i l • EuclideanSpace.single i (1 : ℂ) := by
  ext i
  simp [PiLp.single_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply,
    mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq']

lemma tensor_ι {m : ℕ} (T : H →L[ℂ] H) (C : Matrix (Fin m) (Fin m) ℂ)
    (x : PiLp 2 (fun _ : Fin m => H)) :
    TensorProduct.mapL T (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) C) (ιfun x) =
      ιfun (WithLp.toLp 2 (fun i => ∑ l, C i l • T (x l)) : PiLp 2 (fun _ : Fin m => H)) := by
  simp only [ιfun, map_sum, TensorProduct.mapL_tmul, col_eq, PiLp.toLp_apply,
    TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
    ← TensorProduct.smul_tmul']
  exact Finset.sum_comm

lemma coe_sum' {X : Type*} [SeminormedAddCommGroup X] {κ : Type*} (s : Finset κ) (f : κ → X) :
    ((∑ k ∈ s, f k : X) : UniformSpace.Completion X) =
      ∑ k ∈ s, (f k : UniformSpace.Completion X) :=
  map_sum UniformSpace.Completion.toCompl f s

lemma polyEval_ι {m d : ℕ} (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (x : PiLp 2 (fun _ : Fin m => H)) :
    OAI.CrouzeixHilbert.polynomialEval A B
        ((ιfun x : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :
          UniformSpace.Completion (H ⊗[ℂ] EuclideanSpace ℂ (Fin m))) =
      ((ιfun (WithLp.toLp 2 (fun i => ∑ k : Fin (d + 1), ∑ l, B k i l • (A ^ (k : ℕ)) (x l)) :
          PiLp 2 (fun _ : Fin m => H)) : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :
        UniformSpace.Completion (H ⊗[ℂ] EuclideanSpace ℂ (Fin m))) := by
  rw [ι_sum, coe_sum']
  simp only [OAI.CrouzeixHilbert.polynomialEval, OAI.CrouzeixHilbert.tensorOperator,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.completion_apply_coe, tensor_ι]

/-- The readers' blockwise operator is bounded by the frozen operator norm. -/
lemma bound {m d : ℕ} (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (x : PiLp 2 (fun _ : Fin m => H)) :
    ‖(WithLp.toLp 2 (fun i => ∑ k : Fin (d + 1), ∑ l, B k i l • (A ^ (k : ℕ)) (x l)) :
        PiLp 2 (fun _ : Fin m => H))‖ ≤
      ‖OAI.CrouzeixHilbert.polynomialEval A B‖ * ‖x‖ := by
  calc _ = ‖((ιfun (WithLp.toLp 2
            (fun i => ∑ k : Fin (d + 1), ∑ l, B k i l • (A ^ (k : ℕ)) (x l)) :
            PiLp 2 (fun _ : Fin m => H)) : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :
          UniformSpace.Completion (H ⊗[ℂ] EuclideanSpace ℂ (Fin m)))‖ := by
        rw [UniformSpace.Completion.norm_coe, norm_ι]
    _ = ‖OAI.CrouzeixHilbert.polynomialEval A B
          ((ιfun x : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :
            UniformSpace.Completion (H ⊗[ℂ] EuclideanSpace ℂ (Fin m)))‖ := by
        rw [polyEval_ι]
    _ ≤ ‖OAI.CrouzeixHilbert.polynomialEval A B‖ *
          ‖((ιfun x : H ⊗[ℂ] EuclideanSpace ℂ (Fin m)) :
            UniformSpace.Completion (H ⊗[ℂ] EuclideanSpace ℂ (Fin m)))‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [UniformSpace.Completion.norm_coe, norm_ι]

lemma polyOpH_eq {m d : ℕ} (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin m) (Fin m) ℂ)
    (x : PiLp 2 (fun _ : Fin m => H)) :
    ReaderB.polyOpH A B x =
      (WithLp.toLp 2 (fun i => ∑ k : Fin (d + 1), ∑ l, B k i l • (A ^ (k : ℕ)) (x l)) :
        PiLp 2 (fun _ : Fin m => H)) := by
  simp only [ReaderB.polyOpH, ReaderB.blockOp, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply]
  congr 1
  funext i
  exact Finset.sum_comm

lemma numRangeH_eq' (A : H →L[ℂ] H) :
    ReaderB.numRangeH A = OAI.CrouzeixHilbert.numericalRange A := by
  ext z
  simp only [ReaderB.numRangeH, OAI.CrouzeixHilbert.numericalRange, Set.mem_setOf_eq]
  exact ⟨fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩, fun ⟨x, hx, h⟩ => ⟨x, hx, h.symm⟩⟩

/-- Frozen supremum norm is at most every nonnegative upper bound. -/
lemma supNorm_le {m : ℕ} {S : Set ℂ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z ∈ S, ‖F z‖ ≤ c) : OAI.CrouzeixHilbert.supNorm S F ≤ c := by
  unfold OAI.CrouzeixHilbert.supNorm
  apply csSup_le (Set.insert_nonempty _ _)
  rintro b (rfl | ⟨z, hz, rfl⟩)
  · exact hc
  · exact h z hz

/-- Frozen supremum norm equals the least upper bound of the values. -/
lemma supNorm_eq {m : ℕ} {S : Set ℂ} {F : ℂ → Matrix (Fin m) (Fin m) ℂ} {s : ℝ} (hne : S.Nonempty)
    (hs : IsLUB ((fun z => ‖F z‖) '' S) s) : OAI.CrouzeixHilbert.supNorm S F = s := by
  obtain ⟨z, hz⟩ := hne
  have h0 : 0 ≤ s := (norm_nonneg _).trans (hs.1 ⟨z, hz, rfl⟩)
  unfold OAI.CrouzeixHilbert.supNorm
  rw [(hs.insert 0).csSup_eq (Set.insert_nonempty _ _)]
  exact sup_of_le_right h0

end Bridge

lemma polyOpH_zero_dim {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d : ℕ}
    (A : H →L[ℂ] H) (B : Fin (d + 1) → Matrix (Fin 0) (Fin 0) ℂ)
    (x : PiLp 2 (fun _ : Fin 0 => H)) : ‖ReaderB.polyOpH A B x‖ = 0 := by
  have : ReaderB.polyOpH A B x = 0 := PiLp.ext fun i => i.elim0
  rw [this, norm_zero]

theorem closure_B_hilbert_polynomial_sup (hH : type_of% @OAI.CrouzeixHilbert.hilbert.{u}) :
    type_of% @ReaderB.reading_hilbert_polynomial_sup.{u} := by
  intro H _ _ _ _ A m d B s hs x
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [polyOpH_zero_dim]
    have hx : x = 0 := PiLp.ext fun i => i.elim0
    simp [hx]
  · obtain ⟨hpoly, -, -⟩ := ((hH H A).1 inferInstance).2.2.2.1 m hm d B
    have hne : (OAI.CrouzeixHilbert.numericalRange A).Nonempty := by
      obtain ⟨y, hy⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
      exact ⟨_, y, hy, rfl⟩
    rw [numRangeH_eq'] at hs
    have hsup := supNorm_eq (F := OAI.CrouzeixHilbert.matrixPolynomial B) hne hs
    rw [polyOpH_eq]
    calc _ ≤ ‖OAI.CrouzeixHilbert.polynomialEval A B‖ * ‖x‖ := bound A B x
      _ ≤ 2 * s * ‖x‖ := by
        rw [← hsup]; exact mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)

theorem closure_B_complete_abstract_first (hH : type_of% @OAI.CrouzeixHilbert.hilbert.{u}) :
    type_of% @ReaderB.reading_complete_abstract_first.{u} := by
  intro H _ _ _ A m d B c hc hub x
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have : ReaderB.polyOpH A B x = 0 := PiLp.ext fun i => Subsingleton.elim _ _
    rw [this, norm_zero]
    exact mul_nonneg (mul_nonneg zero_le_two hc) (norm_nonneg _)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [polyOpH_zero_dim]
    exact mul_nonneg (mul_nonneg zero_le_two hc) (norm_nonneg _)
  · obtain ⟨hpoly, -, -⟩ := ((hH H A).1 hnt).2.2.2.1 m hm d B
    have hsup : OAI.CrouzeixHilbert.supNorm (OAI.CrouzeixHilbert.numericalRange A)
        (OAI.CrouzeixHilbert.matrixPolynomial B) ≤ c := by
      apply supNorm_le hc
      intro z hz
      rw [← numRangeH_eq'] at hz
      exact hub z hz
    rw [polyOpH_eq]
    calc _ ≤ ‖OAI.CrouzeixHilbert.polynomialEval A B‖ * ‖x‖ := bound A B x
      _ ≤ 2 * c * ‖x‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        linarith

lemma ub_closure {S : Set ℂ} {f : ℂ → ℝ} (hf : Continuous f) :
    upperBounds (f '' closure S) = upperBounds (f '' S) := by
  apply Set.Subset.antisymm
  · exact upperBounds_mono_set (Set.image_mono subset_closure)
  · intro b hb
    rintro _ ⟨z, hz, rfl⟩
    exact closure_minimal (fun w hw => hb ⟨w, hw, rfl⟩) (isClosed_Iic.preimage hf) hz

lemma isLUB_of_maxValue {S : Set ℂ} {f : ℂ → ℝ} (hf : Continuous f) {s : ℝ}
    (h : ReaderB.MaxValue (closure S) f s) : IsLUB (f '' S) s := by
  obtain ⟨⟨z, hz, hzs⟩, hle⟩ := h
  have h' : IsLUB (f '' closure S) s :=
    IsGreatest.isLUB ⟨⟨z, hz, hzs⟩, by rintro _ ⟨w, hw, rfl⟩; exact hle w hw⟩
  unfold IsLUB at h' ⊢
  rwa [ub_closure hf] at h'

theorem closure_B_hilbert_polynomial_max (hH : type_of% @OAI.CrouzeixHilbert.hilbert.{u}) :
    type_of% @ReaderB.reading_hilbert_polynomial_max.{u} := by
  intro H _ _ _ _ A m d B M hM
  have hc : Continuous fun z => ReaderB.opn (ReaderB.polyAt B z) := by
    change Continuous fun z => ‖ReaderB.polyAt B z‖
    unfold ReaderB.polyAt
    fun_prop
  exact closure_B_hilbert_polynomial_sup hH A m d B M (isLUB_of_maxValue hc hM)

end TargetO.Crouzeix.Bridge

#print axioms TargetO.Crouzeix.Bridge.closure_B_hilbert_polynomial_sup
#print axioms TargetO.Crouzeix.Bridge.closure_B_complete_abstract_first
#print axioms TargetO.Crouzeix.Bridge.closure_B_hilbert_polynomial_max
