import Mathlib

/-! # Chobanyan's transference (run 2026-12-19T0827Z; WIP for O26, the readers' same-constant readings)

If every reordering of a zero-sum family `v : Fin N → E` admits signs with all signed prefix sums of norm `≤ D`,
then some reordering has all prefix sums of norm `≤ D`. Proof: a reordering `π₀` minimizing the largest prefix norm
`M`; signs `ε` for `v ∘ π₀`; the order "+1 terms in order, then −1 terms in reverse order" (`Tuple.sort` of an
injective key) has every prefix sum equal to `(S_k + T_k)/2` or `-(S_k - T_k)/2`, so `M ≤ (M + D)/2`. -/

open Finset

namespace Chobanyan

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Prefix sum over the indices `i < k`. -/
noncomputable def pre {N : ℕ} (w : Fin N → E) (k : ℕ) : E :=
  ∑ i ∈ univ.filter (fun i : Fin N => (i : ℕ) < k), w i

/-- The key: `+1` terms by index, `-1` terms after them, by decreasing index. -/
noncomputable def key {N : ℕ} (ε : Fin N → ℝ) (i : Fin N) : ℕ := if ε i = 1 then i else 2 * N - i

theorem key_injective {N : ℕ} (ε : Fin N → ℝ) : Function.Injective (key ε) := by
  intro i j h
  have hi := i.2; have hj := j.2
  unfold key at h
  apply Fin.ext
  split_ifs at h <;> omega

/-- A `key`-lower set is a `+1` initial segment, or all `+1` terms and a `-1` final segment. -/
theorem lower_cases {N : ℕ} (ε : Fin N → ℝ) (A : Finset (Fin N))
    (hA : ∀ i ∈ A, ∀ j, key ε j < key ε i → j ∈ A) :
    (∃ k ≤ N, A = univ.filter (fun i => ε i = 1 ∧ (i : ℕ) < k)) ∨
    (∃ k ≤ N, A = univ.filter (fun i => ε i = 1 ∨ k ≤ (i : ℕ))) := by
  classical
  by_cases hQ : ∃ q ∈ A, ε q ≠ 1
  · right
    set S := (A.filter (fun i => ε i ≠ 1)).image (fun i : Fin N => (i : ℕ))
    have hSne : S.Nonempty := by
      obtain ⟨q, hq, hq1⟩ := hQ
      exact ⟨q, mem_image.mpr ⟨q, mem_filter.mpr ⟨hq, hq1⟩, rfl⟩⟩
    obtain ⟨q, hq, hq1⟩ := hQ
    set k := S.min' hSne
    have hkS : k ∈ S := min'_mem S hSne
    obtain ⟨q0, hq0, hq0k⟩ := mem_image.mp hkS
    rw [mem_filter] at hq0
    refine ⟨k, by have := q0.2; omega, ?_⟩
    ext i
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hi
      by_cases h1 : ε i = 1
      · exact Or.inl h1
      · right
        exact min'_le S _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, h1⟩, rfl⟩)
    · rintro (h1 | h1)
      · refine hA q0 hq0.1 i ?_
        unfold key; rw [if_pos h1, if_neg hq0.2]; have := i.2; have := q0.2; omega
      · by_cases h2 : ε i = 1
        · refine hA q0 hq0.1 i ?_
          unfold key; rw [if_pos h2, if_neg hq0.2]; have := i.2; have := q0.2; omega
        · by_cases h3 : (i : ℕ) = k
          · have : i = q0 := Fin.ext (by omega)
            rw [this]; exact hq0.1
          · refine hA q0 hq0.1 i ?_
            unfold key; rw [if_neg h2, if_neg hq0.2]; have := i.2; have := q0.2; omega
  · left
    push_neg at hQ
    by_cases hP : ∃ p, ε p = 1 ∧ p ∉ A
    · set S := (univ.filter (fun i : Fin N => ε i = 1 ∧ i ∉ A)).image (fun i : Fin N => (i : ℕ))
      have hSne : S.Nonempty := by
        obtain ⟨p, hp1, hp⟩ := hP
        exact ⟨p, mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, hp1, hp⟩, rfl⟩⟩
      set k := S.min' hSne
      have hkS : k ∈ S := min'_mem S hSne
      obtain ⟨p0, hp0, hp0k⟩ := mem_image.mp hkS
      simp only [mem_filter, mem_univ, true_and] at hp0
      refine ⟨k, by have := p0.2; omega, ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hi
        refine ⟨hQ i hi, ?_⟩
        by_contra hk
        push_neg at hk
        rcases (show k = (i : ℕ) ∨ k < i by omega) with h | h
        · have : p0 = i := Fin.ext (by omega)
          exact hp0.2 (this ▸ hi)
        · exact hp0.2 (hA i hi p0 (by unfold key; rw [if_pos hp0.1, if_pos (hQ i hi)]; omega))
      · rintro ⟨h1, hk⟩
        by_contra hi
        have := min'_le S _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h1, hi⟩, rfl⟩)
        omega
    · push_neg at hP
      refine ⟨N, le_rfl, ?_⟩
      ext i
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hi => ⟨hQ i hi, i.2⟩, fun h => hP i h.1⟩

theorem sum_case1 {N : ℕ} (w : Fin N → E) (ε : Fin N → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (k : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin N => ε i = 1 ∧ (i : ℕ) < k), w i =
      (1 / 2 : ℝ) • (pre w k + pre (fun i => ε i • w i) k) := by
  classical
  rw [pre, pre, ← sum_add_distrib, smul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : (i : ℕ) < k
  · rcases hε i with h | h
    · simp only [h, hk, and_self, if_true, one_smul]; rw [← two_smul ℝ (w i), smul_smul]; norm_num
    · have : ¬ (-1 : ℝ) = 1 := by norm_num
      simp only [h, this, false_and, if_false, hk, if_true, neg_smul, one_smul, add_neg_cancel, smul_zero]
  · simp [hk]

theorem sum_case2 {N : ℕ} (w : Fin N → E) (hw : ∑ i, w i = 0) (ε : Fin N → ℝ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (k : ℕ) :
    ∑ i ∈ univ.filter (fun i : Fin N => ε i = 1 ∨ k ≤ (i : ℕ)), w i =
      -((1 / 2 : ℝ) • (pre w k - pre (fun i => ε i • w i) k)) := by
  classical
  have hsplit := sum_filter_add_sum_filter_not univ (fun i : Fin N => ε i = 1 ∨ k ≤ (i : ℕ)) w
  rw [hw] at hsplit
  rw [eq_neg_iff_add_eq_zero, ← hsplit]
  congr 1
  rw [pre, pre, ← sum_sub_distrib, smul_sum, sum_filter, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hk : (i : ℕ) < k
  · have hk' : ¬ k ≤ (i : ℕ) := by omega
    rcases hε i with h | h
    · simp only [h, hk', true_or, not_true_eq_false, if_false, hk, if_true, one_smul, sub_self, smul_zero]
    · have : ¬ (-1 : ℝ) = 1 := by norm_num
      simp only [h, this, hk', or_self, not_false_eq_true, if_true, hk, neg_smul, one_smul, sub_neg_eq_add]
      rw [← two_smul ℝ (w i), smul_smul]; norm_num
  · have hk' : k ≤ (i : ℕ) := by omega
    simp [hk, hk']

theorem half_bound (a b : E) (M D : ℝ) (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ D) :
    ‖(1 / 2 : ℝ) • (a + b)‖ ≤ (M + D) / 2 ∧ ‖-((1 / 2 : ℝ) • (a - b))‖ ≤ (M + D) / 2 := by
  constructor
  · rw [norm_smul]; have := norm_add_le a b; norm_num; linarith
  · rw [norm_neg, norm_smul]; have := norm_sub_le a b; norm_num; linarith

/-- The reordering step. -/
theorem step {N : ℕ} (w : Fin N → E) (hw : ∑ i, w i = 0) (ε : Fin N → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (M D : ℝ) (hM : ∀ k ≤ N, ‖pre w k‖ ≤ M) (hD : ∀ k ≤ N, ‖pre (fun i => ε i • w i) k‖ ≤ D) :
    ∃ σ : Equiv.Perm (Fin N), ∀ j ≤ N, ‖pre (fun m => w (σ m)) j‖ ≤ (M + D) / 2 := by
  classical
  set τ := Tuple.sort (key ε)
  have hmono : Monotone (key ε ∘ τ) := Tuple.monotone_sort (key ε)
  have hsm : StrictMono (key ε ∘ τ) :=
    hmono.strictMono_of_injective ((key_injective ε).comp τ.injective)
  refine ⟨τ, fun j _ => ?_⟩
  set A := (univ.filter (fun m : Fin N => (m : ℕ) < j)).image τ
  have hpre : pre (fun m => w (τ m)) j = ∑ i ∈ A, w i := by
    rw [pre, sum_image (fun x _ y _ h => τ.injective h)]
  have hA : ∀ i ∈ A, ∀ i', key ε i' < key ε i → i' ∈ A := by
    intro i hi i' hlt
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hi
    refine mem_image.mpr ⟨τ.symm i', ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    have : key ε (τ (τ.symm i')) < key ε (τ m) := by simpa using hlt
    have := hsm.lt_iff_lt.mp this
    exact lt_trans (Fin.lt_def.mp this) hm
  rw [hpre]
  rcases lower_cases ε A hA with ⟨k, hk, hAk⟩ | ⟨k, hk, hAk⟩
  · rw [hAk, sum_case1 w ε hε k]; exact (half_bound _ _ M D (hM k hk) (hD k hk)).1
  · rw [hAk, sum_case2 w hw ε hε k]; exact (half_bound _ _ M D (hM k hk) (hD k hk)).2

/-- **Chobanyan's transference.** -/
theorem transfer {N : ℕ} (v : Fin N → E) (hv : ∑ i, v i = 0) (D : ℝ)
    (hs : ∀ π : Equiv.Perm (Fin N), ∃ ε : Fin N → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ k ≤ N, ‖pre (fun i => ε i • v (π i)) k‖ ≤ D) :
    ∃ π : Equiv.Perm (Fin N), ∀ k ≤ N, ‖pre (fun i => v (π i)) k‖ ≤ D := by
  classical
  let f : Equiv.Perm (Fin N) → ℝ := fun π =>
    (range (N + 1)).sup' nonempty_range_add_one (fun k => ‖pre (fun i => v (π i)) k‖)
  have hf : ∀ π, ∀ k ≤ N, ‖pre (fun i => v (π i)) k‖ ≤ f π := fun π k hk =>
    le_sup' (f := fun k => ‖pre (fun i => v (π i)) k‖) (mem_range.mpr (Nat.lt_succ_of_le hk))
  obtain ⟨π₀, -, hmin⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨ε, hε, hD⟩ := hs π₀
  have hw : ∑ i, v (π₀ i) = 0 := by rw [Equiv.sum_comp]; exact hv
  obtain ⟨σ, hσ⟩ := step (fun i => v (π₀ i)) hw ε hε (f π₀) D (hf π₀) hD
  have h1 : f (σ.trans π₀) ≤ (f π₀ + D) / 2 := by
    refine sup'_le _ _ fun k hk => ?_
    exact hσ k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  have h2 := hmin (σ.trans π₀) (mem_univ _)
  refine ⟨π₀, fun k hk => (hf π₀ k hk).trans ?_⟩
  linarith

end Chobanyan

#print axioms Chobanyan.transfer
