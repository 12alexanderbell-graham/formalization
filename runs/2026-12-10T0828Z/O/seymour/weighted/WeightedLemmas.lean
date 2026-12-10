import Mathlib
import ComparatorChallenges.SeymourSecondNeighborhood

/-! # Target O, family O44 (Seymour's second neighbourhood conjecture): helpers for the weighted corollary
(run 2026-12-10T0828Z). Everything is stated for a relation `R` with the frozen challenge's own `IsOriented`,
`firstNeighbors`, `secondNeighbors`, and takes the frozen theorem (at one universe `u`) as a hypothesis `H`.

* `arc_weighted` (Seacrest's arc-weighted form, reading (iii)): an integer blow-up. Arc weights are scaled by `N`
  and floored to `W`; vertex `s` gets `K` copies `(s, j)`, and `(u, i) → (s, j)` iff `u → s` and `j < W u s`.
  A copy of `v` has exactly `∑_{s ∈ N₁⁺(v)} W v s` out-neighbours and at most `∑_s (max_u W u s - W v s)` second
  out-neighbours; with `N` large, a vertex violating (iii) by a positive margin everywhere contradicts `H`.
* `vertex_weighted` (reading (i)): (iii) with `w(us) = η(s)`.
* `vertex_weighted_dist` (reading (ii)): strict separation (`geometric_hahn_banach_compact_closed`) of the image of the
  standard simplex under `M` from the nonnegative orthant gives `ξ ≥ 0` with `Mᵀξ < 0`, which contradicts (i) on
  the reversed graph. -/

namespace Closure.SeymourW

open OAI.SeymourSecondNeighborhood Finset

universe u

/-- Counting a filter on a product, fibre by fibre. -/
lemma card_filter_prod {α β : Type*} [Fintype α] [Fintype β] (P : α × β → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ a, (univ.filter (fun b => P (a, b))).card := by
  rw [card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => (card_filter _ _).symm

lemma mem_first {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop) (v x : V) :
    x ∈ firstNeighbors R v ↔ R v x := by
  unfold firstNeighbors; simp

lemma mem_second {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop) (v x : V) :
    x ∈ secondNeighbors R v ↔ x ≠ v ∧ ¬ R v x ∧ ∃ u, R v u ∧ R u x := by
  unfold secondNeighbors; simp

/-- Seacrest's arc-weighted form, with any upper bound `b` for `β`. -/
theorem arc_weighted (H : type_of% @exists_goodVertex.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (R : V → V → Prop) (hR : IsOriented R) (w : V → V → ℝ) (hw0 : ∀ u s, 0 ≤ w u s)
    (hwR : ∀ u s, ¬ R u s → w u s = 0) (b : V → V → ℝ) (hb0 : ∀ v s, 0 ≤ b v s)
    (hb : ∀ v u s, R v u → R u s → w u s - w v s ≤ b v s) :
    ∃ v, ∑ s ∈ firstNeighbors R v, w v s ≤ ∑ s, b v s := by
  classical
  by_contra hcon
  push_neg at hcon
  set n := Fintype.card V with hn
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v,
      (2 * n : ℝ) < N * (∑ s ∈ firstNeighbors R v, w v s - ∑ s, b v s) := by
    have := Filter.eventually_all.2 fun v =>
      (Filter.Tendsto.atTop_mul_const (sub_pos.2 (hcon v))
        (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop (2 * n : ℝ)
    exact this.exists
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  let W : V → V → ℕ := fun u s => ⌊(N : ℝ) * w u s⌋₊
  have hWle : ∀ u s, (W u s : ℝ) ≤ N * w u s := fun u s =>
    Nat.floor_le (mul_nonneg hN0 (hw0 u s))
  have hWgt : ∀ u s, (N : ℝ) * w u s - 1 < W u s := fun u s => by
    have := Nat.lt_floor_add_one ((N : ℝ) * w u s); linarith
  have hW0 : ∀ u s, ¬ R u s → W u s = 0 := fun u s h => by simp [W, hwR u s h]
  let K : ℕ := (∑ u, ∑ s, W u s) + 1
  have hWK : ∀ u s, W u s ≤ K := by
    intro u s
    have h1 : W u s ≤ ∑ s', W u s' := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ s)
    have h2 : ∑ s', W u s' ≤ ∑ u', ∑ s', W u' s' :=
      single_le_sum (f := fun u' => ∑ s', W u' s') (fun _ _ => Nat.zero_le _) (mem_univ u)
    omega
  let r : V × Fin K → V × Fin K → Prop := fun p q => R p.1 q.1 ∧ q.2.val < W p.1 q.1
  have hr : IsOriented r :=
    ⟨fun p h => hR.loopless _ h.1, fun h h' => hR.asymmetric h.1 h'.1⟩
  have : Nonempty (V × Fin K) := ⟨(Classical.arbitrary V, ⟨0, by omega⟩)⟩
  obtain ⟨⟨v, i⟩, hv⟩ := H r hr
  unfold GoodVertex at hv
  -- out-degree of the copy `(v, i)`
  have hfirst : (firstNeighbors r (v, i)).card = ∑ s ∈ firstNeighbors R v, W v s := by
    have e : firstNeighbors r (v, i) = univ.filter (fun q : V × Fin K => r (v, i) q) := by
      ext q; simp [mem_first]
    rw [e, card_filter_prod]
    have e2 : ∀ s, (univ.filter (fun j : Fin K => r (v, i) (s, j))).card =
        if R v s then W v s else 0 := by
      intro s
      by_cases hs : R v s
      · simp only [hs, if_true, r, true_and]
        rw [Fin.card_filter_val_lt]; exact min_eq_right (hWK v s)
      · simp [hs, r]
    rw [Finset.sum_congr rfl (fun s _ => e2 s), ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext s; simp [mem_first]
  -- second out-degree of the copy `(v, i)`
  let A : V → ℕ := fun s => (univ.filter (fun u => R v u ∧ R u s)).sup (fun u => W u s)
  have hsecond : (secondNeighbors r (v, i)).card ≤ ∑ s, (A s - W v s) := by
    have e : secondNeighbors r (v, i) = univ.filter (fun q : V × Fin K =>
        q ≠ (v, i) ∧ ¬ r (v, i) q ∧ ∃ p, r (v, i) p ∧ r p q) := by
      ext q; simp [mem_second]
    rw [e, card_filter_prod]
    apply Finset.sum_le_sum
    intro s _
    calc (univ.filter (fun j : Fin K => ((s, j) : V × Fin K) ≠ (v, i) ∧ ¬ r (v, i) (s, j) ∧
            ∃ p, r (v, i) p ∧ r p (s, j))).card
        ≤ (univ.filter (fun j : Fin K => W v s ≤ j.val ∧ j.val < A s)).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [mem_filter, mem_univ, true_and] at hj ⊢
          obtain ⟨_, hn1, ⟨⟨u', i'⟩, ⟨h1, _⟩, ⟨h2, h3⟩⟩⟩ := hj
          refine ⟨?_, ?_⟩
          · by_cases hs : R v s
            · simp only [r, hs, true_and, not_lt] at hn1; exact hn1
            · rw [hW0 v s hs]; exact Nat.zero_le _
          · have : W u' s ≤ A s :=
              Finset.le_sup (f := fun u => W u s) (by simp [h1, h2])
            simp only at h3; omega
      _ ≤ (Finset.Ico (W v s) (A s)).card := by
          apply Finset.card_le_card_of_injOn (fun j : Fin K => j.val)
          · intro j hj
            simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hj
            simp [hj.1, hj.2]
          · intro a _ b _ hab; exact Fin.ext hab
      _ = A s - W v s := Nat.card_Ico _ _
  have hA : ∀ s, ((A s - W v s : ℕ) : ℝ) ≤ N * b v s + 1 := by
    intro s
    by_cases hle : A s ≤ W v s
    · rw [Nat.sub_eq_zero_of_le hle]
      have := mul_nonneg hN0 (hb0 v s); simp; linarith
    · push_neg at hle
      have hne : (univ.filter (fun u => R v u ∧ R u s)).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : A s = 0 := by simp only [A, hemp, Finset.sup_empty]; rfl
        omega
      obtain ⟨u', hu', hAu⟩ := Finset.exists_mem_eq_sup _ hne (fun u => W u s)
      simp only [mem_filter, mem_univ, true_and] at hu'
      have hAu' : A s = W u' s := hAu
      rw [Nat.cast_sub hle.le, hAu']
      have h1 := hWle u' s
      have h2 := hWgt v s
      have h3 : (N : ℝ) * (w u' s - w v s) ≤ N * b v s :=
        mul_le_mul_of_nonneg_left (hb v u' s hu'.1 hu'.2) hN0
      nlinarith
  -- combine
  have hcard1 : (N : ℝ) * ∑ s ∈ firstNeighbors R v, w v s - n ≤ (firstNeighbors r (v, i)).card := by
    rw [hfirst]; push_cast
    have : ∑ s ∈ firstNeighbors R v, ((N : ℝ) * w v s - 1) ≤ ∑ s ∈ firstNeighbors R v, (W v s : ℝ) :=
      Finset.sum_le_sum fun s _ => (hWgt v s).le
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at this
    have hc : ((firstNeighbors R v).card : ℝ) ≤ n := by
      exact_mod_cast Finset.card_le_univ _
    simp at this; linarith
  have hcard2 : ((secondNeighbors r (v, i)).card : ℝ) ≤ N * ∑ s, b v s + n := by
    have h := (Nat.cast_le (α := ℝ)).2 hsecond
    push_cast [Nat.cast_sum] at h
    have : ∑ s, ((A s - W v s : ℕ) : ℝ) ≤ ∑ s, ((N : ℝ) * b v s + 1) :=
      Finset.sum_le_sum fun s _ => hA s
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    simp at this
    exact h.trans this
  have hv' : ((firstNeighbors r (v, i)).card : ℝ) ≤ (secondNeighbors r (v, i)).card := by
    exact_mod_cast hv
  have := hN v
  rw [mul_sub] at this
  linarith

/-- Reading (i): the vertex-weighted form. -/
theorem vertex_weighted (H : type_of% @exists_goodVertex.{u}) {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (R : V → V → Prop) (hR : IsOriented R) (η : V → ℝ) (hη : ∀ x, 0 ≤ η x) :
    ∃ v, ∑ x ∈ firstNeighbors R v, η x ≤ ∑ x ∈ secondNeighbors R v, η x := by
  classical
  obtain ⟨v, hv⟩ := arc_weighted H R hR (fun u s => if R u s then η s else 0)
    (fun u s => by split_ifs <;> simp [hη])
    (fun u s h => by simp [h])
    (fun v s => if s ∈ secondNeighbors R v then η s else 0)
    (fun v s => by split_ifs <;> simp [hη])
    (by
      intro v u s hvu hus
      by_cases hvs : R v s
      · simp only [hus, hvs, ite_true, sub_self]; split_ifs <;> simp [hη]
      · have hsv : s ≠ v := by
          rintro rfl; exact hR.asymmetric hvu hus
        have hmem : s ∈ secondNeighbors R v := (mem_second R v s).2 ⟨hsv, hvs, u, hvu, hus⟩
        simp [hus, hvs, hmem])
  refine ⟨v, ?_⟩
  have e1 : ∑ s ∈ firstNeighbors R v, (if R v s then η s else 0) = ∑ x ∈ firstNeighbors R v, η x :=
    Finset.sum_congr rfl fun s hs => by simp [(mem_first R v s).1 hs]
  have e2 : ∑ s, (if s ∈ secondNeighbors R v then η s else 0) = ∑ x ∈ secondNeighbors R v, η x := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [← e1, ← e2]; exact hv

/-- Reading (ii): a probability weighting good at every vertex. -/
theorem vertex_weighted_dist (H : type_of% @exists_goodVertex.{u}) {V : Type u} [Fintype V]
    [DecidableEq V] [Nonempty V] (R : V → V → Prop) (hR : IsOriented R) :
    ∃ η : V → ℝ, (∀ x, 0 ≤ η x) ∧ ∑ x, η x = 1 ∧
      ∀ v, ∑ x ∈ firstNeighbors R v, η x ≤ ∑ x ∈ secondNeighbors R v, η x := by
  classical
  let M : Matrix V V ℝ := fun v x =>
    (if x ∈ secondNeighbors R v then 1 else 0) - (if x ∈ firstNeighbors R v then 1 else 0)
  have hM : ∀ η : V → ℝ, ∀ v, (M.mulVec η) v =
      ∑ x ∈ secondNeighbors R v, η x - ∑ x ∈ firstNeighbors R v, η x := by
    intro η v
    simp only [Matrix.mulVec, dotProduct, M, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  by_contra hcon
  let S : Set (V → ℝ) := (Matrix.mulVecLin M) '' stdSimplex ℝ V
  have hdisj : Disjoint S (Set.Ici 0) := by
    rw [Set.disjoint_left]
    rintro _ ⟨η, hη, rfl⟩ hp
    apply hcon
    refine ⟨η, hη.1, hη.2, fun v => ?_⟩
    have := hp v
    simp only [Pi.zero_apply, Matrix.mulVecLin_apply, hM] at this
    linarith
  have hcomp : IsCompact (stdSimplex ℝ V) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_stdSimplex ℝ V) (stdSimplex_subset_Icc ℝ)
  obtain ⟨f, a, c, hfa, hac, hfc⟩ := geometric_hahn_banach_compact_closed
    ((convex_stdSimplex ℝ V).linear_image (Matrix.mulVecLin M))
    (hcomp.image (LinearMap.continuous_of_finiteDimensional _)) (convex_Ici 0) isClosed_Ici hdisj
  let ξ : V → ℝ := fun v => f (Pi.single v 1)
  have hsingle : ∀ v : V, (fun j : V => if v = j then (1 : ℝ) else 0) = Pi.single v 1 := by
    intro v; ext j; simp [Pi.single_apply, eq_comm]
  have hf : ∀ p, f p = ∑ v, p v * ξ v := by
    intro p
    have := LinearMap.pi_apply_eq_sum_univ (f : (V → ℝ) →ₗ[ℝ] ℝ) p
    simp only [hsingle, smul_eq_mul, ContinuousLinearMap.coe_coe] at this
    exact this
  have hc : c < 0 := by
    have := hfc 0 (Set.mem_Ici.2 le_rfl); simpa using this
  have hξ : ∀ v, 0 ≤ ξ v := by
    intro v
    by_contra hneg
    push_neg at hneg
    have hmem : (c / ξ v) • (Pi.single v (1 : ℝ) : V → ℝ) ∈ Set.Ici (0 : V → ℝ) := by
      intro x
      have : 0 ≤ c / ξ v := div_nonneg_of_nonpos hc.le hneg.le
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x = v
      · subst hx; simp [this]
      · simp [hx]
    have := hfc _ hmem
    rw [map_smul, smul_eq_mul] at this
    change c < c / ξ v * ξ v at this
    rw [div_mul_cancel₀ c hneg.ne] at this
    exact lt_irrefl _ this
  -- the reversed graph
  let R' : V → V → Prop := fun a b => R b a
  have hR' : IsOriented R' := ⟨fun v => hR.loopless v, fun h h' => hR.asymmetric h h'⟩
  obtain ⟨x, hx⟩ := vertex_weighted H R' hR' ξ hξ
  have hS : M.mulVec (Pi.single x 1) ∈ S := ⟨Pi.single x 1, single_mem_stdSimplex ℝ x, rfl⟩
  have hlt := (hfa _ hS).trans (hac.trans hc)
  rw [hf] at hlt
  have hcol : ∀ v, M.mulVec (Pi.single x 1) v =
      (if x ∈ secondNeighbors R v then 1 else 0) - (if x ∈ firstNeighbors R v then 1 else 0) := by
    intro v; rw [hM]; simp [Finset.sum_pi_single']
  simp only [hcol, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib] at hlt
  rw [← Finset.sum_filter, ← Finset.sum_filter] at hlt
  have f1 : univ.filter (fun v => x ∈ firstNeighbors R v) = firstNeighbors R' x := by
    ext v; simp [mem_first, R']
  have f2 : univ.filter (fun v => x ∈ secondNeighbors R v) = secondNeighbors R' x := by
    ext v; simp only [mem_filter, mem_univ, true_and, mem_second, R']
    constructor
    · rintro ⟨h1, h2, u, h3, h4⟩; exact ⟨fun h => h1 h.symm, h2, u, h4, h3⟩
    · rintro ⟨h1, h2, u, h3, h4⟩; exact ⟨fun h => h1 h.symm, h2, u, h4, h3⟩
  rw [f1, f2] at hlt
  linarith

end Closure.SeymourW
