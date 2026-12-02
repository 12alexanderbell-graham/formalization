import Readings.markov
import ComparatorChallenges.MarkovType

/-! # Target O, family O101 (scope document 327): Theorem 1.1 and the characterization of readers A, B, C closed
against the frozen statement `OAI.MarkovSuperreflexivity.hasNontrivialMarkovType_iff_hasEquivalentUCNorm`
(run 2026-12-02T0828Z).

Links.
* **E‖f(Z_t) − f(Z_0)‖^p.** The frozen cost sums over state paths `ω : Fin (t+1) → S` with weight
  `π(ω 0) ∏ P(ω i, ω (i+1))`; the readers sum `π_i (P^t)_{ij}`. `path_sum` proves the two equal for every function
  of the endpoints (induction on `t` through `Fin.snocEquiv`).
* **Chains.** The frozen chains live on `Fin m`; readers A and C quantify over every finite type: a chain on `S`
  is relabelled along `S ≃ Fin (card S)` (`relabel`), and the path sum is invariant. Reader C's extra stationarity
  hypothesis follows from detailed balance and the row sums.
* **Norms.** The frozen `EquivalentNorm` is a `Seminorm` with `lower‖x‖ ≤ p x ≤ upper‖x‖`; the readers' norms are
  functions with the norm axioms and the same bounds (`Seminorm.of` in one direction, the seminorm laws in the
  other). Uniform convexity is the same predicate (`1/2` vs `2⁻¹`).
Naor's question and the James–Enflo characterization (all three readers) have no frozen statement (coverage). -/

open OAI.MarkovSuperreflexivity Finset

namespace TargetO.Markov

variable {S : Type*} [Fintype S] [DecidableEq S]

theorem pathWeight_snoc (C : FiniteReversibleChain S) (n : ℕ) (ω : StatePath S n) (s : S) :
    pathWeight C (n + 1) (Fin.snoc ω s) = pathWeight C n ω * C.P (ω (Fin.last n)) s := by
  unfold pathWeight
  rw [Fin.prod_univ_castSucc]
  have h0 : (Fin.snoc ω s : Fin (n + 2) → S) 0 = ω 0 := by
    rw [show (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) from rfl, Fin.snoc_castSucc]
  simp only [h0, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.succ_castSucc]
  ring

/-- The frozen path sum is the readers' matrix-power sum, for any function of the endpoints. -/
theorem path_sum (C : FiniteReversibleChain S) :
    ∀ (n : ℕ) (g : S → S → ℝ),
      ∑ ω : StatePath S n, pathWeight C n ω * g (ω 0) (ω (Fin.last n)) =
        ∑ i, ∑ j, C.π i * ((Matrix.of C.P) ^ n) i j * g i j
  | 0, g => by
    rw [← (Equiv.funUnique (Fin 1) S).symm.sum_comp]
    simp only [pathWeight, Finset.univ_eq_empty, Finset.prod_empty, mul_one, pow_zero,
      Matrix.one_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.last]
  | n + 1, g => by
    have key : ∀ F : StatePath S (n + 1) → ℝ,
        ∑ ω', F ω' = ∑ ω : StatePath S n, ∑ s : S, F (Fin.snoc ω s) := by
      intro F
      rw [← (Fin.snocEquiv fun _ : Fin (n + 2) => S).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      rfl
    have h0 : ∀ (ω : StatePath S n) (s : S), (Fin.snoc ω s : Fin (n + 2) → S) 0 = ω 0 := by
      intro ω s
      rw [show (0 : Fin (n + 2)) = Fin.castSucc (0 : Fin (n + 1)) from rfl, Fin.snoc_castSucc]
    rw [key]
    simp only [pathWeight_snoc, h0, Fin.snoc_last]
    calc ∑ ω : StatePath S n, ∑ s, pathWeight C n ω * C.P (ω (Fin.last n)) s * g (ω 0) s
        = ∑ ω : StatePath S n, pathWeight C n ω * (∑ s, C.P (ω (Fin.last n)) s * g (ω 0) s) := by
          simp only [Finset.mul_sum, mul_assoc]
      _ = ∑ i, ∑ k, C.π i * ((Matrix.of C.P) ^ n) i k * (∑ s, C.P k s * g i s) :=
          path_sum C n (fun i k => ∑ s, C.P k s * g i s)
      _ = ∑ i, ∑ j, C.π i * ((Matrix.of C.P) ^ (n + 1)) i j * g i j := by
          rw [pow_succ]
          simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          ring

/-- The frozen cost as the readers' sum. -/
theorem stateCost_eq {X : Type*} [NormedAddCommGroup X] (C : FiniteReversibleChain S) (f : S → X)
    (p : ℝ) (n : ℕ) :
    stateCost C f p n = ∑ i, ∑ j, C.π i * ((Matrix.of C.P) ^ n) i j * ‖f j - f i‖ ^ p := by
  unfold stateCost
  exact path_sum C n (fun i j => ‖f j - f i‖ ^ p)

/-- The frozen chain of a reader's matrix chain. -/
def ofMatrix (P : Matrix S S ℝ) (π : S → ℝ) (h1 : ∀ i, 0 ≤ π i) (h2 : ∑ i, π i = 1)
    (h3 : ∀ i j, 0 ≤ P i j) (h4 : ∀ i, ∑ j, P i j = 1) (h5 : ∀ i j, π i * P i j = π j * P j i) :
    FiniteReversibleChain S :=
  ⟨π, P, h1, h2, h3, h4, h5⟩

/-- Relabelling a frozen chain along an equivalence. -/
def relabel {T : Type*} [Fintype T] (e : S ≃ T) (C : FiniteReversibleChain S) : FiniteReversibleChain T where
  π t := C.π (e.symm t)
  P t u := C.P (e.symm t) (e.symm u)
  π_nonneg t := C.π_nonneg _
  sum_π := by rw [← C.sum_π]; exact e.symm.sum_comp C.π
  P_nonneg t u := C.P_nonneg _ _
  sum_P t := by rw [← C.sum_P (e.symm t)]; exact e.symm.sum_comp _
  balance t u := C.balance _ _

theorem stateCost_relabel {T : Type*} [Fintype T] {X : Type*} [NormedAddCommGroup X] (e : S ≃ T)
    (C : FiniteReversibleChain S) (f : S → X) (p : ℝ) (n : ℕ) :
    stateCost (relabel e C) (f ∘ e.symm) p n = stateCost C f p n := by
  unfold stateCost pathWeight
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) e.symm) _ _ (fun ω => ?_)
  simp [relabel]

/-- Markov type over every finite type from Markov type over `Fin m`. -/
theorem markov_all {X : Type*} [NormedAddCommGroup X] {p K : ℝ} (h : MarkovTypeWith p K X)
    (C : FiniteReversibleChain S) (f : S → X) (n : ℕ) (hn : 1 ≤ n) :
    stateCost C f p n ≤ Real.rpow K p * (n : ℝ) * stateCost C f p 1 := by
  have e := Fintype.equivFin S
  have := h.2.2 _ (relabel e C) (f ∘ e.symm) n hn
  rwa [stateCost_relabel, stateCost_relabel] at this

/-! ## Norms -/

section Norms
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem seminorm_props (N : EquivalentNorm X) :
    (∀ x, N.p x = 0 → x = 0) ∧ (∀ x y, N.p (x + y) ≤ N.p x + N.p y) ∧
      (∀ (c : ℝ) (x : X), N.p (c • x) = |c| * N.p x) ∧ (∀ x, 0 ≤ N.p x) := by
  refine ⟨fun x hx => ?_, fun x y => map_add_le_add N.p x y, fun c x => ?_, fun x => apply_nonneg N.p x⟩
  · have := N.lower_bound x
    rw [hx] at this
    have h2 : ‖x‖ ≤ 0 := by
      by_contra h; push_neg at h; nlinarith [N.lower_pos]
    exact norm_le_zero_iff.1 h2
  · rw [map_smul_eq_mul, Real.norm_eq_abs]

/-- A reader's norm function as a frozen equivalent norm. -/
def toEquivalentNorm (N : X → ℝ) (hadd : ∀ x y, N (x + y) ≤ N x + N y)
    (hsmul : ∀ (c : ℝ) (x : X), N (c • x) = |c| * N x) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : ∀ x, a * ‖x‖ ≤ N x ∧ N x ≤ b * ‖x‖) : EquivalentNorm X where
  p := Seminorm.of N hadd (fun c x => by rw [hsmul, Real.norm_eq_abs])
  lower := a
  upper := b
  lower_pos := ha
  upper_pos := hb
  lower_bound x := (hab x).1
  upper_bound x := (hab x).2

end Norms

/-! ## Reader A -/

theorem A_cost {X : Type} [NormedAddCommGroup X] {T : Type} [Fintype T] [DecidableEq T]
    (Z : ReaderA.ReversibleChain T) (f : T → X) (p : ℝ) (t : ℕ) :
    ReaderA.expectedIncrement Z f p t =
      stateCost (ofMatrix Z.P Z.π Z.π_nonneg Z.π_sum Z.P_nonneg Z.P_row_sum Z.reversible) f p t := by
  rw [stateCost_eq]; rfl

theorem A_type {X : Type} [NormedAddCommGroup X] (p : ℝ) :
    (∃ K, ReaderA.HasMarkovTypeWith X p K) ↔ HasMarkovType p X := by
  constructor
  · rintro ⟨K, hp, hK, h⟩
    refine ⟨K, hp, hK, fun m C f n hn => ?_⟩
    have := h (Fin m) ⟨Matrix.of C.P, C.π, C.P_nonneg, C.sum_P, C.π_nonneg, C.sum_π, C.balance⟩ f n hn
    rw [A_cost, A_cost] at this
    exact this
  · rintro ⟨K, hp, hK, h⟩
    refine ⟨K, hp, hK, fun T _ _ Z f t ht => ?_⟩
    rw [A_cost, A_cost]
    exact markov_all ⟨hp, hK, h⟩ _ f t ht

theorem A_super {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ReaderA.Superreflexive X ↔ HasEquivalentUCNorm X := by
  constructor
  · rintro ⟨N, ⟨hN, a, b, ha, hb, hab⟩, hUC⟩
    refine ⟨toEquivalentNorm N hN.add_le hN.smul_eq a b ha hb hab, fun ε hε hε2 => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hUC ε hε hε2
    refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
    show N ((1 / 2 : ℝ) • (x + y)) ≤ 1 - δ
    rw [one_div]
    exact h x y hx hy hxy
  · rintro ⟨N, hUC⟩
    obtain ⟨h0, hadd, hsmul, -⟩ := seminorm_props N
    refine ⟨N.p, ⟨⟨fun x => ⟨h0 x, fun h => by rw [h, map_zero]⟩, hadd, hsmul⟩,
      N.lower, N.upper, N.lower_pos, N.upper_pos, fun x => ⟨N.lower_bound x, N.upper_bound x⟩⟩,
      fun ε hε hε2 => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hUC ε hε hε2
    exact ⟨δ, hδ, fun x y hx hy hxy => by simpa [one_div] using h x y hx hy hxy⟩

theorem closure_A (hF : type_of% @hasNontrivialMarkovType_iff_hasEquivalentUCNorm.{0}) :
    (type_of% @ReaderA.reading_markov_thm_1_1) ∧ (type_of% @ReaderA.reading_markov_characterization) := by
  refine ⟨fun X _ _ _ ⟨p, hp, hM⟩ => ?_, fun X _ _ _ => ?_⟩
  · rw [A_super]
    exact (hF (X := X)).1 ⟨p, hp, (A_type p).1 hM⟩
  · rw [A_super, ← hF]
    exact ⟨fun ⟨p, hp, hM⟩ => ⟨p, hp, (A_type p).1 hM⟩, fun ⟨p, hp, hM⟩ => ⟨p, hp, (A_type p).2 hM⟩⟩

/-! ## Reader B -/

theorem B_cost {X : Type*} [NormedAddCommGroup X] {m : ℕ} (Z : ReaderB.ReversibleChain m) (f : Fin m → X)
    (p : ℝ) (t : ℕ) :
    ReaderB.expDist Z f p t = stateCost (ofMatrix Z.P Z.π Z.π_nonneg Z.π_sum Z.P_nonneg Z.P_row Z.reversible) f p t := by
  rw [stateCost_eq]; rfl

theorem B_type {X : Type*} [NormedAddCommGroup X] (p K : ℝ) :
    ReaderB.HasMarkovType X p K ↔ MarkovTypeWith p K X := by
  constructor
  · rintro ⟨hp, hK, h⟩
    refine ⟨hp, hK, fun m C f n hn => ?_⟩
    have := h m ⟨Matrix.of C.P, C.π, C.P_nonneg, C.sum_P, C.π_nonneg, C.sum_π, C.balance⟩ f n hn
    rw [B_cost, B_cost] at this
    exact this
  · rintro ⟨hp, hK, h⟩
    refine ⟨hp, hK, fun m Z f t ht => ?_⟩
    rw [B_cost, B_cost]
    exact h m _ f t ht

theorem B_super {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ReaderB.Superreflexive X ↔ HasEquivalentUCNorm X := by
  constructor
  · rintro ⟨N, ⟨hN, a, b, ha, hb, hab⟩, hUC⟩
    exact ⟨toEquivalentNorm N hN.triangle hN.homog a b ha hb hab, hUC⟩
  · rintro ⟨N, hUC⟩
    obtain ⟨h0, hadd, hsmul, -⟩ := seminorm_props N
    exact ⟨N.p, ⟨⟨hadd, hsmul, h0⟩, N.lower, N.upper, N.lower_pos, N.upper_pos,
      fun x => ⟨N.lower_bound x, N.upper_bound x⟩⟩, hUC⟩

theorem closure_B (hF : type_of% @hasNontrivialMarkovType_iff_hasEquivalentUCNorm.{0}) :
    (type_of% @ReaderB.reading_markov_thm1_1.{0}) ∧ (type_of% @ReaderB.reading_markov_characterization.{0}) := by
  refine ⟨fun X _ _ _ p K hp hM => ?_, fun X _ _ _ => ?_⟩
  · rw [B_super]
    exact (hF (X := X)).1 ⟨p, hp, K, (B_type p K).1 hM⟩
  · rw [B_super, ← hF]
    exact ⟨fun ⟨p, K, hp, hM⟩ => ⟨p, hp, K, (B_type p K).1 hM⟩,
      fun ⟨p, hp, K, hM⟩ => ⟨p, K, hp, (B_type p K).2 hM⟩⟩

/-! ## Reader C -/

theorem C_cost {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {T : Type} [Fintype T] [DecidableEq T]
    (P : Matrix T T ℝ) (π : T → ℝ) (hC : ReaderC.IsStatRevChain T P π) (f : T → X) (p : ℝ) (t : ℕ) :
    ReaderC.chainExpDiff T P π f p t =
      stateCost (ofMatrix P π hC.1 hC.2.1 hC.2.2.1 hC.2.2.2.1 hC.2.2.2.2.2) f p t := by
  rw [stateCost_eq]; rfl

theorem C_chain {T : Type} [Fintype T] [DecidableEq T] (C : FiniteReversibleChain T) :
    ReaderC.IsStatRevChain T (Matrix.of C.P) C.π := by
  refine ⟨C.π_nonneg, C.sum_π, C.P_nonneg, C.sum_P, fun j => ?_, C.balance⟩
  simp only [Matrix.of_apply]
  calc ∑ i, C.π i * C.P i j = ∑ i, C.π j * C.P j i := Finset.sum_congr rfl fun i _ => C.balance i j
    _ = C.π j := by rw [← Finset.mul_sum, C.sum_P, mul_one]

theorem C_type {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (p K : ℝ) :
    ReaderC.HasMarkovType X p K ↔ MarkovTypeWith p K X := by
  constructor
  · rintro ⟨hp, hK, h⟩
    refine ⟨hp, hK, fun m C f n hn => ?_⟩
    have := h (Fin m) (Matrix.of C.P) C.π (C_chain C) f n hn
    rw [C_cost _ _ (C_chain C), C_cost _ _ (C_chain C)] at this
    exact this
  · rintro ⟨hp, hK, h⟩
    refine ⟨hp, hK, fun T _ _ P π hC f t ht => ?_⟩
    rw [C_cost _ _ hC, C_cost _ _ hC]
    exact markov_all ⟨hp, hK, h⟩ _ f t ht

theorem C_super {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    ReaderC.IsSuperreflexive X ↔ HasEquivalentUCNorm X := by
  constructor
  · rintro ⟨N, ⟨-, -, hadd, hsmul⟩, ⟨a, b, ha, hb, hab⟩, hUC⟩
    refine ⟨toEquivalentNorm N hadd hsmul a b ha hb hab, fun ε hε hε2 => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hUC ε hε hε2
    refine ⟨δ, hδ, fun x y hx hy hxy => ?_⟩
    show N ((1 / 2 : ℝ) • (x + y)) ≤ 1 - δ
    rw [one_div]
    exact h x y hx hy hxy
  · rintro ⟨N, hUC⟩
    obtain ⟨h0, hadd, hsmul, hnn⟩ := seminorm_props N
    refine ⟨N.p, ⟨hnn, h0, hadd, hsmul⟩, ⟨N.lower, N.upper, N.lower_pos, N.upper_pos,
      fun x => ⟨N.lower_bound x, N.upper_bound x⟩⟩, fun ε hε hε2 => ?_⟩
    obtain ⟨δ, hδ, h⟩ := hUC ε hε hε2
    exact ⟨δ, hδ, fun x y hx hy hxy => by simpa [one_div] using h x y hx hy hxy⟩

theorem closure_C (hF : type_of% @hasNontrivialMarkovType_iff_hasEquivalentUCNorm.{0}) :
    (type_of% @ReaderC.reading_O101_thm1_1) ∧ (type_of% @ReaderC.reading_O101_characterization) := by
  refine ⟨fun X _ _ _ ⟨p, hp, K, hM⟩ => ?_, fun X _ _ _ => ?_⟩
  · rw [C_super]
    exact (hF (X := X)).1 ⟨p, hp, K, (C_type p K).1 hM⟩
  · rw [C_super, ← hF]
    exact ⟨fun ⟨p, hp, K, hM⟩ => ⟨p, hp, K, (C_type p K).1 hM⟩,
      fun ⟨p, hp, K, hM⟩ => ⟨p, hp, K, (C_type p K).2 hM⟩⟩

end TargetO.Markov

#print axioms TargetO.Markov.closure_A
#print axioms TargetO.Markov.closure_B
#print axioms TargetO.Markov.closure_C
