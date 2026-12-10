import Readings.markov
import OAI.Analysis.MarkovType.Main
import OAI.Analysis.MarkovType.ClassicalRenorming

/-! # Target O, family O101: Naor's question and the James–Enflo characterization, closed from OpenAI's LIBRARY
(run 2026-12-10T0228Z).

No comparator challenge states these (row O101, "coverage finding"): the release proves them in
`OAI/Analysis/MarkovType/ClassicalRenorming.lean` (`hasEquivalentUCNorm_iff_hasEquivalentUSNorm`,
`hasEquivalentUCNorm_iff_reflexive_finitelyRepresentable`), a module outside the import closure of the solution
module. This module imports the library (never the challenge, which restates the same names), so the replay's
per-declaration axiom gate checks every library theorem used here. The links (path sums, chains, norms, Markov type,
superreflexivity) are run 2026-12-02T0828Z's `Closure.lean`, copied with the challenge import replaced by the
library's (same declarations: the replay's match step compares them); new below: uniform smoothness and finite
representability, reader by reader. -/

open OAI.MarkovSuperreflexivity Finset

namespace TargetO.MarkovRenorm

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



/-! ## Uniform smoothness and finite representability (run 2026-12-10T0228Z) -/

section Renorm

universe u

/-- The library's (= frozen) nontrivial Markov type from a smooth equivalent norm: the library chain
UC ⇔ US (Pisier's power renorming one way, the triangular obstruction the other). -/
theorem us_of_markov {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (h : HasNontrivialMarkovType X) : HasEquivalentUSNorm X :=
  hasEquivalentUCNorm_iff_hasEquivalentUSNorm.1 (hasNontrivialMarkovType_iff_hasEquivalentUCNorm.1 h)

/-- The library's finite representability, with η halved, gives an injective map with explicit constants. -/
theorem fr_lib_half {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] (h : FinitelyRepresentable Y X) (E : Submodule ℝ Y) (hE : FiniteDimensional ℝ E)
    (η : ℝ) (hη : 0 < η) :
    ∃ T : E →ₗ[ℝ] X, Function.Injective T ∧ ∀ z : E, ‖z‖ ≤ ‖T z‖ ∧ ‖T z‖ ≤ (1 + η / 2) * ‖z‖ := by
  obtain ⟨T, hT⟩ := h E (η / 2) (by linarith)
  refine ⟨T, fun a b hab => ?_, hT⟩
  have h0 : ‖a - b‖ ≤ 0 := by
    have := (hT (a - b)).1
    rwa [map_sub, hab, sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

/-- An injective map with `m ‖e‖ ≤ ‖T e‖ ≤ M ‖e‖`, `M < (1 + η) m`, gives the library's form after scaling. -/
theorem fr_lib_of_bounds {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {E : Submodule ℝ Y} {η : ℝ} (T : E →ₗ[ℝ] X) (m M : ℝ) (hm : 0 < m)
    (hM : M < (1 + η) * m) (hb : ∀ e : E, m * ‖e‖ ≤ ‖T e‖ ∧ ‖T e‖ ≤ M * ‖e‖) :
    ∃ T' : E →ₗ[ℝ] X, ∀ z : E, ‖z‖ ≤ ‖T' z‖ ∧ ‖T' z‖ ≤ (1 + η) * ‖z‖ := by
  refine ⟨m⁻¹ • T, fun z => ?_⟩
  have hn : ‖(m⁻¹ • T) z‖ = m⁻¹ * ‖T z‖ := by
    rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hm)]
  rw [hn]
  obtain ⟨h1, h2⟩ := hb z
  have hz := norm_nonneg z
  constructor
  · rw [le_inv_mul_iff₀ hm]; exact h1
  · rw [inv_mul_le_iff₀ hm]
    calc ‖T z‖ ≤ M * ‖z‖ := h2
      _ ≤ (1 + η) * m * ‖z‖ := mul_le_mul_of_nonneg_right hM.le hz
      _ = m * ((1 + η) * ‖z‖) := by ring

/-- The readers' norm functions from a library equivalent norm. -/
theorem norm_of_equivalentNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (N : EquivalentNorm X) :
    (∀ x, 0 ≤ N.p x) ∧ (∀ x, N.p x = 0 → x = 0) ∧ (∀ x y, N.p (x + y) ≤ N.p x + N.p y) ∧
      (∀ (c : ℝ) (x : X), N.p (c • x) = |c| * N.p x) ∧
      ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ x, a * ‖x‖ ≤ N.p x ∧ N.p x ≤ b * ‖x‖ := by
  obtain ⟨h0, hadd, hsmul, hnn⟩ := seminorm_props N
  exact ⟨hnn, h0, hadd, hsmul, N.lower, N.upper, N.lower_pos, N.upper_pos,
    fun x => ⟨N.lower_bound x, N.upper_bound x⟩⟩

/-! ### Reader A -/

theorem A_fr {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ReaderA.FinitelyRepresentable Y X ↔ FinitelyRepresentable Y X := by
  constructor
  · intro h E hE η hη
    obtain ⟨T, -, c, d, hc, hd, hcd, hTc, hTd⟩ := h E hE η hη
    refine ⟨d • T, fun z => ?_⟩
    have hn : ‖(d • T) z‖ = d * ‖T z‖ := by
      rw [LinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hd]
    rw [hn]
    refine ⟨hTd z, ?_⟩
    calc d * ‖T z‖ ≤ d * (c * ‖z‖) := mul_le_mul_of_nonneg_left (hTc z) hd
      _ = c * d * ‖z‖ := by ring
      _ ≤ (1 + η) * ‖z‖ := mul_le_mul_of_nonneg_right hcd.le (norm_nonneg z)
  · intro h E hE η hη
    obtain ⟨T, hinj, hT⟩ := fr_lib_half h E hE η hη
    exact ⟨T, hinj, 1 + η / 2, 1, by linarith, zero_le_one, by linarith,
      fun z => (hT z).2, fun z => by simpa using (hT z).1⟩

theorem closure_A_naor : type_of% @ReaderA.reading_markov_naor := by
  intro X _ _ _ ⟨p, hp, hM⟩
  obtain ⟨N, hUS⟩ := us_of_markov ⟨p, hp, (A_type p).1 hM⟩
  obtain ⟨-, h0, hadd, hsmul, a, b, ha, hb, hab⟩ := norm_of_equivalentNorm N
  refine ⟨N.p, ⟨⟨fun x => ⟨h0 x, fun h => by rw [h, map_zero]⟩, hadd, hsmul⟩, a, b, ha, hb, hab⟩,
    fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hUS ε hε
  exact ⟨δ, hδ, fun τ hτ hτδ x y hx hy => by linarith [h τ hτ hτδ x y hx hy]⟩

theorem closure_A_james_enflo : type_of% @ReaderA.reading_superreflexive_characterization := by
  intro X _ _ _
  rw [show (∃ N : X → ℝ, ReaderA.IsEquivNorm N ∧ ReaderA.IsUniformlyConvexNorm N) ↔ _ from A_super,
    hasEquivalentUCNorm_iff_reflexive_finitelyRepresentable]
  exact ⟨fun h Y _ _ _ hY => h Y (A_fr.1 hY), fun h Y _ _ _ hY => h Y (A_fr.2 hY)⟩

/-! ### Reader B -/

theorem B_fr {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ReaderB.FinitelyRepresentable Y X ↔ FinitelyRepresentable Y X := by
  constructor
  · intro h E hE η hη
    obtain ⟨T, -, m, M, hm, hM, hb⟩ := h E hE η hη
    exact fr_lib_of_bounds T m M hm hM hb
  · intro h E hE η hη
    obtain ⟨T, hinj, hT⟩ := fr_lib_half h E hE η hη
    exact ⟨T, hinj, 1, 1 + η / 2, one_pos, by linarith, fun z => ⟨by simpa using (hT z).1, (hT z).2⟩⟩

/-- Every universe: the library's Markov-type and renorming theorems are universe-polymorphic in `X`. -/
theorem closure_B_naor_smooth : type_of% @ReaderB.reading_markov_naor_smooth := by
  intro X _ _ _ ⟨p, K, hp, hM⟩
  obtain ⟨N, hUS⟩ := us_of_markov ⟨p, hp, K, (B_type p K).1 hM⟩
  obtain ⟨-, h0, hadd, hsmul, a, b, ha, hb, hab⟩ := norm_of_equivalentNorm N
  exact ⟨N.p, ⟨⟨hadd, hsmul, h0⟩, a, b, ha, hb, hab⟩, hUS⟩

/-- At universe 0 only: the library's converse direction quantifies over `Z : Type`; reader B's over `Y : Type u`. -/
theorem closure_B_james_enflo : type_of% @ReaderB.reading_markov_james_enflo.{0} := by
  intro X _ _ _
  rw [B_super, hasEquivalentUCNorm_iff_reflexive_finitelyRepresentable]
  exact ⟨fun h Y _ _ _ hY => h Y (B_fr.1 hY), fun h Y _ _ _ hY => h Y (B_fr.2 hY)⟩

/-! ### Reader B at every universe: transport along `ULift` -/

/-- Finite representability transported along a linear isometry equivalence. -/
theorem fr_lib_congr {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z] (e : Y ≃ₗᵢ[ℝ] Z)
    (h : FinitelyRepresentable Z X) : FinitelyRepresentable Y X := by
  intro E _ η hη
  let φ := e.toLinearEquiv.submoduleMap E
  haveI : FiniteDimensional ℝ (E.map (e.toLinearEquiv : Y →ₗ[ℝ] Z)) := LinearEquiv.finiteDimensional φ
  obtain ⟨T, hT⟩ := h (E.map (e.toLinearEquiv : Y →ₗ[ℝ] Z)) η hη
  refine ⟨T.comp φ.toLinearMap, fun z => ?_⟩
  have hz : ‖φ z‖ = ‖z‖ := by
    show ‖((φ z : E.map (e.toLinearEquiv : Y →ₗ[ℝ] Z)) : Z)‖ = ‖(z : Y)‖
    rw [LinearEquiv.submoduleMap_apply]
    exact e.norm_map z
  have := hT (φ z)
  rw [hz] at this
  exact this

/-- Reflexivity transported along a linear isometry equivalence. -/
theorem refl_congr {Y Z : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] (e : Y ≃ₗᵢ[ℝ] Z) (h : CanonicallyReflexive Y) : CanonicallyReflexive Z := by
  intro φ
  let P : StrongDual ℝ Y →L[ℝ] StrongDual ℝ Z :=
    (ContinuousLinearMap.compL ℝ Z Y ℝ).flip (e.symm.toContinuousLinearEquiv : Z →L[ℝ] Y)
  obtain ⟨y, hy⟩ := h (φ.comp P)
  refine ⟨e y, ?_⟩
  ext g
  rw [NormedSpace.dual_def]
  have key := congrArg (fun F => F (g.comp (e.toContinuousLinearEquiv : Y →L[ℝ] Z))) hy
  calc g (e y) = (NormedSpace.inclusionInDoubleDual ℝ Y y) (g.comp (e.toContinuousLinearEquiv : Y →L[ℝ] Z)) :=
        rfl
    _ = (φ.comp P) (g.comp (e.toContinuousLinearEquiv : Y →L[ℝ] Z)) := key
    _ = φ g := by
        show φ (P _) = φ g
        congr 1
        ext w
        simp [P]

/-- Reader B's James–Enflo characterization for `X : Type u`, every `u`: the converse direction applies reader B's
hypothesis to `ULift.{u} Z` for each `Z : Type` the library quantifies over. -/
theorem closure_B_james_enflo_univ : type_of% @ReaderB.reading_markov_james_enflo.{u} := by
  intro X _ _ _
  rw [B_super]
  constructor
  · intro h Y _ _ _ hY
    exact h.canonicallyReflexive_of_finitelyRepresentable (B_fr.1 hY)
  · intro h
    refine hasEquivalentUCNorm_of_reflexive_finitelyRepresentable fun Z _ _ _ hZ => ?_
    have hY : ReaderB.FinitelyRepresentable (ULift.{u} Z) X :=
      B_fr.2 (fr_lib_congr (LinearIsometryEquiv.ulift ℝ Z) hZ)
    exact refl_congr (LinearIsometryEquiv.ulift ℝ Z) (h (ULift.{u} Z) hY)

/-! ### Reader C -/

theorem C_fr {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] :
    ReaderC.IsFinRepresentable Y X ↔ FinitelyRepresentable Y X := by
  constructor
  · intro h E hE η hη
    obtain ⟨T, -, a, b, ha, -, hab, hb⟩ := h E hE η hη
    exact fr_lib_of_bounds T a b ha hab hb
  · intro h E hE η hη
    obtain ⟨T, hinj, hT⟩ := fr_lib_half h E hE η hη
    exact ⟨T, hinj, 1, 1 + η / 2, one_pos, by linarith, by linarith,
      fun z => ⟨by simpa using (hT z).1, (hT z).2⟩⟩

theorem closure_C_naor : type_of% @ReaderC.reading_O101_naor_question := by
  intro X _ _ _ ⟨p, hp, K, hM⟩
  obtain ⟨N, hUS⟩ := us_of_markov ⟨p, hp, K, (C_type p K).1 hM⟩
  obtain ⟨hnn, h0, hadd, hsmul, a, b, ha, hb, hab⟩ := norm_of_equivalentNorm N
  refine ⟨N.p, ⟨hnn, h0, hadd, hsmul⟩, ⟨a, b, ha, hb, hab⟩, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, h⟩ := hUS ε hε
  refine ⟨δ / 2, by linarith, fun τ hτ hτδ x y hx hy => ?_⟩
  by_cases hy0 : N.p y = 0
  · have : y = 0 := h0 y hy0
    subst this
    simp only [add_zero, sub_zero, hx]
    nlinarith
  · have hs : 0 < N.p y := lt_of_le_of_ne (hnn y) (Ne.symm hy0)
    set s := N.p y with hs_def
    have hu : N.p (s⁻¹ • y) = 1 := by
      rw [hsmul, abs_of_pos (inv_pos.2 hs), ← hs_def, inv_mul_cancel₀ hs.ne']
    have hy' : y = s • (s⁻¹ • y) := by rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    have key := h s hs (by linarith) x (s⁻¹ • y) hx hu
    rw [← hy'] at key
    nlinarith

theorem closure_C_james_enflo : type_of% @ReaderC.reading_O101_superreflexive_characterization := by
  intro X _ _ _
  rw [C_super, hasEquivalentUCNorm_iff_reflexive_finitelyRepresentable]
  exact ⟨fun h Y _ _ _ hY => h Y (C_fr.1 hY), fun h Y _ _ _ hY => h Y (C_fr.2 hY)⟩

end Renorm

end TargetO.MarkovRenorm


#print axioms TargetO.MarkovRenorm.closure_A_naor
#print axioms TargetO.MarkovRenorm.closure_A_james_enflo
#print axioms TargetO.MarkovRenorm.closure_B_naor_smooth
#print axioms TargetO.MarkovRenorm.closure_B_james_enflo
#print axioms TargetO.MarkovRenorm.closure_C_naor
#print axioms TargetO.MarkovRenorm.closure_C_james_enflo
#print axioms TargetO.MarkovRenorm.closure_B_james_enflo_univ
