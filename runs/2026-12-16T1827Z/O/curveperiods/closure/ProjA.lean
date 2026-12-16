import Mathlib
import Readings.CurveA
import ComparatorChallenges.CurvePeriodSubspace
import Closure.CurveSubspaceA
import Closure.CurveLocalA
import Closure.CurveHeightA

/-!
# Reader A's claim 5 (projective subspace) from the frozen statement (run 2026-12-16T1827Z, row O175)

Reader A: `runs/2026-12-16T1227Z/O/curveperiods/A/reading.lean`, `reading_subspace_projective`.
Frozen: `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`.
Ingredients: `TargetO.CurveSubspaceA.F_le` (reader A's `F` ≤ `curvePeriodField`), `Closure.CurveLocalA`
(an inducing embedding is a frozen `τ`: prime, norm `finiteAbs`, degree `localDegree`), `Closure.CurveHeightA`
(heights; reader A's `≤` against the frozen `<`: apply the frozen statement with `ε / 2` and add the finitely
many proper subspaces that hold the points of height one).
-/

namespace TargetO.CurveProjA

open NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence.CurvePeriods (FinitePrime primeBelow localDegree finiteAbs logHeight)

/-- `rpow` by a nonnegative exponent commutes with a finite nonempty `⨆` of nonnegative reals. -/
lemma iSup_rpow {n : ℕ} [NeZero n] (f : Fin n → ℝ) (hf : ∀ j, 0 ≤ f j) {r : ℝ} (hr : 0 ≤ r) :
    (⨆ j, f j ^ r) = (⨆ j, f j) ^ r := by
  obtain ⟨j0, hj0⟩ := exists_eq_ciSup_of_finite (f := f)
  apply le_antisymm
  · exact ciSup_le fun j => Real.rpow_le_rpow (hf j) (le_ciSup (Set.finite_range f).bddAbove j) hr
  · rw [← hj0]
    exact le_ciSup (f := fun j => f j ^ r) (Set.finite_range _).bddAbove j0

/-- Transport an embedding and a matrix along an equality of primes. -/
lemma transport {K : Type} [Field K] {n : ℕ} {a b : Nat.Primes} (h : a = b)
    (σ : K →+* PadicAlgCl (a : ℕ)) (L : Fin n → Fin n → PadicAlgCl (a : ℕ)) :
    ∃ (τ : K →+* PadicAlgCl (b : ℕ)) (B : Matrix (Fin n) (Fin n) (PadicAlgCl (b : ℕ))),
      (∀ x, ‖τ x‖ = ‖σ x‖) ∧
      (LinearIndependent (PadicAlgCl (a : ℕ)) L → LinearIndependent (PadicAlgCl (b : ℕ)) B.row) ∧
      ((∀ i j, IsAlgebraic ℚ (L i j)) → ∀ i j, IsAlgebraic ℚ (B i j)) ∧
      ∀ (x : Fin n → K) i, ‖B.mulVec (fun j => τ (x j)) i‖ = ‖∑ j, L i j * σ (x j)‖ := by
  subst h
  exact ⟨σ, Matrix.of L, fun _ => rfl, fun h => h, fun h => h, fun x i => rfl⟩

theorem proj_closes_A
    (h : type_of% @OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace) :
    type_of% @ReaderCurveA.reading_subspace_projective := by
  intro K _ _ n hn σinf hσinf Linf hLinfF hLinf S p σ hσ Lf hLfAlg hLf ε hε
  have : NeZero n := ⟨by omega⟩
  have hq : ∀ v : S, p v.val = primeBelow v.val := fun v =>
    TargetO.CurveLocalA.induces_prime v.val (p v.val) (σ v.val) (hσ v.val v.2)
  choose τ B hτn hBli hBalg hBmul using fun v : S => transport (hq v) (σ v.val) (Lf v.val)
  have hσnorm : ∀ v ∈ S, ∀ y, ‖σ v y‖ = finiteAbs v y := fun v hv y =>
    TargetO.CurveLocalA.induces_norm v (p v) (σ v) (hσ v hv) y
  have hσinf' : ∀ (w : InfinitePlace K) (y : K), ‖σinf w y‖ = w.val y := by
    intro w y
    have := InfinitePlace.apply (σinf w) y
    rw [hσinf w] at this
    exact this.symm
  obtain ⟨U, hU, hUx⟩ := h S (Fin n) (by simpa using hn) σinf τ hσinf'
    (fun v y => by rw [hτn]; exact hσnorm v.val v.2 y)
    (fun w => Matrix.of (Linf w)) B hLinf (fun v => hBli v (hLf v.val v.2))
    (fun w i j => TargetO.CurveSubspaceA.F_le (hLinfF w i j))
    (fun v => hBalg v (hLfAlg v.val v.2)) (ε / 2) (by positivity)
  obtain ⟨T₀, hT₀, hT₀x⟩ := TargetO.CurveHeightA.height_one_finite (K := K) n hn
  classical
  refine ⟨U ∪ T₀, fun W hW => ?_, ?_⟩
  · rcases Finset.mem_union.1 hW with hW | hW
    · exact hU W hW
    · exact hT₀ W hW
  intro x hx0 hle
  by_cases hH : ReaderCurveA.height K x ≤ 1
  · obtain ⟨t, ht, hxt⟩ := hT₀x x hx0 hH
    exact ⟨t, Finset.mem_union_right _ ht, hxt⟩
  rw [not_le] at hH
  have hD : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  refine (hUx x hx0 ?_).imp fun W ⟨hW, hxW⟩ => ⟨Finset.mem_union_left _ hW, hxW⟩
  -- the frozen left side equals reader A's left side
  have hinf : ∀ w : InfinitePlace K, ∀ i : Fin n,
      (‖(Matrix.of (Linf w)).mulVec (fun j => σinf w (x j)) i‖ / (⨆ j, w.val (x j))) ^
          ((w.mult : ℝ) / Module.finrank ℚ K) =
        ReaderCurveA.infAbs K w (∑ j, Linf w i j * σinf w (x j)) /
          ⨆ k, ReaderCurveA.infAbs K w (σinf w (x k)) := by
    intro w i
    have hr : (0 : ℝ) ≤ (w.mult : ℝ) / Module.finrank ℚ K := by positivity
    unfold ReaderCurveA.infAbs
    rw [iSup_rpow (fun k => ‖σinf w (x k)‖) (fun _ => norm_nonneg _) hr,
      Real.div_rpow (norm_nonneg _) (Real.iSup_nonneg fun _ => (w.val.nonneg _)) _]
    simp only [hσinf']
    rfl
  have hfin : ∀ v : S, ∀ i : Fin n,
      (‖(B v).mulVec (fun j => τ v (x j)) i‖ / (⨆ j, finiteAbs v.val (x j))) ^
          ((localDegree v.val : ℝ) / Module.finrank ℚ K) =
        ReaderCurveA.finAbs K (σ v.val) (∑ j, Lf v.val i j * σ v.val (x j)) /
          ⨆ k, ReaderCurveA.finAbs K (σ v.val) (σ v.val (x k)) := by
    intro v i
    have hr : (0 : ℝ) ≤ (localDegree v.val : ℝ) / Module.finrank ℚ K := by positivity
    unfold ReaderCurveA.finAbs
    rw [TargetO.CurveLocalA.induces_deg v.val (p v.val) (σ v.val) (hσ v.val v.2),
      iSup_rpow (fun k => ‖σ v.val (x k)‖) (fun _ => norm_nonneg _) hr, hBmul]
    simp only [← hσnorm v.val v.2]
    rw [Real.div_rpow (norm_nonneg _) (Real.iSup_nonneg fun _ => norm_nonneg _) _]
  have hlhs :
      (∏ v : InfinitePlace K, ∏ i, (‖(Matrix.of (Linf v)).mulVec (fun j => σinf v (x j)) i‖ /
          (⨆ j, v.val (x j))) ^ ((v.mult : ℝ) / Module.finrank ℚ K)) *
        (∏ v : S, ∏ i, (‖(B v).mulVec (fun j => τ v (x j)) i‖ /
          (⨆ j, finiteAbs v.val (x j))) ^ ((localDegree v.val : ℝ) / Module.finrank ℚ K)) =
      (∏ w : InfinitePlace K, ∏ i,
            ReaderCurveA.infAbs K w (∑ j, Linf w i j * σinf w (x j)) /
              ⨆ k, ReaderCurveA.infAbs K w (σinf w (x k))) *
          (∏ v ∈ S, ∏ i,
            ReaderCurveA.finAbs K (σ v) (∑ j, Lf v i j * σ v (x j)) /
              ⨆ k, ReaderCurveA.finAbs K (σ v) (σ v (x k))) := by
    congr 1
    · exact Finset.prod_congr rfl fun w _ => Finset.prod_congr rfl fun i _ => hinf w i
    · rw [← Finset.prod_coe_sort S]
      exact Finset.prod_congr rfl fun v _ => Finset.prod_congr rfl fun i _ => hfin v i
  rw [hlhs]
  refine lt_of_le_of_lt hle ?_
  have hlog : Real.log (ReaderCurveA.height K x) = logHeight x := by
    rw [TargetO.CurveHeightA.height_eq_exp x hx0, Real.log_exp]
  calc ReaderCurveA.height K x ^ (-(n : ℝ) - ε)
      < ReaderCurveA.height K x ^ (-(n : ℝ) - ε / 2) :=
        Real.rpow_lt_rpow_of_exponent_lt hH (by linarith)
    _ = Real.exp (-(Fintype.card (Fin n) + ε / 2) * logHeight x) := by
        rw [Real.rpow_def_of_pos (by linarith), hlog, Fintype.card_fin]
        congr 1
        ring

end TargetO.CurveProjA

#print axioms TargetO.CurveProjA.proj_closes_A
