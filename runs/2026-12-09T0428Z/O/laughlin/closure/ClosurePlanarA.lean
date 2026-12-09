import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinPlanar

-- Run 2026-12-09T0428Z: the "not done here" steps below were made unnecessary: `A_plane` is proved in
-- ClosurePlanarAfin.lean through reader B's block reading (ClosurePlanarB.lean).
/-! # Target O, Laughlin family: reader A's planar pair projector is OpenAI's `∑_p |v_p⟩⟨v_p|`
(run 2026-12-09T0428Z).

Reader A (`A/reading.lean`, namespace `ReaderLA`) defines the planar `P^{(1)}_{ij}` on the homogeneous block
`PBlock N L` (configurations `x : Fin N → Fin (L+1)`, `∑ x = L`, basis `∏ z_k^{x_k}/√(x_k!)`) as the orthogonal
projector onto the eigenvalue-one eigenspace of `w∂_w = (z_i - z_j)(∂_i - ∂_j)/2` (`relDeg`), from the degree
definition. OpenAI's frozen `OAI.Laughlin.planar_gap` instead uses the explicit pair vectors
`v_p(a, b) = pairLimitCoefficient p a b`. This file proves that the two agree (fidelity-critical step).

Main results (no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`):
* `planePairProj_eq` / `planePairProj_apply`: for `i ≠ j`, reader A's `planePairProj i j` is the explicit kernel
  `(Pψ)(y) = ∑_{x agreeing with y off {i,j}} ∑_{p<L} v_p(y_i, y_j) v_p(x_i, x_j) ψ(x)`, i.e. `∑_p |v_p⟩⟨v_p|` on
  sites `i, j` tensored with the identity on the others; `HPlane_eq`: reader A's `HPlane` is the sum of these.
* `mem_eigenspace_iff`: the eigenspace of `w∂_w` (eigenvalue one) is the fixed space of that kernel.
* `two_site_eigenspace`, `vTwo_norm`: for two sites and `L ≥ 1`, the eigenspace is the line spanned by
  OpenAI's unit vector `v_{L-1}`.
Route (the planar analogue of `PairSpin.lean`): on each pair sector `x_i + x_j = s` (`mv`, `sum_rest`), `w∂_w` is
tridiagonal (`relDeg_mulVec`); the sector vector `F(a,b) = v_{a+b-1}(a,b)` satisfies the eigen-equation
(`F_eig`, from `F = κ_p (a-b)/√(a! b!)` and `hopfac`), is normalized (`F_sum_sq`, via `∑ (m-2a)² C(m,a) = m 2^m`),
and any eigenvector along a sector is determined by its value at `a = 0` (`SliceEq.eq_zero`, recursion
`a ↦ a+1` with nonzero off-diagonal `√((a+1)b)`). Hence the kernel `Kmat` has range in the eigenspace
(`Kmat_eig`) and fixes it (`Kmat_fix`); `Kmat` is Hermitian, so it is the orthogonal projector
(`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`).

NOT DONE HERE (what remains for `A_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLA.reading_cor_plane)`):
1. The tensor-to-wedge dictionary on Bargmann blocks: every `ψ ∈ PAlt N L` is `Φ φ` with
   `(Φ φ)(x) = eps(x) φ(image x)` for `φ` on `{S : Finset (Fin (L+1)) // S.card = N ∧ ∑ S = L}` (the planar
   analogue of `psiOf`/`antisymm_eq_psiOf` in `ClosureFockAB.lean`; the sum constraint `∑ x = L` becomes `wt S = L`).
2. The operator identity `HPlane (Φ φ) = Φ (planarBlock N L φ)` (reader C's block matrix): from `planePairProj_apply`
   by the pair-amplitude computation of `ClosureFockAB.lean` (`amp_normSq`, `pair_term`, `energy_psiOf`,
   polarization, `Hsph_antisymm`), with `pairLimitCoefficient` in place of the sphere `pairCoefficient` and
   `planarPairMatrix_eq` of `ClosurePlanar.lean` identifying the frozen pair matrices with reader C's `B_{p+1}`.
3. Then `OpLE (PAlt N L) (γ* • HPlane) (HPlane ∘ HPlane)` is `N!` times reader C's block quadratic form, so
   `ClosurePlanar.C_plane_iff` gives the equivalence with the frozen `planar_gap`.
-/

open scoped Matrix ComplexOrder InnerProductSpace
open Finset

noncomputable section

namespace TargetO.LaughlinPlanarA

open ReaderLA

/-! ## Configurations of a block seen from a pair of sites `(i, j)` -/

section Pair

variable {N L : ℕ} {i j : Fin N}

theorem sum_split (hij : i ≠ j) (f : Fin N → ℕ) :
    ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
  rw [← Finset.add_sum_erase univ f (mem_univ i),
    ← Finset.add_sum_erase (univ.erase i) f (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  ring

/-- `x` and `y` agree away from the sites `i, j`. -/
def Rest (i j : Fin N) (x y : PCfg N L) : Prop := ∀ k, k ≠ i → k ≠ j → x.1 k = y.1 k

instance (i j : Fin N) (x y : PCfg N L) : Decidable (Rest i j x y) := by
  unfold Rest; infer_instance

theorem Rest.symm {x y : PCfg N L} (h : Rest i j x y) : Rest i j y x :=
  fun k h1 h2 => (h k h1 h2).symm

theorem Rest.trans {x y z : PCfg N L} (h : Rest i j x y) (h' : Rest i j y z) : Rest i j x z :=
  fun k h1 h2 => (h k h1 h2).trans (h' k h1 h2)

theorem rest_sum {x y : PCfg N L} (h : Rest i j x y) :
    ∑ k ∈ (univ.erase i).erase j, (x.1 k : ℕ) = ∑ k ∈ (univ.erase i).erase j, (y.1 k : ℕ) := by
  refine Finset.sum_congr rfl fun k hk => ?_
  simp only [mem_erase, mem_univ, and_true] at hk
  rw [h k hk.2 hk.1]

/-- Total degree of the pair `(i, j)`. -/
def sw (i j : Fin N) (y : PCfg N L) : ℕ := (y.1 i : ℕ) + y.1 j

theorem pair_eq (hij : i ≠ j) {x y : PCfg N L} (h : Rest i j x y) : sw i j x = sw i j y := by
  have hx := x.2
  have hy := y.2
  rw [sum_split hij] at hx hy
  have := rest_sum h
  unfold sw
  omega

theorem pair_le (hij : i ≠ j) (y : PCfg N L) : sw i j y ≤ L := by
  have hy := y.2
  rw [sum_split hij] at hy
  unfold sw
  omega

theorem ext_rest (hij : i ≠ j) {x y : PCfg N L} (h : Rest i j x y) (hi : (x.1 i : ℕ) = y.1 i) :
    x = y := by
  have hs := pair_eq hij h
  unfold sw at hs
  apply Subtype.ext
  funext k
  by_cases hki : k = i
  · subst hki; exact Fin.ext hi
  by_cases hkj : k = j
  · subst hkj; exact Fin.ext (by omega)
  exact h k hki hkj

/-- Move inside the pair sector: `y` with `(y_i, y_j)` replaced by `(t, s - t)` (`t` capped at `s`). -/
def mvFun (hij : i ≠ j) (y : PCfg N L) (t : ℕ) : Fin N → Fin (L + 1) :=
  Function.update (Function.update y.1 i
      ⟨min t (sw i j y), Nat.lt_succ_of_le (le_trans (Nat.min_le_right _ _) (pair_le hij y))⟩) j
    ⟨sw i j y - min t (sw i j y), Nat.lt_succ_of_le (le_trans (Nat.sub_le _ _) (pair_le hij y))⟩

theorem mvFun_i (hij : i ≠ j) (y : PCfg N L) (t : ℕ) :
    ((mvFun hij y t i : Fin (L + 1)) : ℕ) = min t (sw i j y) := by
  simp [mvFun, Function.update_of_ne hij]

theorem mvFun_j (hij : i ≠ j) (y : PCfg N L) (t : ℕ) :
    ((mvFun hij y t j : Fin (L + 1)) : ℕ) = sw i j y - min t (sw i j y) := by
  simp [mvFun]

theorem mvFun_k (hij : i ≠ j) (y : PCfg N L) (t : ℕ) {k : Fin N} (hki : k ≠ i) (hkj : k ≠ j) :
    mvFun hij y t k = y.1 k := by
  simp [mvFun, Function.update_of_ne hki, Function.update_of_ne hkj]

theorem mvFun_sum (hij : i ≠ j) (y : PCfg N L) (t : ℕ) :
    ∑ k, ((mvFun hij y t k : Fin (L + 1)) : ℕ) = L := by
  have hy := y.2
  rw [sum_split hij] at hy ⊢
  rw [mvFun_i, mvFun_j]
  have hr : ∑ k ∈ (univ.erase i).erase j, ((mvFun hij y t k : Fin (L + 1)) : ℕ) =
      ∑ k ∈ (univ.erase i).erase j, (y.1 k : ℕ) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mem_erase, mem_univ, and_true] at hk
    rw [mvFun_k hij y t hk.2 hk.1]
  have hm := Nat.min_le_right t (sw i j y)
  unfold sw at hm ⊢
  omega

def mv (hij : i ≠ j) (y : PCfg N L) (t : ℕ) : PCfg N L := ⟨mvFun hij y t, mvFun_sum hij y t⟩

theorem mv_i (hij : i ≠ j) (y : PCfg N L) (t : ℕ) :
    (((mv hij y t).1 i : Fin (L + 1)) : ℕ) = min t (sw i j y) := mvFun_i hij y t

theorem mv_j (hij : i ≠ j) (y : PCfg N L) (t : ℕ) :
    (((mv hij y t).1 j : Fin (L + 1)) : ℕ) = sw i j y - min t (sw i j y) := mvFun_j hij y t

theorem mv_rest (hij : i ≠ j) (y : PCfg N L) (t : ℕ) : Rest i j (mv hij y t) y :=
  fun _ h1 h2 => mvFun_k hij y t h1 h2

theorem sw_mv (hij : i ≠ j) (y : PCfg N L) (t : ℕ) : sw i j (mv hij y t) = sw i j y :=
  pair_eq hij (mv_rest hij y t)

theorem mv_i_le (hij : i ≠ j) (y : PCfg N L) {t : ℕ} (ht : t ≤ sw i j y) :
    (((mv hij y t).1 i : Fin (L + 1)) : ℕ) = t := by
  rw [mv_i, min_eq_left ht]

theorem mv_j_le (hij : i ≠ j) (y : PCfg N L) {t : ℕ} (ht : t ≤ sw i j y) :
    (((mv hij y t).1 j : Fin (L + 1)) : ℕ) = sw i j y - t := by
  rw [mv_j, min_eq_left ht]

theorem i_le_sw (y : PCfg N L) : (y.1 i : ℕ) ≤ sw i j y := Nat.le_add_right _ _

theorem mv_of_rest (hij : i ≠ j) {x y : PCfg N L} (h : Rest i j x y) : mv hij y (x.1 i) = x := by
  refine ext_rest hij ((mv_rest hij y _).trans h.symm) ?_
  rw [mv_i_le hij y (by rw [← pair_eq hij h]; exact i_le_sw x)]

theorem mv_self (hij : i ≠ j) (y : PCfg N L) : mv hij y (y.1 i) = y :=
  mv_of_rest hij (fun _ _ _ => rfl)

theorem mv_mv (hij : i ≠ j) (y : PCfg N L) (t t' : ℕ) : mv hij (mv hij y t) t' = mv hij y t' := by
  refine ext_rest hij ((mv_rest hij _ t').trans ((mv_rest hij y t).trans (mv_rest hij y t').symm)) ?_
  rw [mv_i, mv_i, sw_mv]

theorem sum_rest (hij : i ≠ j) (y : PCfg N L) (g : PCfg N L → ℂ) :
    ∑ x, (if Rest i j x y then g x else 0) = ∑ t ∈ range (sw i j y + 1), g (mv hij y t) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun x => ((x.1 i : Fin (L + 1)) : ℕ)) (fun t => mv hij y t) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx' : Rest i j x y := (Finset.mem_filter.mp hx).2
    rw [Finset.mem_range, ← pair_eq hij hx']
    exact Nat.lt_succ_of_le (i_le_sw x)
  · intro t _
    exact Finset.mem_filter.mpr ⟨mem_univ _, mv_rest hij y t⟩
  · intro x hx
    exact mv_of_rest hij (Finset.mem_filter.mp hx).2
  · intro t ht
    exact mv_i_le hij y (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))
  · intro x hx
    rw [mv_of_rest hij (Finset.mem_filter.mp hx).2]

end Pair

/-! ## Reader A's `hop` and `relDeg` on a vector -/

section Hop

variable {N L : ℕ} {i j : Fin N}

theorem hop_diag_mulVec (v : PCfg N L → ℂ) (y : PCfg N L) :
    (hop (L := L) i i *ᵥ v) y = (((y.1 i : Fin (L + 1)) : ℕ) : ℂ) * v y := by
  simp only [Matrix.mulVec, dotProduct, hop, if_true]
  rw [Finset.sum_eq_single y]
  · simp
  · intro x _ hx
    rw [if_neg (Ne.symm hx), zero_mul]
  · simp

theorem hop_mulVec (hij : i ≠ j) (v : PCfg N L → ℂ) (y z : PCfg N L)
    (hz : ((z.1 i : Fin (L + 1)) : ℕ) + 1 = y.1 i) (hr : Rest i j z y) :
    (hop i j *ᵥ v) y =
      ((Real.sqrt ((((y.1 j : Fin (L + 1)) : ℕ) + 1 : ℝ) * (((y.1 i : Fin (L + 1)) : ℕ) : ℝ)) : ℝ) : ℂ) *
        v z := by
  have hs := pair_eq hij hr
  unfold sw at hs
  have hzj : ((z.1 j : Fin (L + 1)) : ℕ) = (y.1 j : ℕ) + 1 := by omega
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single z]
  · unfold hop
    rw [if_neg hij, if_pos ⟨hzj, hz.symm, fun k h1 h2 => (hr k h1 h2).symm⟩, hzj]
    push_cast
    rfl
  · intro x _ hx
    unfold hop
    rw [if_neg hij, if_neg, zero_mul]
    rintro ⟨h1, h2, h3⟩
    apply hx
    refine ext_rest hij (fun k k1 k2 => (h3 k k1 k2).symm.trans (hr k k1 k2).symm) ?_
    omega
  · simp

theorem hop_mulVec_zero (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L)
    (hy : ((y.1 i : Fin (L + 1)) : ℕ) = 0) : (hop i j *ᵥ v) y = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold hop
  rw [if_neg hij, if_neg, zero_mul]
  rintro ⟨_, h2, _⟩
  omega

/-- `w∂_w` on a vector, in terms of the two neighbours of `y` inside its pair sector. -/
theorem relDeg_mulVec (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) :
    (relDeg i j *ᵥ v) y = (1 / 2 : ℂ) * (((sw i j y : ℕ) : ℂ) * v y
      - (if 1 ≤ ((y.1 i : Fin (L + 1)) : ℕ) then
          ((Real.sqrt ((((y.1 j : Fin (L + 1)) : ℕ) + 1 : ℝ) * (((y.1 i : Fin (L + 1)) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v (mv hij y ((y.1 i : ℕ) - 1)) else 0)
      - (if 1 ≤ ((y.1 j : Fin (L + 1)) : ℕ) then
          ((Real.sqrt ((((y.1 i : Fin (L + 1)) : ℕ) + 1 : ℝ) * (((y.1 j : Fin (L + 1)) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v (mv hij y ((y.1 i : ℕ) + 1)) else 0)) := by
  unfold relDeg
  rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.sub_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply, hop_diag_mulVec]
  have e1 : (hop i j *ᵥ v) y = (if 1 ≤ ((y.1 i : Fin (L + 1)) : ℕ) then
          ((Real.sqrt ((((y.1 j : Fin (L + 1)) : ℕ) + 1 : ℝ) * (((y.1 i : Fin (L + 1)) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v (mv hij y ((y.1 i : ℕ) - 1)) else 0) := by
    split_ifs with h
    · refine hop_mulVec hij v y _ ?_ (mv_rest hij y _)
      rw [mv_i_le hij y (le_trans (Nat.sub_le _ _) (i_le_sw y))]
      omega
    · exact hop_mulVec_zero hij v y (by omega)
  have e2 : (hop j i *ᵥ v) y = (if 1 ≤ ((y.1 j : Fin (L + 1)) : ℕ) then
          ((Real.sqrt ((((y.1 i : Fin (L + 1)) : ℕ) + 1 : ℝ) * (((y.1 j : Fin (L + 1)) : ℕ) : ℝ)) : ℝ) : ℂ) *
            v (mv hij y ((y.1 i : ℕ) + 1)) else 0) := by
    split_ifs with h
    · refine hop_mulVec hij.symm v y _ ?_ (fun k h1 h2 => mv_rest hij y _ k h2 h1)
      have hle : (y.1 i : ℕ) + 1 ≤ sw i j y := by unfold sw; omega
      rw [mv_j_le hij y hle]
      unfold sw
      omega
    · exact hop_mulVec_zero hij.symm v y (by omega)
  rw [e1, e2]
  unfold sw
  push_cast
  ring

end Hop

/-! ## The sector vector `F(a, b) = v_{a+b-1}(a, b)` (OpenAI's `pairLimitCoefficient`) -/

section Coef

/-- OpenAI's pair coefficient in the sector of total degree `a + b` (zero for `a + b = 0`). -/
def F (a b : ℕ) : ℝ := OAI.Laughlin.pairLimitCoefficient (a + b - 1) a b

def kap (p : ℕ) : ℝ := Real.sqrt ((p.factorial : ℝ) / 2 ^ p) / Real.sqrt 2

theorem kap_pos (p : ℕ) : 0 < kap p := by
  unfold kap; positivity

theorem F_eq (p a b : ℕ) (h : a + b = p + 1) :
    F a b = kap p * (((a : ℝ) - b) / Real.sqrt ((a.factorial : ℝ) * b.factorial)) := by
  unfold F OAI.Laughlin.pairLimitCoefficient kap
  rw [show a + b - 1 = p by omega, if_pos h]
  have e : (p.factorial : ℝ) / (((2 : ℕ) : ℝ) ^ p * a.factorial * b.factorial) =
      (p.factorial : ℝ) / 2 ^ p / (a.factorial * b.factorial) := by
    push_cast; rw [mul_assoc, div_mul_eq_div_div]
  rw [e, Real.sqrt_div (by positivity)]
  push_cast
  ring

theorem F_zero_zero : F 0 0 = 0 := by
  unfold F OAI.Laughlin.pairLimitCoefficient; simp

theorem F_zero_ne (s : ℕ) (hs : 1 ≤ s) : F 0 s ≠ 0 := by
  obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
  rw [F_eq p 0 (p + 1) (by omega)]
  have h1 := kap_pos p
  have h2 : 0 < Real.sqrt (((0 : ℕ).factorial : ℝ) * ((p + 1).factorial : ℝ)) := by positivity
  have h3 : ((0 : ℕ) : ℝ) - ((p + 1 : ℕ) : ℝ) ≠ 0 := by push_cast; linarith
  exact mul_ne_zero h1.ne' (div_ne_zero h3 h2.ne')

theorem hopfac (a b : ℕ) :
    Real.sqrt (((b : ℝ) + 1) * ((a : ℝ) + 1)) / Real.sqrt ((a.factorial : ℝ) * (b + 1).factorial) =
      ((a : ℝ) + 1) / Real.sqrt (((a + 1).factorial : ℝ) * b.factorial) := by
  have hD : (0 : ℝ) < a.factorial * b.factorial := by positivity
  have e1 : ((a.factorial : ℝ) * (b + 1).factorial) = ((b : ℝ) + 1) * (a.factorial * b.factorial) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have e2 : (((a + 1).factorial : ℝ) * b.factorial) = ((a : ℝ) + 1) * (a.factorial * b.factorial) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have s1 : Real.sqrt (((b : ℝ) + 1) * ((a : ℝ) + 1)) = Real.sqrt ((b : ℝ) + 1) * Real.sqrt ((a : ℝ) + 1) :=
    Real.sqrt_mul (by positivity) _
  have s2 : Real.sqrt (((b : ℝ) + 1) * (a.factorial * b.factorial)) =
      Real.sqrt ((b : ℝ) + 1) * Real.sqrt (a.factorial * b.factorial) := Real.sqrt_mul (by positivity) _
  have s3 : Real.sqrt (((a : ℝ) + 1) * (a.factorial * b.factorial)) =
      Real.sqrt ((a : ℝ) + 1) * Real.sqrt (a.factorial * b.factorial) := Real.sqrt_mul (by positivity) _
  rw [e1, e2, s1, s2, s3]
  have hb : 0 < Real.sqrt ((b : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have ha : 0 < Real.sqrt ((a : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hd := Real.sqrt_pos.mpr hD
  have hsq : Real.sqrt ((a : ℝ) + 1) * Real.sqrt ((a : ℝ) + 1) = (a : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (Real.sqrt ((b : ℝ) + 1) * Real.sqrt (a.factorial * b.factorial)) * hsq

/-- The eigen-equation of `w∂_w` for the sector vector, coordinatewise (eigenvalue one). -/
theorem F_eig (a b : ℕ) :
    ((a + b : ℕ) : ℝ) * F a b
      - (if 1 ≤ a then Real.sqrt (((b : ℝ) + 1) * a) * F (a - 1) (b + 1) else 0)
      - (if 1 ≤ b then Real.sqrt (((a : ℝ) + 1) * b) * F (a + 1) (b - 1) else 0) = 2 * F a b := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [F_zero_zero]
  obtain ⟨p, hp⟩ : ∃ p, a + b = p + 1 := ⟨a + b - 1, by omega⟩
  rw [F_eq p a b hp]
  have T1 : (if 1 ≤ a then Real.sqrt (((b : ℝ) + 1) * a) * F (a - 1) (b + 1) else 0) =
      kap p * (((a : ℝ) - b - 2) * a / Real.sqrt ((a.factorial : ℝ) * b.factorial)) := by
    split_ifs with ha
    · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [show a' + 1 - 1 = a' by omega, F_eq p a' (b + 1) (by omega)]
      have hf := hopfac a' b
      push_cast at hf ⊢
      calc Real.sqrt ((b + 1) * (a' + 1)) * (kap p * ((a' - (b + 1)) / Real.sqrt (a'.factorial * (b + 1).factorial)))
          = kap p * (a' - (b + 1)) * (Real.sqrt ((b + 1) * (a' + 1)) / Real.sqrt (a'.factorial * (b + 1).factorial)) := by ring
        _ = _ := by rw [hopfac]; ring
    · obtain rfl : a = 0 := by omega
      simp
  have T2 : (if 1 ≤ b then Real.sqrt (((a : ℝ) + 1) * b) * F (a + 1) (b - 1) else 0) =
      kap p * (((a : ℝ) - b + 2) * b / Real.sqrt ((a.factorial : ℝ) * b.factorial)) := by
    split_ifs with hb
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      rw [show b' + 1 - 1 = b' by omega, F_eq p (a + 1) b' (by omega)]
      push_cast
      have hf := hopfac b' a
      calc Real.sqrt ((a + 1) * (b' + 1)) * (kap p * ((a + 1 - b') / Real.sqrt ((a + 1).factorial * b'.factorial)))
          = kap p * (a + 1 - b') * (Real.sqrt ((a + 1) * (b' + 1)) / Real.sqrt (b'.factorial * (a + 1).factorial)) := by
            rw [mul_comm ((b'.factorial : ℝ))]; ring
        _ = _ := by rw [hopfac, mul_comm (((b' + 1).factorial : ℝ))]; ring
    · obtain rfl : b = 0 := by omega
      simp
  rw [T1, T2]
  push_cast
  ring

theorem sum_sq_choose (n : ℕ) :
    ∑ a ∈ range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * a) ^ 2 * ((n + 1).choose a : ℝ) =
      ((n : ℝ) + 1) * 2 ^ (n + 1) := by
  have h0 : ∑ a ∈ range (n + 2), ((n + 1).choose a : ℝ) = 2 ^ (n + 1) := by
    exact_mod_cast Nat.sum_range_choose (n + 1)
  have h0' : ∑ a ∈ range (n + 1), (n.choose a : ℝ) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have h1 : ∑ a ∈ range (n + 2), (a : ℝ) * (n + 1).choose a = (n + 1) * 2 ^ n := by
    have := Nat.sum_range_mul_choose (n + 1)
    simp only [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hA : (∑ a ∈ range (n + 1), (a : ℝ) * n.choose a) * 2 = n * 2 ^ n := by
    have := Nat.sum_range_mul_choose n
    have h' : ((∑ a ∈ range (n + 1), a * n.choose a : ℕ) : ℝ) = (n * 2 ^ (n - 1) : ℕ) := by
      rw [this]
    push_cast at h'
    rw [h']
    rcases n with _ | n
    · simp
    · simp [pow_succ]; ring
  have h2 : ∑ a ∈ range (n + 2), (a : ℝ) ^ 2 * (n + 1).choose a =
      (n + 1) * (∑ a ∈ range (n + 1), (a : ℝ) * n.choose a + 2 ^ n) := by
    rw [Finset.sum_range_succ', ← h0', ← Finset.sum_add_distrib, Finset.mul_sum]
    simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e := Nat.add_one_mul_choose_eq n k
    have e' : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      exact_mod_cast e
    push_cast at e' ⊢
    linear_combination (-(k + 1) : ℝ) * e'
  have expand : ∀ a ∈ range (n + 2), (((n + 1 : ℕ) : ℝ) - 2 * a) ^ 2 * ((n + 1).choose a : ℝ) =
      ((n : ℝ) + 1) ^ 2 * ((n + 1).choose a : ℝ) - 4 * ((n : ℝ) + 1) * ((a : ℝ) * (n + 1).choose a) +
        4 * ((a : ℝ) ^ 2 * (n + 1).choose a) := by
    intro a _; push_cast; ring
  rw [Finset.sum_congr rfl expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← Finset.mul_sum, h0, h1, h2]
  linear_combination (2 * ((n : ℝ) + 1)) * hA

theorem F_sq (p t : ℕ) (ht : t ≤ p + 1) :
    F t (p + 1 - t) ^ 2 =
      (((p + 1 : ℕ) : ℝ) - 2 * t) ^ 2 * ((p + 1).choose t : ℝ) / (((p : ℝ) + 1) * 2 ^ (p + 1)) := by
  rw [F_eq p t (p + 1 - t) (by omega)]
  unfold kap
  have hc := Nat.choose_mul_factorial_mul_factorial ht
  rw [Nat.factorial_succ] at hc
  have hc' : ((p + 1).choose t : ℝ) * t.factorial * (p + 1 - t).factorial = ((p : ℝ) + 1) * p.factorial := by
    exact_mod_cast hc
  have hpf : (p.factorial : ℝ) = ((p + 1).choose t : ℝ) * t.factorial * (p + 1 - t).factorial / ((p : ℝ) + 1) := by
    rw [hc']; field_simp
  rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Nat.cast_sub ht, hpf]
  have h1 : (0 : ℝ) < t.factorial := by positivity
  have h2 : (0 : ℝ) < (p + 1 - t).factorial := by positivity
  field_simp
  push_cast
  ring

theorem F_sum_sq (s : ℕ) (hs : 1 ≤ s) : ∑ t ∈ range (s + 1), F t (s - t) ^ 2 = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p, s = p + 1 := ⟨s - 1, by omega⟩
  rw [Finset.sum_congr rfl fun t ht => F_sq p t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)),
    ← Finset.sum_div, sum_sq_choose p]
  have : ((p : ℝ) + 1) * 2 ^ (p + 1) ≠ 0 := by positivity
  exact div_self this

/-- The coordinatewise eigen-equation of `w∂_w` (eigenvalue one) along a sector of total degree `s`. -/
def SliceEq (s : ℕ) (h : ℕ → ℂ) : Prop := ∀ t, t ≤ s →
  2 * h t = (s : ℂ) * h t
    - (if 1 ≤ t then ((Real.sqrt ((((s - t : ℕ) : ℝ) + 1) * (t : ℝ)) : ℝ) : ℂ) * h (t - 1) else 0)
    - (if 1 ≤ s - t then ((Real.sqrt (((t : ℝ) + 1) * ((s - t : ℕ) : ℝ)) : ℝ) : ℂ) * h (t + 1) else 0)

theorem SliceEq.sub_smul {s : ℕ} {g φ : ℕ → ℂ} (hg : SliceEq s g) (hφ : SliceEq s φ) (c : ℂ) :
    SliceEq s (fun t => g t - c * φ t) := by
  intro t ht
  have e1 := hg t ht
  have e2 := hφ t ht
  simp only
  split_ifs at e1 e2 ⊢ <;> linear_combination e1 - c * e2

/-- An eigenvector along a sector vanishing at `t = 0` vanishes (the recursion `t ↦ t + 1`). -/
theorem SliceEq.eq_zero {s : ℕ} {h : ℕ → ℂ} (hE : SliceEq s h) (h0 : h 0 = 0) :
    ∀ t, t ≤ s → h t = 0 := by
  suffices H : ∀ t, t ≤ s → ∀ t', t' ≤ t → h t' = 0 from fun t ht => H t ht t le_rfl
  intro t
  induction t with
  | zero => intro _ t' ht'; rw [Nat.le_zero.mp ht']; exact h0
  | succ t ih =>
    intro ht t' ht'
    have IH := ih (by omega)
    rcases Nat.lt_or_ge t' (t + 1) with hlt | hge
    · exact IH t' (by omega)
    obtain rfl : t' = t + 1 := by omega
    have e := hE t (by omega)
    rw [IH t le_rfl, IH (t - 1) (Nat.sub_le t 1), if_pos (show 1 ≤ s - t by omega)] at e
    simp only [mul_zero, ite_self] at e
    have hc : ((Real.sqrt (((t : ℝ) + 1) * ((s - t : ℕ) : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < ((s - t : ℕ) : ℝ) := by
        have : 0 < s - t := by omega
        exact_mod_cast this
      have hp : (0 : ℝ) < ((t : ℝ) + 1) * ((s - t : ℕ) : ℝ) := mul_pos (by positivity) this
      exact_mod_cast (Real.sqrt_pos.mpr hp).ne'
    have hm : ((Real.sqrt (((t : ℝ) + 1) * ((s - t : ℕ) : ℝ)) : ℝ) : ℂ) * h (t + 1) = 0 := by
      linear_combination e
    exact (mul_eq_zero.mp hm).resolve_left hc

theorem F_slice (s : ℕ) : SliceEq s (fun t => (F t (s - t) : ℂ)) := by
  intro t ht
  have e := F_eig t (s - t)
  rw [show t + (s - t) = s by omega] at e
  have e' := congrArg (fun r : ℝ => (r : ℂ)) e
  simp only at e' ⊢
  by_cases h1 : 1 ≤ t <;> by_cases h2 : 1 ≤ s - t
  · rw [if_pos h1, if_pos h2] at e' ⊢
    rw [show s - t + 1 = s - (t - 1) by omega, show s - t - 1 = s - (t + 1) by omega] at e'
    push_cast at e' ⊢
    linear_combination -e'
  · rw [if_pos h1, if_neg h2] at e' ⊢
    rw [show s - t + 1 = s - (t - 1) by omega] at e'
    push_cast at e' ⊢
    linear_combination -e'
  · rw [if_neg h1, if_pos h2] at e' ⊢
    rw [show s - t - 1 = s - (t + 1) by omega] at e'
    push_cast at e' ⊢
    linear_combination -e'
  · rw [if_neg h1, if_neg h2] at e' ⊢
    push_cast at e' ⊢
    linear_combination -e'

end Coef

/-! ## The `N`-site projector -/

section Proj

variable {N L : ℕ} {i j : Fin N}

/-- The explicit kernel `∑_p |v_p⟩⟨v_p|` at sites `(i, j)` (identity on the other sites). -/
def Kmat (i j : Fin N) : Matrix (PCfg N L) (PCfg N L) ℂ := fun y x =>
  if Rest i j x y then
    ((F (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) * F (x.1 i : Fin (L + 1)) (x.1 j : Fin (L + 1)) : ℝ) : ℂ)
  else 0

theorem Kmat_mulVec (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) :
    (Kmat i j *ᵥ v) y = (F (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) : ℂ) *
      ∑ t ∈ range (sw i j y + 1), (F t (sw i j y - t) : ℂ) * v (mv hij y t) := by
  simp only [Matrix.mulVec, dotProduct, Kmat]
  have h : ∀ x : PCfg N L, (if Rest i j x y then
      ((F (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) * F (x.1 i : Fin (L + 1)) (x.1 j : Fin (L + 1)) : ℝ) : ℂ)
      else 0) * v x = (F (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) : ℂ) *
      (if Rest i j x y then (F (x.1 i : Fin (L + 1)) (x.1 j : Fin (L + 1)) : ℂ) * v x else 0) := by
    intro x; split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun x _ => h x, ← Finset.mul_sum, sum_rest hij]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have ht' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [mv_i_le hij y ht', mv_j_le hij y ht']

theorem Kmat_herm (i j : Fin N) : (Kmat (L := L) i j).IsHermitian := by
  ext y x
  simp only [Matrix.conjTranspose_apply, Kmat]
  by_cases h : Rest i j y x
  · rw [if_pos h, if_pos h.symm, Complex.star_def, Complex.conj_ofReal, mul_comm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), star_zero]

/-- Range: `K v` is an eigenvector of `w∂_w` with eigenvalue one. -/
theorem Kmat_eig (hij : i ≠ j) (v : PCfg N L → ℂ) :
    relDeg i j *ᵥ (Kmat i j *ᵥ v) = Kmat i j *ᵥ v := by
  set A : PCfg N L → ℂ := fun y =>
    ∑ t ∈ range (sw i j y + 1), (F t (sw i j y - t) : ℂ) * v (mv hij y t) with hA
  have hAmv : ∀ y t, A (mv hij y t) = A y := by
    intro y t; simp only [hA, sw_mv, mv_mv]
  have hK : ∀ y, (Kmat i j *ᵥ v) y = (F (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) : ℂ) * A y :=
    fun y => Kmat_mulVec hij v y
  funext y
  rw [relDeg_mulVec hij, hK, hK, hK, hAmv, hAmv]
  have hs : sw i j y = (y.1 i : ℕ) + (y.1 j : ℕ) := rfl
  have e := F_eig (y.1 i : ℕ) (y.1 j : ℕ)
  have e' := congrArg (fun r : ℝ => (r : ℂ)) e
  by_cases h1 : 1 ≤ ((y.1 i : Fin (L + 1)) : ℕ) <;> by_cases h2 : 1 ≤ ((y.1 j : Fin (L + 1)) : ℕ)
  · rw [if_pos h1, if_pos h2] at e' ⊢
    have le1 : (y.1 i : ℕ) - 1 ≤ sw i j y := by omega
    have le2 : (y.1 i : ℕ) + 1 ≤ sw i j y := by omega
    rw [mv_i_le hij y le1, mv_j_le hij y le1, mv_i_le hij y le2, mv_j_le hij y le2,
      show sw i j y - ((y.1 i : ℕ) - 1) = (y.1 j : ℕ) + 1 by omega,
      show sw i j y - ((y.1 i : ℕ) + 1) = (y.1 j : ℕ) - 1 by omega]
    rw [hs]
    push_cast at e' ⊢
    linear_combination (A y / 2) * e'
  · rw [if_pos h1, if_neg h2] at e' ⊢
    have le1 : (y.1 i : ℕ) - 1 ≤ sw i j y := by omega
    rw [mv_i_le hij y le1, mv_j_le hij y le1,
      show sw i j y - ((y.1 i : ℕ) - 1) = (y.1 j : ℕ) + 1 by omega]
    rw [hs]
    push_cast at e' ⊢
    linear_combination (A y / 2) * e'
  · rw [if_neg h1, if_pos h2] at e' ⊢
    have le2 : (y.1 i : ℕ) + 1 ≤ sw i j y := by omega
    rw [mv_i_le hij y le2, mv_j_le hij y le2,
      show sw i j y - ((y.1 i : ℕ) + 1) = (y.1 j : ℕ) - 1 by omega]
    rw [hs]
    push_cast at e' ⊢
    linear_combination (A y / 2) * e'
  · rw [if_neg h1, if_neg h2] at e' ⊢
    rw [hs]
    push_cast at e' ⊢
    linear_combination (A y / 2) * e'

/-- An eigenvector of `w∂_w` (eigenvalue one) satisfies the sector equation on every slice. -/
theorem eig_slice (hij : i ≠ j) (w : PCfg N L → ℂ) (hw : relDeg i j *ᵥ w = w) (y : PCfg N L) :
    SliceEq (sw i j y) (fun t => w (mv hij y t)) := by
  intro t ht
  have e := congrFun hw (mv hij y t)
  rw [relDeg_mulVec hij, mv_i_le hij y ht, mv_j_le hij y ht, sw_mv, mv_mv, mv_mv] at e
  simp only
  linear_combination (-2 : ℂ) * e

/-- Uniqueness: an eigenvector of `w∂_w` (eigenvalue one) is fixed by `K`. -/
theorem Kmat_fix (hij : i ≠ j) (w : PCfg N L → ℂ) (hw : relDeg i j *ᵥ w = w) :
    Kmat i j *ᵥ w = w := by
  funext y
  rw [Kmat_mulVec hij]
  have hE := eig_slice hij w hw y
  have hy : w y = w (mv hij y (y.1 i)) := by rw [mv_self]
  have hyj : ((y.1 j : Fin (L + 1)) : ℕ) = sw i j y - (y.1 i : ℕ) := by unfold sw; omega
  by_cases hs : sw i j y = 0
  · have hi0 : ((y.1 i : Fin (L + 1)) : ℕ) = 0 := by unfold sw at hs; omega
    have hj0 : ((y.1 j : Fin (L + 1)) : ℕ) = 0 := by unfold sw at hs; omega
    have e := hE 0 (by omega)
    simp only [hs] at e
    rw [if_neg (by norm_num), if_neg (by norm_num)] at e
    rw [hi0, hj0, F_zero_zero, hy, hi0]
    simp only [Complex.ofReal_zero, zero_mul]
    have : w (mv hij y 0) = 0 := by linear_combination e / 2
    rw [this]
  · set s := sw i j y with hsdef
    have hs1 : 1 ≤ s := by omega
    set g : ℕ → ℂ := fun t => w (mv hij y t) with hg
    set φ : ℕ → ℂ := fun t => (F t (s - t) : ℂ) with hφ
    have hφ0 : φ 0 ≠ 0 := by
      simp only [hφ, Nat.sub_zero]
      exact_mod_cast F_zero_ne s hs1
    set c := g 0 / φ 0 with hc
    have h0 : g 0 - c * φ 0 = 0 := by rw [hc]; field_simp; ring
    have hh := (hE.sub_smul (F_slice s) c).eq_zero h0
    have hgt : ∀ t, t ≤ s → g t = c * φ t := fun t ht => by
      have := hh t ht; linear_combination this
    have hsum : ∑ t ∈ range (s + 1), (F t (s - t) : ℂ) * w (mv hij y t) = c := by
      rw [Finset.sum_congr rfl fun t ht => by
        rw [show w (mv hij y t) = g t from rfl, hgt t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]]
      simp only [hφ]
      have h1 : ∑ t ∈ range (s + 1), (F t (s - t) : ℂ) * (c * (F t (s - t) : ℂ)) =
          c * ((∑ t ∈ range (s + 1), F t (s - t) ^ 2 : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => by ring
      rw [h1, F_sum_sq s hs1]; simp
    rw [hsum, hy, show w (mv hij y (y.1 i)) = g (y.1 i) from rfl, hgt _ (i_le_sw y), hyj]
    simp only [hφ]
    ring

theorem ofLp_toEuclideanLin (M : Matrix (PCfg N L) (PCfg N L) ℂ) (w : PBlock N L) :
    WithLp.ofLp (Matrix.toEuclideanLin M w) = M *ᵥ WithLp.ofLp w := by
  rw [Matrix.ofLp_toLpLin]; rfl

/-- **Reader A's planar pair projector is the explicit `∑_p |v_p⟩⟨v_p|` at sites `(i, j)`.** -/
theorem planePairProj_eq (hij : i ≠ j) (ψ : PBlock N L) :
    planePairProj (L := L) i j ψ = Matrix.toEuclideanLin (Kmat i j) ψ := by
  unfold planePairProj
  rw [ContinuousLinearMap.coe_coe]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin, ofLp_toEuclideanLin]
    exact Kmat_eig hij _
  · intro w hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hw
    have hw' : relDeg i j *ᵥ WithLp.ofLp w = WithLp.ofLp w := by
      rw [← ofLp_toEuclideanLin, hw]
    have hK : Matrix.toEuclideanLin (Kmat i j) w = w := by
      apply WithLp.ofLp_injective 2
      rw [ofLp_toEuclideanLin, Kmat_fix hij _ hw']
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (Kmat_herm (L := L) i j)
    rw [inner_sub_left, hsym ψ w, hK, sub_self]

/-! ## The kernel written with OpenAI's pair vectors `v_p = pairLimitCoefficient p` -/

theorem F_mul_F (L a b u v : ℕ) (h : a + b = u + v) (hL : a + b ≤ L) :
    F a b * F u v = ∑ p ∈ range L,
      OAI.Laughlin.pairLimitCoefficient p a b * OAI.Laughlin.pairLimitCoefficient p u v := by
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · have hz : ∀ p, OAI.Laughlin.pairLimitCoefficient p a b = 0 := by
      intro p; unfold OAI.Laughlin.pairLimitCoefficient; rw [if_neg (by omega)]
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [F_zero_zero, hz]
  · rw [Finset.sum_eq_single (a + b - 1)]
    · unfold F; rw [show u + v - 1 = a + b - 1 by omega]
    · intro p _ hp
      unfold OAI.Laughlin.pairLimitCoefficient
      rw [if_neg (by omega), zero_mul]
    · intro hp; simp only [Finset.mem_range] at hp; omega

theorem Kmat_apply (hij : i ≠ j) (y x : PCfg N L) :
    Kmat i j y x = if Rest i j x y then ∑ p ∈ range L,
      ((OAI.Laughlin.pairLimitCoefficient p (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) *
        OAI.Laughlin.pairLimitCoefficient p (x.1 i : Fin (L + 1)) (x.1 j : Fin (L + 1)) : ℝ) : ℂ)
      else 0 := by
  unfold Kmat
  split_ifs with h
  · have he := (pair_eq hij h).symm
    have hl := pair_le hij y
    unfold sw at he hl
    rw [F_mul_F L _ _ _ _ he hl]
    push_cast
    rfl
  · rfl

/-- **Fidelity statement.** Reader A's `P^{(1)}_{ij}` (orthogonal projector onto the eigenvalue-one
eigenspace of `w∂_w`, defined from the degree definition) acts on the block of total degree `L` as
`∑_p |v_p⟩⟨v_p|` at sites `(i, j)` (identity on the other sites), with OpenAI's
`v_p(a, b) = pairLimitCoefficient p a b` in the basis `z^a z^b / √(a! b!)`. -/
theorem planePairProj_apply (hij : i ≠ j) (ψ : PBlock N L) (y : PCfg N L) :
    planePairProj (L := L) i j ψ y = ∑ x, (if Rest i j x y then ∑ p ∈ range L,
      ((OAI.Laughlin.pairLimitCoefficient p (y.1 i : Fin (L + 1)) (y.1 j : Fin (L + 1)) *
        OAI.Laughlin.pairLimitCoefficient p (x.1 i : Fin (L + 1)) (x.1 j : Fin (L + 1)) : ℝ) : ℂ)
      else 0) * ψ x := by
  rw [planePairProj_eq hij]
  rw [ofLp_toEuclideanLin]
  simp only [Matrix.mulVec, dotProduct, Kmat_apply hij]

/-- Reader A's planar Hamiltonian on a block is the sum of the explicit kernels over `i < j`. -/
theorem HPlane_eq (ψ : PBlock N L) :
    HPlane N L ψ = ∑ q ∈ pairs N, Matrix.toEuclideanLin (Kmat q.1 q.2) ψ := by
  unfold HPlane
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun q hq => ?_
  have hq' : q.1 < q.2 := by simpa [pairs] using hq
  exact planePairProj_eq (ne_of_lt hq') ψ

/-- The eigenvalue-one eigenspace of `w∂_w` at sites `(i, j)` is exactly the fixed space of the explicit
kernel `∑_p |v_p⟩⟨v_p|`. -/
theorem mem_eigenspace_iff (hij : i ≠ j) (w : PBlock N L) :
    w ∈ Module.End.eigenspace (Matrix.toEuclideanLin (relDeg (L := L) i j)) (1 : ℂ) ↔
      Matrix.toEuclideanLin (Kmat i j) w = w := by
  rw [← planePairProj_eq hij]
  unfold planePairProj
  rw [ContinuousLinearMap.coe_coe, Submodule.starProjection_eq_self_iff]

/-! ## Two sites: the eigenspace is the line of OpenAI's `v_{L-1}` -/

/-- OpenAI's pair vector `v_{L-1}` in the two-site block of total degree `L`. -/
def vTwo (L : ℕ) : PBlock 2 L :=
  WithLp.toLp 2 fun x => (OAI.Laughlin.pairLimitCoefficient (L - 1) (x.1 0 : Fin (L + 1)) (x.1 1 : Fin (L + 1)) : ℂ)

theorem sw_two (y : PCfg 2 L) : sw 0 1 y = L := by
  have h := y.2
  rw [Fin.sum_univ_two] at h
  exact h

theorem rest_two (x y : PCfg 2 L) : Rest 0 1 x y := by
  intro k h0 h1
  fin_cases k <;> simp_all

theorem vTwo_eq (y : PCfg 2 L) : WithLp.ofLp (vTwo L) y = (F (y.1 0 : Fin (L + 1)) (y.1 1 : Fin (L + 1)) : ℂ) := by
  unfold vTwo F
  have h := sw_two y
  unfold sw at h
  rw [h]

/-- **Two-site theorem.** For `L ≥ 1`, the eigenvalue-one eigenspace of reader A's `w∂_w` on the two-site
block of total degree `L` is the line spanned by OpenAI's `v_{L-1}(a, b) = pairLimitCoefficient (L-1) a b`
(in the basis `z₁^a z₂^b/√(a! b!)`); `v_{L-1}` is a unit vector. -/
theorem two_site_eigenspace (L : ℕ) (hL : 1 ≤ L) :
    Module.End.eigenspace (Matrix.toEuclideanLin (relDeg (N := 2) (L := L) 0 1)) (1 : ℂ) =
      ℂ ∙ vTwo L := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- `K` applied to a vector, on two sites
  have hK : ∀ (u : PCfg 2 L → ℂ) (y : PCfg 2 L), (Kmat 0 1 *ᵥ u) y =
      (F (y.1 0 : Fin (L + 1)) (y.1 1 : Fin (L + 1)) : ℂ) *
        ∑ t ∈ range (L + 1), (F t (L - t) : ℂ) * u (mv h01 y t) := by
    intro u y; rw [Kmat_mulVec h01, sw_two]
  have hmv : ∀ (y y' : PCfg 2 L) (t : ℕ), mv h01 y t = mv h01 y' t := by
    intro y y' t
    refine ext_rest h01 (rest_two _ _) ?_
    rw [mv_i, mv_i, sw_two, sw_two]
  have hv : Matrix.toEuclideanLin (Kmat 0 1) (vTwo L) = vTwo L := by
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanLin]
    funext y
    rw [hK, vTwo_eq]
    have hs : ∑ t ∈ range (L + 1), (F t (L - t) : ℂ) * WithLp.ofLp (vTwo L) (mv h01 y t) = 1 := by
      have e : ∀ t ∈ range (L + 1), (F t (L - t) : ℂ) * WithLp.ofLp (vTwo L) (mv h01 y t) =
          ((F t (L - t) ^ 2 : ℝ) : ℂ) := by
        intro t ht
        have ht' : t ≤ sw 0 1 y := by rw [sw_two]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        rw [vTwo_eq, mv_i_le h01 y ht', mv_j_le h01 y ht', sw_two]
        push_cast; ring
      rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum, F_sum_sq L hL, Complex.ofReal_one]
    rw [hs, mul_one]
  ext w
  rw [mem_eigenspace_iff h01, Submodule.mem_span_singleton]
  constructor
  · intro hw
    by_cases hne : Nonempty (PCfg 2 L)
    · obtain ⟨y0⟩ := hne
      refine ⟨∑ t ∈ range (L + 1), (F t (L - t) : ℂ) * WithLp.ofLp w (mv h01 y0 t), ?_⟩
      apply WithLp.ofLp_injective 2
      funext y
      have e := congrArg (fun z : PBlock 2 L => WithLp.ofLp z y) hw
      simp only [ofLp_toEuclideanLin] at e
      rw [hK] at e
      rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, vTwo_eq, ← e]
      simp only [hmv y y0]
      ring
    · refine ⟨0, ?_⟩
      apply WithLp.ofLp_injective 2
      funext y
      exact absurd ⟨y⟩ hne
  · rintro ⟨a, rfl⟩
    rw [map_smul, hv]

theorem vTwo_norm (L : ℕ) (hL : 1 ≤ L) : ‖vTwo L‖ = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  -- `‖v‖² = ∑_t F(t, L-t)² = 1`, via the sector parametrization (`sum_rest`, every config is in the sector)
  have hsum : ∑ y : PCfg 2 L, ‖WithLp.ofLp (vTwo L) y‖ ^ 2 = 1 := by
    by_cases hne : Nonempty (PCfg 2 L)
    · obtain ⟨y0⟩ := hne
      have hc : ∑ y : PCfg 2 L, ((‖WithLp.ofLp (vTwo L) y‖ ^ 2 : ℝ) : ℂ) = 1 := by
        have h1 := sum_rest h01 y0 (fun y => ((‖WithLp.ofLp (vTwo L) y‖ ^ 2 : ℝ) : ℂ))
        simp only [rest_two, if_true] at h1
        rw [h1, sw_two]
        have e : ∀ t ∈ range (L + 1), ((‖WithLp.ofLp (vTwo L) (mv h01 y0 t)‖ ^ 2 : ℝ) : ℂ) =
            ((F t (L - t) ^ 2 : ℝ) : ℂ) := by
          intro t ht
          have ht' : t ≤ sw 0 1 y0 := by rw [sw_two]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
          rw [vTwo_eq, mv_i_le h01 y0 ht', mv_j_le h01 y0 ht', sw_two, Complex.norm_real, Real.norm_eq_abs,
            sq_abs]
        rw [Finset.sum_congr rfl e, ← Complex.ofReal_sum, F_sum_sq L hL, Complex.ofReal_one]
      exact_mod_cast hc
    · exfalso
      -- the configuration `(0, L)` exists
      exact hne ⟨⟨![0, Fin.last L], by simp⟩⟩
  rw [EuclideanSpace.norm_eq, hsum, Real.sqrt_one]

end Proj

end TargetO.LaughlinPlanarA

#print axioms TargetO.LaughlinPlanarA.planePairProj_eq
#print axioms TargetO.LaughlinPlanarA.planePairProj_apply
#print axioms TargetO.LaughlinPlanarA.HPlane_eq
#print axioms TargetO.LaughlinPlanarA.mem_eigenspace_iff
#print axioms TargetO.LaughlinPlanarA.two_site_eigenspace
#print axioms TargetO.LaughlinPlanarA.vTwo_norm
