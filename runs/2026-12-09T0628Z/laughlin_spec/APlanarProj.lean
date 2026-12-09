import Mathlib
import Readings.Laughlin
import LaughlinPlanarPair

/-!
# Reader A's planar pair projector is OpenAI's coefficient projector (target O, Laughlin family O156)

Auditor run 2026-12-09T0628Z (48.4). Reader A (`runs/2026-12-09T0428Z/O/laughlin/A/reading.lean`, through the
committed `closure/Readings.lean`, module `Readings.Laughlin`) defined `P^{(1)}_{ij}` on the plane from its definition:
`planePairProj i j`, the orthogonal projector onto the eigenvalue-`1` eigenspace of `relDeg i j` (`w ∂_w` of the
pair, on the block of total degree `L` of `𝓑^{⊗N}`). Main result:

* `planePairProj_eq` : for `i ≠ j`, `planePairProj i j = toEuclideanLin (Tmat i j)`, where `Tmat i j y x` is
  `t_K(y_i) t_K(x_i)` when `x` and `y` agree off the pair (`Fib`), `0` otherwise, with `K = y_i + y_j` and
  `t_K(a) = pairLimitCoefficient (K-1) a (K-a)` — OpenAI's planar coefficients (`LaughlinPlanarPair.tvec`).

Route: on each fiber of the pair (other particles fixed), `relDeg i j` acts as `relDeg K` of
`LaughlinPlanarPair.lean` (`relDeg_mulVec`, `fiber_eq`); `Tmat` maps into the eigenspace (`relDeg_Tv`, from
`relDeg_tvec`), fixes every eigenvector (`Tv_of_eigen`, from `eigen_proj` on real and imaginary parts), and is
Hermitian (`Tmat_herm`); so it is the orthogonal projector (`Submodule.eq_starProjection_of_mem_of_inner_eq_zero`).
Fibers are parametrised by `shiftT` (`fiber_sum`). Compiled under the program's Mathlib (v4.35.0), not at OpenAI's pin.
-/

set_option linter.deprecated false

namespace TargetO.LaughlinAPlanar

open ReaderLA TargetO.LaughlinPlanarPair Finset Matrix

noncomputable section

variable {N L : ℕ}

/-- `y` is in the fiber of `x` for the pair `(i, j)`: every other particle has the same degree. -/
def Fib (i j : Fin N) (x y : PCfg N L) : Prop := ∀ k, k ≠ i → k ≠ j → y.1 k = x.1 k

/-- pair degree. -/
def Kp (i j : Fin N) (x : PCfg N L) : ℕ := (x.1 i : ℕ) + (x.1 j : ℕ)

lemma sum_split (i j : Fin N) (hij : i ≠ j) (g : Fin N → ℕ) :
    ∑ k, g k = g i + g j + ∑ k ∈ (univ.erase i).erase j, g k := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hij.symm, mem_univ j⟩)]
  ring

lemma rest_eq (i j : Fin N) (f g : Fin N → ℕ) (h : ∀ k, k ≠ i → k ≠ j → f k = g k) :
    ∑ k ∈ (univ.erase i).erase j, f k = ∑ k ∈ (univ.erase i).erase j, g k := by
  refine sum_congr rfl fun k hk => ?_
  simp only [mem_erase] at hk
  exact h k hk.2.1 hk.1

lemma Kp_le (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) : Kp i j x ≤ L := by
  have := sum_split i j hij (fun k => (x.1 k : ℕ))
  have h := x.2
  unfold Kp
  omega

/-- the configuration `x` with the pair set to degrees `(a, b)`. -/
def upd (i j : Fin N) (x : Fin N → Fin (L + 1)) (a b : Fin (L + 1)) : Fin N → Fin (L + 1) :=
  Function.update (Function.update x i a) j b

lemma upd_i (i j : Fin N) (hij : i ≠ j) (x : Fin N → Fin (L + 1)) (a b : Fin (L + 1)) :
    upd i j x a b i = a := by
  simp [upd, Function.update_of_ne hij]

lemma upd_j (i j : Fin N) (x : Fin N → Fin (L + 1)) (a b : Fin (L + 1)) : upd i j x a b j = b := by
  simp [upd]

lemma upd_k (i j : Fin N) (x : Fin N → Fin (L + 1)) (a b : Fin (L + 1)) (k : Fin N) (hki : k ≠ i)
    (hkj : k ≠ j) : upd i j x a b k = x k := by
  simp [upd, Function.update_of_ne hki, Function.update_of_ne hkj]

/-- `x` with the pair `(i, j)` moved to degrees `(a, b)`, `a + b = x_i + x_j`. -/
def shift (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) : PCfg N L :=
  ⟨upd i j x.1 ⟨a, by have := Kp_le i j hij x; omega⟩ ⟨b, by have := Kp_le i j hij x; omega⟩, by
    rw [sum_split i j hij, upd_i i j hij, upd_j,
      rest_eq i j _ (fun k => (x.1 k : ℕ)) (fun k hki hkj => by rw [upd_k i j _ _ _ k hki hkj])]
    have := sum_split i j hij (fun k => (x.1 k : ℕ))
    have h := x.2
    unfold Kp at hab
    simp only at this ⊢
    omega⟩

lemma shift_i (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) :
    ((shift i j hij x a b hab).1 i : ℕ) = a := by
  simp [shift, upd_i i j hij]

lemma shift_j (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) :
    ((shift i j hij x a b hab).1 j : ℕ) = b := by
  simp [shift, upd_j]

lemma shift_k (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) (k : Fin N)
    (hki : k ≠ i) (hkj : k ≠ j) : (shift i j hij x a b hab).1 k = x.1 k := by
  simp [shift, upd_k i j _ _ _ k hki hkj]

lemma Kp_shift (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) :
    Kp i j (shift i j hij x a b hab) = Kp i j x := by
  unfold Kp; rw [shift_i, shift_j]; exact hab

lemma fib_shift (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) :
    Fib i j x (shift i j hij x a b hab) := fun k hki hkj => shift_k i j hij x a b hab k hki hkj

lemma Kp_of_fib (i j : Fin N) (hij : i ≠ j) {x y : PCfg N L} (h : Fib i j x y) : Kp i j y = Kp i j x := by
  have hx := sum_split i j hij (fun k => (x.1 k : ℕ))
  have hy := sum_split i j hij (fun k => (y.1 k : ℕ))
  rw [rest_eq i j (fun k => (y.1 k : ℕ)) (fun k => (x.1 k : ℕ)) (fun k hki hkj => by rw [h k hki hkj])] at hy
  have h1 := x.2
  have h2 := y.2
  unfold Kp
  omega

lemma hab_of_fib (i j : Fin N) (hij : i ≠ j) {x y : PCfg N L} (h : Fib i j x y) :
    (y.1 i : ℕ) + (y.1 j : ℕ) = Kp i j x := Kp_of_fib i j hij h

lemma eq_shift_of_fib (i j : Fin N) (hij : i ≠ j) {x y : PCfg N L} (h : Fib i j x y) :
    y = shift i j hij x (y.1 i) (y.1 j) (hab_of_fib i j hij h) := by
  apply Subtype.ext
  funext k
  by_cases hki : k = i
  · rw [hki]; apply Fin.ext; rw [shift_i]
  by_cases hkj : k = j
  · rw [hkj]; apply Fin.ext; rw [shift_j]
  rw [shift_k i j hij x _ _ _ k hki hkj, h k hki hkj]

lemma shift_eq_iff (i j : Fin N) (hij : i ≠ j) (x y : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x) :
    y = shift i j hij x a b hab ↔ (Fib i j x y ∧ (y.1 i : ℕ) = a ∧ (y.1 j : ℕ) = b) := by
  constructor
  · rintro rfl
    exact ⟨fib_shift i j hij x a b hab, shift_i i j hij x a b hab, shift_j i j hij x a b hab⟩
  · rintro ⟨hf, ha, hb⟩
    rw [eq_shift_of_fib i j hij hf]
    congr 1

/-- total version of `shift` along the fiber: `a ↦ x` with the pair at `(a, K - a)` (junk `x` for `a > K`). -/
def shiftT (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a : ℕ) : PCfg N L :=
  if h : a ≤ Kp i j x then shift i j hij x a (Kp i j x - a) (by omega) else x

lemma shiftT_eq (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a : ℕ) (ha : a ≤ Kp i j x) :
    shiftT i j hij x a = shift i j hij x a (Kp i j x - a) (by omega) := by
  simp [shiftT, ha]

/-- the `hop` matrix of reader A, on the diagonal. -/
lemma hop_diag_mulVec (i : Fin N) (w : PCfg N L → ℂ) (y : PCfg N L) :
    (hop i i *ᵥ w) y = (((y.1 i : ℕ) : ℝ) : ℂ) * w y := by
  simp only [mulVec, dotProduct, hop, if_true]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- the `hop i j` matrix of reader A (`z_i ∂_j`), `i ≠ j`: it moves one unit of degree from `j` to `i`. -/
lemma hop_mulVec (i j : Fin N) (hij : i ≠ j) (w : PCfg N L → ℂ) (y : PCfg N L) :
    (hop i j *ᵥ w) y = if h : 1 ≤ (y.1 i : ℕ) then
      ((Real.sqrt (((y.1 i : ℕ) : ℝ) * (((y.1 j : ℕ) : ℝ) + 1)) : ℝ) : ℂ) *
        w (shift i j hij y ((y.1 i : ℕ) - 1) ((y.1 j : ℕ) + 1) (by unfold Kp; omega))
    else 0 := by
  simp only [mulVec, dotProduct, hop, if_neg hij]
  split_ifs with h
  · rw [Finset.sum_eq_single (shift i j hij y ((y.1 i : ℕ) - 1) ((y.1 j : ℕ) + 1) (by unfold Kp; omega))]
    · rw [if_pos]
      · rw [shift_j]; push_cast; rw [mul_comm (((y.1 j : ℕ) : ℝ) + 1)]
      · refine ⟨by rw [shift_j], by rw [shift_i]; omega, fun k hki hkj => ?_⟩
        rw [shift_k i j hij y _ _ _ k hki hkj]
    · intro x _ hx
      rw [if_neg]; · simp
      rintro ⟨h1, h2, h3⟩
      apply hx
      rw [shift_eq_iff]
      exact ⟨fun k hki hkj => (h3 k hki hkj).symm, by omega, by omega⟩
    · simp
  · apply Finset.sum_eq_zero
    intro x _
    rw [if_neg]; · simp
    rintro ⟨_, h2, _⟩
    omega

lemma shift_congr (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b a' b' : ℕ) (hab : a + b = Kp i j x)
    (hab' : a' + b' = Kp i j x) (ha : a = a') (hb : b = b') :
    shift i j hij x a b hab = shift i j hij x a' b' hab' := by
  subst ha; subst hb; rfl

lemma shift_shift (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hab : a + b = Kp i j x)
    (c d : ℕ) (hcd : c + d = Kp i j (shift i j hij x a b hab)) :
    shift i j hij (shift i j hij x a b hab) c d hcd
      = shift i j hij x c d (hcd.trans (Kp_shift i j hij x a b hab)) := by
  rw [shift_eq_iff]
  refine ⟨fun k hki hkj => ?_, shift_i _ _ _ _ _ _ _, shift_j _ _ _ _ _ _ _⟩
  rw [shift_k _ _ _ _ _ _ _ k hki hkj, shift_k _ _ _ _ _ _ _ k hki hkj]

lemma Kp_swap (i j : Fin N) (x : PCfg N L) : Kp j i x = Kp i j x := by unfold Kp; ring

lemma shift_swap (i j : Fin N) (hij : i ≠ j) (x : PCfg N L) (a b : ℕ) (hba : b + a = Kp j i x) :
    shift j i hij.symm x b a hba = shift i j hij x a b (by rw [Kp_swap] at hba; omega) := by
  rw [shift_eq_iff]
  refine ⟨fun k hki hkj => shift_k j i hij.symm x b a hba k hkj hki, shift_j j i hij.symm x b a hba,
    shift_i j i hij.symm x b a hba⟩

/-- reader A's `relDeg i j` (`w ∂_w` of the pair) on a configuration: the diagonal `K = x_i + x_j` and the two
neighbours of the fiber. -/
lemma relDeg_mulVec (i j : Fin N) (hij : i ≠ j) (w : PCfg N L → ℂ) (y : PCfg N L) :
    (ReaderLA.relDeg i j *ᵥ w) y = (1 / 2 : ℂ) * ((((Kp i j y : ℕ) : ℝ) : ℂ) * w y
      - (if h : 1 ≤ (y.1 i : ℕ) then
          ((Real.sqrt (((y.1 i : ℕ) : ℝ) * (((y.1 j : ℕ) : ℝ) + 1)) : ℝ) : ℂ) *
            w (shift i j hij y ((y.1 i : ℕ) - 1) ((y.1 j : ℕ) + 1) (by unfold Kp; omega))
        else 0)
      - (if h : 1 ≤ (y.1 j : ℕ) then
          ((Real.sqrt (((y.1 j : ℕ) : ℝ) * (((y.1 i : ℕ) : ℝ) + 1)) : ℝ) : ℂ) *
            w (shift i j hij y ((y.1 i : ℕ) + 1) ((y.1 j : ℕ) - 1) (by unfold Kp; omega))
        else 0)) := by
  unfold ReaderLA.relDeg
  rw [smul_mulVec, add_mulVec, sub_mulVec, sub_mulVec]
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  rw [hop_diag_mulVec, hop_diag_mulVec, hop_mulVec i j hij, hop_mulVec j i hij.symm]
  congr 1
  have e : (((Kp i j y : ℕ) : ℝ) : ℂ) = (((y.1 i : ℕ) : ℝ) : ℂ) + (((y.1 j : ℕ) : ℝ) : ℂ) := by
    unfold Kp; push_cast; ring
  rw [e]
  by_cases h1 : 1 ≤ (y.1 j : ℕ)
  · rw [dif_pos h1, dif_pos h1, shift_swap i j hij]
    ring
  · rw [dif_neg h1, dif_neg h1]
    ring

/-- OpenAI's planar coefficients (`tvec` of `LaughlinPlanarPair`), as complex numbers. -/
def tv (K a : ℕ) : ℂ := ((tvec K a : ℝ) : ℂ)

lemma tv_zero_zero : tv 0 0 = 0 := by
  simp [tv, tvec, pairLimitCoefficient]

/-- the amplitude of `v` along the relative-degree-one vector of the fiber of `y`. -/
def S (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) : ℂ :=
  ∑ a ∈ range (Kp i j y + 1), tv (Kp i j y) a * v (shiftT i j hij y a)

/-- the fiberwise rank-one projector `|tvec⟩⟨tvec|` applied to `v`. -/
def Tv (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) : ℂ :=
  tv (Kp i j y) (y.1 i : ℕ) * S i j hij v y

lemma S_shift (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) (a b : ℕ)
    (hab : a + b = Kp i j y) : S i j hij v (shift i j hij y a b hab) = S i j hij v y := by
  unfold S
  rw [Kp_shift]
  refine sum_congr rfl fun c hc => ?_
  have hc' : c ≤ Kp i j y := Nat.lt_succ_iff.mp (mem_range.mp hc)
  congr 2
  rw [shiftT_eq i j hij _ c (by rw [Kp_shift]; exact hc'), shiftT_eq i j hij _ c hc', shift_shift]
  exact shift_congr _ _ _ _ _ _ _ _ _ _ rfl (by rw [Kp_shift])

lemma Tv_shift (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) (a b : ℕ)
    (hab : a + b = Kp i j y) : Tv i j hij v (shift i j hij y a b hab) = tv (Kp i j y) a * S i j hij v y := by
  unfold Tv
  rw [S_shift, Kp_shift, shift_i]

/-- `relDeg_tvec` in the form the fiber computation uses (complex, neighbours guarded). -/
lemma relDeg_tv (K : ℕ) (hK : 1 ≤ K) (a b : ℕ) (hab : a + b = K) :
    ((K : ℝ) : ℂ) * tv K a
      - (if 1 ≤ a then ((Real.sqrt ((a : ℝ) * ((b : ℝ) + 1)) : ℝ) : ℂ) * tv K (a - 1) else 0)
      - (if 1 ≤ b then ((Real.sqrt ((b : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) * tv K (a + 1) else 0)
      = 2 * tv K a := by
  have h := relDeg_tvec K hK a (by omega)
  unfold LaughlinPlanarPair.relDeg at h
  have hb : (K : ℝ) = a + b := by exact_mod_cast hab.symm
  have e1 : Real.sqrt ((a : ℝ) * ((K : ℝ) - a + 1)) = Real.sqrt ((a : ℝ) * ((b : ℝ) + 1)) := by
    rw [hb]; ring_nf
  have e2 : Real.sqrt (((a : ℝ) + 1) * ((K : ℝ) - a)) = Real.sqrt ((b : ℝ) * ((a : ℝ) + 1)) := by
    rw [hb]; ring_nf
  rw [e1, e2] at h
  have hA : (if 1 ≤ a then ((Real.sqrt ((a : ℝ) * ((b : ℝ) + 1)) : ℝ) : ℂ) * tv K (a - 1) else 0)
      = ((Real.sqrt ((a : ℝ) * ((b : ℝ) + 1)) : ℝ) : ℂ) * tv K (a - 1) := by
    split_ifs with h1
    · rfl
    · have : (a : ℝ) = 0 := by exact_mod_cast (by omega : a = 0)
      simp [this]
  have hB : (if 1 ≤ b then ((Real.sqrt ((b : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) * tv K (a + 1) else 0)
      = ((Real.sqrt ((b : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) * tv K (a + 1) := by
    split_ifs with h1
    · rfl
    · have : (b : ℝ) = 0 := by exact_mod_cast (by omega : b = 0)
      simp [this]
  rw [hA, hB]
  have h' := congrArg (fun r : ℝ => (r : ℂ)) h
  simp only [tv] at h' ⊢
  push_cast at h' ⊢
  linear_combination 2 * h'

/-- **`Tv v` has relative degree one**: reader A's `relDeg i j` fixes it. -/
theorem relDeg_Tv (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) :
    (ReaderLA.relDeg i j *ᵥ Tv i j hij v) y = Tv i j hij v y := by
  rw [relDeg_mulVec i j hij]
  simp only [Tv_shift]
  set Sy := S i j hij v y
  have hK : Kp i j y = (y.1 i : ℕ) + (y.1 j : ℕ) := rfl
  have f1 : ∀ (c : Prop) [Decidable c] (X Y : ℂ), (if c then X * (Y * Sy) else 0) = (if c then X * Y else 0) * Sy := by
    intro c _ X Y; split_ifs <;> ring
  simp only [dite_eq_ite, f1]
  have hT : Tv i j hij v y = tv (Kp i j y) (y.1 i : ℕ) * Sy := rfl
  rw [hT]
  rcases Nat.eq_zero_or_pos (Kp i j y) with h0 | hpos
  · have hi : (y.1 i : ℕ) = 0 := by omega
    have hj : (y.1 j : ℕ) = 0 := by omega
    simp [h0, hi, hj, tv_zero_zero]
  · have := relDeg_tv (Kp i j y) hpos (y.1 i : ℕ) (y.1 j : ℕ) hK.symm
    linear_combination (Sy / 2) * this

lemma shiftT_self (i j : Fin N) (hij : i ≠ j) (y : PCfg N L) : shiftT i j hij y (y.1 i : ℕ) = y := by
  rw [shiftT_eq i j hij y _ (by unfold Kp; omega)]
  conv_rhs => rw [eq_shift_of_fib i j hij (fun k _ _ => rfl : Fib i j y y)]
  exact shift_congr _ _ _ _ _ _ _ _ _ _ rfl (by unfold Kp; omega)

lemma Kp_shiftT (i j : Fin N) (hij : i ≠ j) (y : PCfg N L) (a : ℕ) : Kp i j (shiftT i j hij y a) = Kp i j y := by
  unfold shiftT; split_ifs
  · exact Kp_shift _ _ _ _ _ _ _
  · rfl

/-- the eigenvalue equation of reader A's `relDeg i j`, read on the fiber of `y` (neighbour guards removed). -/
lemma fiber_eq (i j : Fin N) (hij : i ≠ j) (w : PCfg N L → ℂ)
    (hw : ∀ y, (ReaderLA.relDeg i j *ᵥ w) y = w y) (y : PCfg N L) (a : ℕ) (ha : a ≤ Kp i j y) :
    (((Kp i j y : ℕ) : ℝ) : ℂ) * w (shiftT i j hij y a)
      - ((Real.sqrt ((a : ℝ) * (((Kp i j y - a : ℕ) : ℝ) + 1)) : ℝ) : ℂ) * w (shiftT i j hij y (a - 1))
      - ((Real.sqrt (((Kp i j y - a : ℕ) : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) * w (shiftT i j hij y (a + 1))
      = 2 * w (shiftT i j hij y a) := by
  have h := hw (shiftT i j hij y a)
  rw [relDeg_mulVec i j hij] at h
  rw [shiftT_eq i j hij y a ha] at h ⊢
  simp only [shift_i, shift_j, Kp_shift] at h
  have hA : (if h : 1 ≤ a then ((Real.sqrt ((a : ℝ) * (((Kp i j y - a : ℕ) : ℝ) + 1)) : ℝ) : ℂ) *
        w (shift i j hij (shift i j hij y a (Kp i j y - a) (by omega)) (a - 1) (Kp i j y - a + 1)
          (by rw [Kp_shift]; omega)) else 0)
      = ((Real.sqrt ((a : ℝ) * (((Kp i j y - a : ℕ) : ℝ) + 1)) : ℝ) : ℂ) * w (shiftT i j hij y (a - 1)) := by
    split_ifs with h1
    · rw [shift_shift, shiftT_eq i j hij y (a - 1) (by omega)]
      congr 2
      exact shift_congr _ _ _ _ _ _ _ _ _ _ rfl (by omega)
    · have : (a : ℝ) = 0 := by exact_mod_cast (by omega : a = 0)
      simp [this]
  have hB : (if h : 1 ≤ Kp i j y - a then ((Real.sqrt (((Kp i j y - a : ℕ) : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) *
        w (shift i j hij (shift i j hij y a (Kp i j y - a) (by omega)) (a + 1) (Kp i j y - a - 1)
          (by rw [Kp_shift]; omega)) else 0)
      = ((Real.sqrt (((Kp i j y - a : ℕ) : ℝ) * ((a : ℝ) + 1)) : ℝ) : ℂ) * w (shiftT i j hij y (a + 1)) := by
    split_ifs with h1
    · rw [shift_shift, shiftT_eq i j hij y (a + 1) (by omega)]
      congr 2
    · have : ((Kp i j y - a : ℕ) : ℝ) = 0 := by exact_mod_cast (by omega : Kp i j y - a = 0)
      simp [this]
  rw [hA, hB] at h
  linear_combination 2 * h

/-- **Every eigenvalue-1 vector of reader A's `relDeg i j` is fixed by the fiberwise projector `Tv`.** -/
theorem Tv_of_eigen (i j : Fin N) (hij : i ≠ j) (w : PCfg N L → ℂ)
    (hw : ∀ y, (ReaderLA.relDeg i j *ᵥ w) y = w y) (y : PCfg N L) : w y = Tv i j hij w y := by
  rcases Nat.eq_zero_or_pos (Kp i j y) with h0 | hpos
  · have hi : (y.1 i : ℕ) = 0 := by unfold Kp at h0; omega
    have hj : (y.1 j : ℕ) = 0 := by unfold Kp at h0; omega
    have h := hw y
    rw [relDeg_mulVec i j hij] at h
    simp [hi, hj, h0] at h
    unfold Tv
    rw [h0, hi, tv_zero_zero, zero_mul, ← h]
  · set K := Kp i j y with hK
    have hre : ∀ a ≤ K, LaughlinPlanarPair.relDeg K (fun b => (w (shiftT i j hij y b)).re) a
        = (w (shiftT i j hij y a)).re := by
      intro a ha
      have e := congrArg Complex.re (fiber_eq i j hij w hw y a ha)
      simp only [Complex.sub_re, Complex.re_ofReal_mul] at e
      rw [show (2 * w (shiftT i j hij y a)).re = 2 * (w (shiftT i j hij y a)).re by simp] at e
      rw [Nat.cast_sub ha] at e
      unfold LaughlinPlanarPair.relDeg
      rw [mul_comm ((a : ℝ) + 1)]
      rw [← hK] at e
      push_cast at e ⊢
      linarith
    have him : ∀ a ≤ K, LaughlinPlanarPair.relDeg K (fun b => (w (shiftT i j hij y b)).im) a
        = (w (shiftT i j hij y a)).im := by
      intro a ha
      have e := congrArg Complex.im (fiber_eq i j hij w hw y a ha)
      simp only [Complex.sub_im, Complex.im_ofReal_mul] at e
      rw [show (2 * w (shiftT i j hij y a)).im = 2 * (w (shiftT i j hij y a)).im by simp] at e
      rw [Nat.cast_sub ha] at e
      unfold LaughlinPlanarPair.relDeg
      rw [mul_comm ((a : ℝ) + 1)]
      rw [← hK] at e
      push_cast at e ⊢
      linarith
    have hyi : (y.1 i : ℕ) ≤ K := by rw [hK]; unfold Kp; omega
    have pre := eigen_proj K hpos _ hre (y.1 i : ℕ) hyi
    have pim := eigen_proj K hpos _ him (y.1 i : ℕ) hyi
    rw [shiftT_self] at pre pim
    unfold Tv S
    rw [← hK]
    apply Complex.ext
    · rw [pre]
      simp only [tv, Complex.re_ofReal_mul, Complex.re_sum]
      ring
    · rw [pim]
      simp only [tv, Complex.im_ofReal_mul, Complex.im_sum]
      ring

section Matrix

open Classical

lemma fib_symm (i j : Fin N) {x y : PCfg N L} (h : Fib i j x y) : Fib i j y x :=
  fun k hki hkj => (h k hki hkj).symm

lemma shiftT_i (i j : Fin N) (hij : i ≠ j) (y : PCfg N L) (a : ℕ) (ha : a ≤ Kp i j y) :
    ((shiftT i j hij y a).1 i : ℕ) = a := by
  rw [shiftT_eq i j hij y a ha, shift_i]

/-- a fiber of the pair, parametrised by the degree of particle `i`. -/
lemma fiber_sum (i j : Fin N) (hij : i ≠ j) (y : PCfg N L) (g : PCfg N L → ℂ) :
    ∑ a ∈ range (Kp i j y + 1), g (shiftT i j hij y a) = ∑ x ∈ univ.filter (Fib i j y), g x := by
  apply Finset.sum_nbij' (shiftT i j hij y) (fun x => (x.1 i : ℕ))
  · intro a ha
    have ha' : a ≤ Kp i j y := Nat.lt_succ_iff.mp (mem_range.mp ha)
    simp only [mem_filter, mem_univ, true_and]
    rw [shiftT_eq i j hij y a ha']
    exact fib_shift _ _ _ _ _ _ _
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have := hab_of_fib i j hij hx
    simp only [mem_range]
    omega
  · intro a ha
    exact shiftT_i i j hij y a (Nat.lt_succ_iff.mp (mem_range.mp ha))
  · intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    have hab := hab_of_fib i j hij hx
    rw [shiftT_eq i j hij y _ (by omega)]
    conv_rhs => rw [eq_shift_of_fib i j hij hx]
    exact shift_congr _ _ _ _ _ _ _ _ _ _ rfl (by omega)
  · intro a _
    rfl

/-- the fiberwise projector as a matrix: `T y x = t_K(y_i) t_K(x_i)` on a common fiber, `0` elsewhere. -/
def Tmat (i j : Fin N) : Matrix (PCfg N L) (PCfg N L) ℂ := fun y x =>
  if Fib i j y x then tv (Kp i j y) (y.1 i : ℕ) * tv (Kp i j y) (x.1 i : ℕ) else 0

lemma Tmat_mulVec (i j : Fin N) (hij : i ≠ j) (v : PCfg N L → ℂ) (y : PCfg N L) :
    (Tmat i j *ᵥ v) y = Tv i j hij v y := by
  simp only [mulVec, dotProduct, Tmat]
  have e : ∀ x, (if Fib i j y x then tv (Kp i j y) (y.1 i : ℕ) * tv (Kp i j y) (x.1 i : ℕ) else 0) * v x
      = if Fib i j y x then tv (Kp i j y) (y.1 i : ℕ) * (tv (Kp i j y) (x.1 i : ℕ) * v x) else 0 := by
    intro x; split_ifs <;> ring
  simp_rw [e]
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← fiber_sum i j hij]
  unfold Tv S
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [shiftT_i i j hij y a (Nat.lt_succ_iff.mp (mem_range.mp ha))]

lemma Tmat_herm (i j : Fin N) (hij : i ≠ j) : (Tmat (L := L) i j).IsHermitian := by
  ext y x
  rw [conjTranspose_apply]
  unfold Tmat
  by_cases h : Fib i j x y
  · rw [if_pos h, if_pos (fib_symm i j h), Kp_of_fib i j hij h]
    simp only [tv, star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  · rw [if_neg h, if_neg (fun h' => h (fib_symm i j h')), star_zero]

/-- **Reader A's planar pair projector is the fiberwise `|tvec⟩⟨tvec|`**: `planePairProj i j`
(the orthogonal projector onto the eigenvalue-`1` eigenspace of `w ∂_w`) is the matrix `Tmat i j`, built from
OpenAI's coefficients `pairLimitCoefficient`. -/
theorem planePairProj_eq (i j : Fin N) (hij : i ≠ j) (v : PBlock N L) :
    planePairProj (L := L) i j v = Matrix.toEuclideanLin (Tmat i j) v := by
  have hT : ∀ u : PCfg N L → ℂ, Tmat i j *ᵥ u = Tv i j hij u := fun u => funext (Tmat_mulVec i j hij u)
  unfold planePairProj
  simp only [ContinuousLinearMap.coe_coe]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [Module.End.mem_eigenspace_iff, one_smul]
    apply WithLp.ofLp_injective
    simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
    rw [hT]
    funext y
    exact relDeg_Tv i j hij _ y
  · intro w hw
    rw [Module.End.mem_eigenspace_iff, one_smul] at hw
    have hw' : ∀ y, (ReaderLA.relDeg i j *ᵥ WithLp.ofLp w) y = WithLp.ofLp w y := by
      intro y
      have := congrArg (fun z : PBlock N L => (WithLp.ofLp z : PCfg N L → ℂ) y) hw
      simpa [Matrix.ofLp_toLpLin, Matrix.toLin'_apply] using this
    have hTw : Matrix.toEuclideanLin (Tmat i j) w = w := by
      apply WithLp.ofLp_injective
      simp only [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
      rw [hT]
      funext y
      exact (Tv_of_eigen i j hij _ hw' y).symm
    have hsym := (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Tmat_herm (L := L) i j hij))
    rw [inner_sub_left, hsym v w, hTw, sub_self]

end Matrix

end

end TargetO.LaughlinAPlanar

#print axioms TargetO.LaughlinAPlanar.planePairProj_eq
