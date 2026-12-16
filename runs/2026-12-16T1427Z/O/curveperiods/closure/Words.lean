import Mathlib
import Closure.CurveChen

/-!
# The word-series algebra for Chen's formula

`conv` is the (deconcatenation) product of series `List α → R`; `one` is its unit.
Part A: monoid laws and closure under subrings.  Part B: telescoping of detour products.
Part C: Chen's formula for the series `S a b w = J a (w.map ℓ) b` and many cut points, and
cancellation of a reflected detour.
-/

namespace TargetO.CurveWords

open TargetO.CurveChen

/-! ## Part A: the product -/

def conv {α R : Type*} [CommRing R] (x y : List α → R) : List α → R :=
  fun w => ∑ k ∈ Finset.range (w.length + 1), x (w.take k) * y (w.drop k)

def one {α R : Type*} [CommRing R] : List α → R := fun w => if w = [] then 1 else 0

section PartA

variable {α R : Type*} [CommRing R]

@[simp] lemma one_nil : (one : List α → R) [] = 1 := by simp [one]

@[simp] lemma one_cons (a : α) (w : List α) : (one : List α → R) (a :: w) = 0 := by simp [one]

@[simp] lemma conv_nil (x y : List α → R) : conv x y [] = x [] * y [] := by simp [conv]

lemma conv_cons (x y : List α → R) (a : α) (w : List α) :
    conv x y (a :: w) = x [] * y (a :: w) + conv (fun u => x (a :: u)) y w := by
  unfold conv
  rw [List.length_cons, Finset.sum_range_succ']
  simp only [List.take_succ_cons, List.drop_succ_cons, List.take_zero, List.drop_zero]
  rw [add_comm]

lemma conv_lin (c : R) (x x' z : List α → R) (w : List α) :
    conv (fun u => c * x u + x' u) z w = c * conv x z w + conv x' z w := by
  simp only [conv, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem conv_assoc (x y z : List α → R) : conv (conv x y) z = conv x (conv y z) := by
  funext w
  induction w generalizing x y z with
  | nil => simp [mul_assoc]
  | cons a w ih =>
    rw [conv_cons, conv_cons x (conv y z), conv_cons y z]
    have h : (fun u => conv x y (a :: u)) =
        fun u => x [] * y (a :: u) + conv (fun v => x (a :: v)) y u := by
      funext u; exact conv_cons x y a u
    rw [h, conv_lin, ih]
    simp only [conv_nil]
    ring

theorem one_conv (x : List α → R) : conv one x = x := by
  funext w
  cases w with
  | nil => simp
  | cons a w =>
    rw [conv_cons]
    simp [conv]

theorem conv_one (x : List α → R) : conv x one = x := by
  funext w
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    rw [conv_cons, ih]
    simp

/-- values in a subring stay there -/
theorem conv_mem {S : Type*} [SetLike S R] [SubringClass S R] (T : S) (x y : List α → R)
    (hx : ∀ w, x w ∈ T) (hy : ∀ w, y w ∈ T) : ∀ w, conv x y w ∈ T := by
  intro w
  exact sum_mem fun k _ => mul_mem (hx _) (hy _)

end PartA

/-! ## Part B: telescoping -/

section PartB

variable {α R : Type*} [CommRing R]

/-- Ordered product `prodL x k = x (k-1) ⋆ … ⋆ x 0`. -/
def prodL (x : ℕ → List α → R) : ℕ → List α → R
  | 0 => one
  | i + 1 => conv (x i) (prodL x i)

@[simp] lemma prodL_zero (x : ℕ → List α → R) : prodL x 0 = one := rfl

lemma prodL_succ (x : ℕ → List α → R) (i : ℕ) : prodL x (i + 1) = conv (x i) (prodL x i) := rfl

/-- The `i`-th piece conjugated by detours: `d (i+1) ⋆ a i ⋆ dbar i`. -/
def P (a d dbar : ℕ → List α → R) (i : ℕ) : List α → R :=
  conv (d (i + 1)) (conv (a i) (dbar i))

/-- `P (k-1) ⋆ … ⋆ P 0 = d k ⋆ (a (k-1) ⋆ … ⋆ a 0) ⋆ dbar 0` for `k ≥ 1`. -/
theorem telescope (a d dbar : ℕ → List α → R) (k : ℕ) (hk : 1 ≤ k)
    (hcancel : ∀ i, 1 ≤ i → i < k → conv (dbar i) (d i) = one) :
    prodL (P a d dbar) k = conv (d k) (conv (prodL a k) (dbar 0)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp [prodL_succ, P, conv_one]
  | succ k hk ih =>
    rw [prodL_succ, ih (fun i h1 h2 => hcancel i h1 (by omega)), prodL_succ, P]
    have hc : conv (dbar k) (d k) = one := hcancel k hk (by omega)
    calc conv (conv (d (k + 1)) (conv (a k) (dbar k))) (conv (d k) (conv (prodL a k) (dbar 0)))
        = conv (d (k + 1)) (conv (a k) (conv (conv (dbar k) (d k))
            (conv (prodL a k) (dbar 0)))) := by simp only [conv_assoc]
      _ = conv (d (k + 1)) (conv (conv (a k) (prodL a k)) (dbar 0)) := by
          rw [hc, one_conv, conv_assoc]

/-- Corollary: with trivial outer detours the telescoped product is the product of the pieces. -/
theorem telescope_one (a d dbar : ℕ → List α → R) (k : ℕ) (hk : 1 ≤ k)
    (hcancel : ∀ i, 1 ≤ i → i < k → conv (dbar i) (d i) = one)
    (hd : d k = one) (hdb : dbar 0 = one) :
    prodL (P a d dbar) k = prodL a k := by
  rw [telescope a d dbar k hk hcancel, hd, hdb, one_conv, conv_one]

end PartB

/-! ## Part C: Chen for many cut points -/

section PartC

open MeasureTheory

variable {α : Type*}

/-- The signature series between `a` and `b` for the letters `ℓ`. -/
noncomputable def S (ℓ : α → ℝ → ℂ) (a b : ℝ) : List α → ℂ := fun w => J a (w.map ℓ) b

theorem S_chen (ℓ : α → ℝ → ℂ) (hℓ : ∀ x u v, IntervalIntegrable (ℓ x) volume u v)
    (a b c : ℝ) : S ℓ a c = conv (S ℓ b c) (S ℓ a b) := by
  funext w
  have hw : ∀ φ ∈ w.map ℓ, ∀ x y : ℝ, IntervalIntegrable φ volume x y := by
    intro φ hφ
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hφ
    exact hℓ x
  simp only [S, conv]
  rw [J_concat_ii a b c (w.map ℓ) hw, List.length_map]
  simp only [List.map_take, List.map_drop]

theorem S_self (ℓ : α → ℝ → ℂ) (a : ℝ) : S ℓ a a = one := by
  funext w
  cases w with
  | nil => simp [S]
  | cons x l => simp [S, J_cons]

theorem S_cuts (ℓ : α → ℝ → ℂ) (hℓ : ∀ x u v, IntervalIntegrable (ℓ x) volume u v)
    (t : ℕ → ℝ) (k : ℕ) : S ℓ (t 0) (t k) = prodL (fun i => S ℓ (t i) (t (i + 1))) k := by
  induction k with
  | zero => exact S_self ℓ (t 0)
  | succ k ih => rw [prodL_succ, ← ih, ← S_chen ℓ hℓ]

theorem S_reflect (ℓ : α → ℝ → ℂ) (hℓ : ∀ x u v, IntervalIntegrable (ℓ x) volume u v)
    (a b : ℝ) (hodd : ∀ x s, ℓ x (2 * b - s) = - ℓ x s) : S ℓ a (2 * b - a) = one := by
  funext w
  cases w with
  | nil => simp [S]
  | cons x l =>
    rw [one_cons]
    refine J_reflect_zero a b _ ?_ ?_ (by simp)
    · intro φ hφ
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hφ
      exact hℓ y
    · intro φ hφ
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hφ
      exact hodd y

end PartC


end TargetO.CurveWords
