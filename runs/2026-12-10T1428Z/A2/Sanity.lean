-- Referee sanity checks for vp-vnp/Statement.lean (anthropics/zeta-23-lean 6bb031d7e), run 2026-12-10T1428Z A2.
-- Compiled with local Lean 4.34.1 / Mathlib d13f23b (NOT the project pin 0df444a); only change: `coeff d p` -> `p.coeff d`.
import Mathlib
open MvPolynomial
universe u
namespace S
-- verbatim copy of vp-vnp/Statement.lean (6bb031d7e) lines 23-96
def Computes {R : Type u} {V : Type} [CommSemiring R] (f : MvPolynomial V R) (s : ℕ) : Prop :=
  ∃ l : ℕ → MvPolynomial V R,
    (∀ k < s, (∃ v : V, l k = X v) ∨ (∃ a : R, l k = C a) ∨
      (∃ i < k, ∃ j < k, l k = l i + l j) ∨ (∃ i < k, ∃ j < k, l k = l i * l j)) ∧
    ∃ k < s, l k = f
noncomputable def perm (F : Type u) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ σ : Equiv.Perm (Fin m), ∏ i, X (σ i, i)
open Classical in
noncomputable def hc (F : Type u) [CommSemiring F] (m : ℕ) : MvPolynomial (Fin m × Fin m) F :=
  ∑ σ : Equiv.Perm (Fin m) with σ.IsCycleOn Set.univ, ∏ i, X (i, σ i)
def Beyond (c : ℝ) (m s : ℕ) : Prop := (m : ℝ) ^ (c * Real.logb 2 m ^ (1 / 3 : ℝ)) < s
def Approximates {F : Type u} {V : Type} [Field F] (f : MvPolynomial V F) (s : ℕ) : Prop :=
  ∃ q : MvPolynomial V (LaurentSeries F), Computes q s ∧
    ∀ (d : V →₀ ℕ) (i : ℤ), i ≤ 0 → (q.coeff d).coeff i = if i = 0 then f.coeff d else 0  -- local Mathlib d13f23b: `coeff d p` is `p.coeff d`
structure Family (F : Type u) [CommSemiring F] where
  vars : ℕ → Type
  [fin : ∀ n, Fintype (vars n)]
  poly : ∀ n, MvPolynomial (vars n) F
attribute [instance] Family.fin
def VP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ a : ℕ, ∀ n, Fintype.card (f.vars n) ≤ n ^ a + a ∧ (f.poly n).totalDegree ≤ n ^ a + a ∧
    Computes (f.poly n) (n ^ a + a)}
def VNP (F : Type u) [CommSemiring F] : Set (Family F) :=
  {f | ∃ (r : ℕ → ℕ) (g : ∀ n, MvPolynomial (f.vars n ⊕ Fin (r n)) F),
    ({ vars := fun n => f.vars n ⊕ Fin (r n), poly := g } : Family F) ∈ VP F ∧
      ∀ n, f.poly n = ∑ e : Fin (r n) → Bool, aeval (Sum.elim X fun i => if e i then 1 else 0) (g n)}
end S
open S

-- (1) parse of Beyond: c * ((logb 2 m) ^ (1/3)), exponent real 1/3 (not ℕ division 1/3 = 0)
example (c : ℝ) (m s : ℕ) :
    Beyond c m s ↔ (m : ℝ) ^ (c * ((Real.logb 2 (m : ℝ)) ^ ((1 : ℝ) / 3))) < (s : ℝ) := Iff.rfl

-- (2) Computes: a variable needs 1 gate, nothing has 0 gates
example {F : Type} [Field F] : Computes (X 0 : MvPolynomial (Fin 1) F) 1 :=
  ⟨fun _ => X 0, fun _ _ => Or.inl ⟨0, rfl⟩, 0, by norm_num, rfl⟩
example {F : Type} [Field F] (f : MvPolynomial (Fin 1) F) : ¬ Computes f 0 := by
  rintro ⟨l, -, k, hk, -⟩; omega

-- (3) the 2x2 permanent: exact polynomial, and a 7-gate circuit (4 inputs, 2 products, 1 sum)
theorem univ_perm_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
theorem perm_two (F : Type) [Field F] :
    perm F 2 = X (0, 0) * X (1, 1) + X (1, 0) * X (0, 1) := by
  rw [perm, univ_perm_two, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two, Equiv.swap_apply_left, Equiv.swap_apply_right]
example (F : Type) [Field F] : Computes (perm F 2) 7 := by
  refine ⟨fun k => if k = 0 then X (0,0) else if k = 1 then X (1,1) else if k = 2 then X (1,0)
      else if k = 3 then X (0,1) else if k = 4 then X (0,0) * X (1,1) else if k = 5 then X (1,0) * X (0,1)
      else X (0,0) * X (1,1) + X (1,0) * X (0,1), fun k hk => ?_, 6, by norm_num, by simp [perm_two]⟩
  interval_cases k
  · exact Or.inl ⟨(0,0), by simp⟩
  · exact Or.inl ⟨(1,1), by simp⟩
  · exact Or.inl ⟨(1,0), by simp⟩
  · exact Or.inl ⟨(0,1), by simp⟩
  · exact Or.inr (Or.inr (Or.inr ⟨0, by norm_num, 1, by norm_num, by simp⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨2, by norm_num, 3, by norm_num, by simp⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨4, by norm_num, 5, by norm_num, by simp⟩))

-- (4) non-vacuity of VP: the family n ↦ x₀ is in VP (a = 1)
example (F : Type) [Field F] : ({ vars := fun _ => Fin 1, poly := fun _ => X 0 } : Family F) ∈ VP F := by
  refine ⟨1, fun n => ⟨by simp, ?_, ⟨fun _ => X 0, fun _ _ => Or.inl ⟨0, rfl⟩, 0, by omega, rfl⟩⟩⟩
  simp [totalDegree_X]

-- (5) a 1-gate circuit is never Beyond (m ≥ 1, c ≥ 0): so the proved theorem forces hc m ≠ 0, perm m ≠ 0
theorem not_beyond_one (c : ℝ) (hc : 0 ≤ c) (m : ℕ) (hm : 1 ≤ m) : ¬ Beyond c m 1 := by
  intro h
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) h1
  have : (1 : ℝ) ≤ (m : ℝ) ^ (c * Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ)) :=
    Real.one_le_rpow h1 (mul_nonneg hc (Real.rpow_nonneg hl _))
  unfold Beyond at h; push_cast at h; linarith
example (F : Type) [Field F] (m : ℕ) : Computes (0 : MvPolynomial (Fin m × Fin m) F) 1 :=
  ⟨fun _ => C 0, fun _ _ => Or.inr (Or.inl ⟨0, rfl⟩), 0, by norm_num, by simp⟩

-- (6) at the proof's constant c = 1/1600^2 the bound is at most m^2 whenever log2 m <= 64 (in fact up to
--     log2 m = (2*1600^2)^3, about 1.3e20): there the theorem says no more than the trivial count of input gates
theorem small_bound (m : ℕ) (hm : 1 ≤ m) (hL : Real.logb 2 m ≤ 64) : Beyond (1 / 1600 ^ 2) m (m ^ 2 + 1) := by
  unfold Beyond
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : 0 ≤ Real.logb 2 (m : ℝ) := Real.logb_nonneg (by norm_num) h1
  have h4 : Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ) ≤ 64 ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hl hL (by norm_num)
  have h5 : (64 : ℝ) ^ (1 / 3 : ℝ) ≤ 64 := Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have he : 1 / 1600 ^ 2 * Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ) ≤ (2 : ℝ) := by
    have : 0 ≤ Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hl _
    have h6 : Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ) ≤ 64 := h4.trans h5
    calc 1 / 1600 ^ 2 * Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ) ≤ 1 / 1600 ^ 2 * 64 := by gcongr
      _ ≤ 2 := by norm_num
  have h7 : (m : ℝ) ^ (1 / 1600 ^ 2 * Real.logb 2 (m : ℝ) ^ (1 / 3 : ℝ)) ≤ (m : ℝ) ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le h1 he
  rw [Real.rpow_two] at h7
  push_cast
  linarith
