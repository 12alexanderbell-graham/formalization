import Closure.CubicTorusRegion

/-!
# O126: the descent half of `TorusIsometryLift` (target O, auditor run 2026-12-03T1628Z)

The frozen torus distance is the lattice distance of the cover: for every `x y`,
`dist (q x) (q y) ≤ ‖x - y - n‖` for every integer vector `n`, with equality at `n = round (x - y)`
(`dist_quotient_le`, `dist_quotient_eq`). Hence a Euclidean isometry `g` of reader A's lift class
(`g (x + n) - g x` and `g⁻¹ (x + n) - g⁻¹ x` in the lattice) descends to an isometry of the frozen
torus with `q ∘ g = φ ∘ q` (`descend`): the second conjunct of run 0028Z's `TorusIsometryLift`
(`torusIsometryLift_descent`). The first conjunct (every torus isometry lifts) stays open.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-- Integer vector as a cover point. -/
def ivec (n : Fin 3 → ℤ) : Cover := WithLp.toLp 2 (fun i => (n i : ℝ))

theorem ivec_mem (n : Fin 3 → ℤ) : ivec n ∈ ReaderA.lattice := fun i => ⟨n i, rfl⟩

theorem mem_lattice_iff (v : Cover) : v ∈ ReaderA.lattice ↔ ∃ n, v = ivec n := by
  constructor
  · intro h
    choose n hn using h
    exact ⟨n, by ext i; exact hn i⟩
  · rintro ⟨n, rfl⟩; exact ivec_mem n

theorem dist_torus_sq (s t : Torus) : dist s t ^ 2 = ∑ i, ‖s i - t i‖ ^ 2 := by
  rw [dist_eq_norm, torus_norm_sq]; rfl

theorem quotientMap_sub (x y : Cover) (i : Fin 3) :
    quotientMap x i - quotientMap y i = (((x i - y i : ℝ)) : AddCircle (1 : ℝ)) := by
  rw [quotientMap_apply, quotientMap_apply, AddCircle.coe_sub]

theorem dist_quotient_le (x y : Cover) (n : Fin 3 → ℤ) :
    dist (quotientMap x) (quotientMap y) ≤ ‖x - y - ivec n‖ := by
  have h : dist (quotientMap x) (quotientMap y) ^ 2 ≤ ‖x - y - ivec n‖ ^ 2 := by
    rw [dist_torus_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [quotientMap_sub]
    have h1 := coord_norm_le (x i - y i) (n i)
    have h0 : 0 ≤ ‖(((x i - y i : ℝ)) : AddCircle (1 : ℝ))‖ := norm_nonneg _
    have : (x - y - ivec n) i = x i - y i - n i := by simp [ivec]
    rw [this, Real.norm_eq_abs, sq_abs]
    rw [← sq_abs (x i - y i - n i)]
    exact pow_le_pow_left₀ h0 h1 2
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h

theorem dist_quotient_eq (x y : Cover) :
    ∃ n, dist (quotientMap x) (quotientMap y) = ‖x - y - ivec n‖ := by
  refine ⟨fun i => round (x i - y i), ?_⟩
  have h : dist (quotientMap x) (quotientMap y) ^ 2 = ‖x - y - ivec (fun i => round (x i - y i))‖ ^ 2 := by
    rw [dist_torus_sq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [quotientMap_sub, UnitAddCircle.norm_eq]
    have : (x - y - ivec (fun i => round (x i - y i))) i = x i - y i - round (x i - y i) := by simp [ivec]
    rw [this, Real.norm_eq_abs]
  exact (pow_left_inj₀ dist_nonneg (norm_nonneg _) two_ne_zero).mp h

theorem quotientMap_eq_iff (x y : Cover) : quotientMap x = quotientMap y ↔ x - y ∈ ReaderA.lattice := by
  constructor
  · intro h
    have hd : dist (quotientMap x) (quotientMap y) = 0 := by rw [h, dist_self]
    obtain ⟨n, hn⟩ := dist_quotient_eq x y
    rw [hd] at hn
    have : x - y - ivec n = 0 := norm_eq_zero.mp hn.symm
    rw [sub_eq_zero] at this
    rw [this]; exact ivec_mem n
  · intro h
    rw [mem_lattice_iff] at h
    obtain ⟨n, hn⟩ := h
    have hd := dist_quotient_le x y n
    rw [hn, sub_self, norm_zero] at hd
    exact dist_le_zero.mp hd

theorem quotientMap_surjective : Function.Surjective quotientMap := by
  intro t
  choose y hy using fun i => exists_rep (t i)
  exact ⟨WithLp.toLp 2 y, by ext i; exact (hy i).1⟩

/-- A lift-class isometry respects the quotient. -/
theorem lift_respects (g : Cover ≃ᵢ Cover) (hg : ReaderA.IsTorusIsometryLift g) (x y : Cover)
    (h : quotientMap x = quotientMap y) : quotientMap (g x) = quotientMap (g y) := by
  rw [quotientMap_eq_iff] at h ⊢
  have hx : x = y + (x - y) := by abel
  have := (hg y (x - y) h).1
  rw [← hx] at this
  exact this

theorem lift_dist_le (g : Cover ≃ᵢ Cover) (hg : ReaderA.IsTorusIsometryLift g) (x y : Cover) :
    dist (quotientMap (g x)) (quotientMap (g y)) ≤ dist (quotientMap x) (quotientMap y) := by
  obtain ⟨n, hn⟩ := dist_quotient_eq x y
  rw [hn]
  obtain ⟨m, hm⟩ := (mem_lattice_iff _).mp (hg y (ivec n) (ivec_mem n)).1
  have h1 := dist_quotient_le (g x) (g y) m
  have h2 : ‖g x - g y - ivec m‖ = ‖x - y - ivec n‖ := by
    have : g x - g y - ivec m = g x - g (y + ivec n) := by rw [← hm]; abel
    rw [this, ← dist_eq_norm, g.dist_eq, dist_eq_norm]; congr 1; abel
  linarith

theorem symm_lift (g : Cover ≃ᵢ Cover) (hg : ReaderA.IsTorusIsometryLift g) :
    ReaderA.IsTorusIsometryLift g.symm :=
  fun x n hn => ⟨(hg x n hn).2, by simpa using (hg x n hn).1⟩

/-- **Descent**: a lift-class Euclidean isometry induces a frozen torus isometry. -/
theorem descend (g : Cover ≃ᵢ Cover) (hg : ReaderA.IsTorusIsometryLift g) :
    ∃ φ : Torus ≃ᵢ Torus, ∀ x, quotientMap (g x) = φ (quotientMap x) := by
  classical
  let rep : Torus → Cover := fun t => Classical.choose (quotientMap_surjective t)
  have hrep : ∀ t, quotientMap (rep t) = t := fun t => Classical.choose_spec (quotientMap_surjective t)
  let F : Torus → Torus := fun t => quotientMap (g (rep t))
  let G : Torus → Torus := fun t => quotientMap (g.symm (rep t))
  have hF : ∀ x, F (quotientMap x) = quotientMap (g x) := fun x =>
    lift_respects g hg _ _ (hrep _)
  have hG : ∀ x, G (quotientMap x) = quotientMap (g.symm x) := fun x =>
    lift_respects g.symm (symm_lift g hg) _ _ (hrep _)
  have hFG : ∀ t, F (G t) = t := by
    intro t; obtain ⟨x, rfl⟩ := quotientMap_surjective t
    rw [hG, hF, g.apply_symm_apply]
  have hGF : ∀ t, G (F t) = t := by
    intro t; obtain ⟨x, rfl⟩ := quotientMap_surjective t
    rw [hF, hG, g.symm_apply_apply]
  have hiso : Isometry F := by
    refine Isometry.of_dist_eq (fun s t => ?_)
    obtain ⟨x, rfl⟩ := quotientMap_surjective s
    obtain ⟨y, rfl⟩ := quotientMap_surjective t
    rw [hF, hF]
    refine le_antisymm (lift_dist_le g hg x y) ?_
    have := lift_dist_le g.symm (symm_lift g hg) (g x) (g y)
    simpa using this
  refine ⟨{ toFun := F, invFun := G, left_inv := hGF, right_inv := hFG, isometry_toFun := hiso }, ?_⟩
  intro x
  exact (hF x).symm

theorem ivec_zero : ivec 0 = 0 := by ext i; simp [ivec]

theorem ivec_norm_ge_one (n : Fin 3 → ℤ) (hn : n ≠ 0) : 1 ≤ ‖ivec n‖ := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  have h1 : (1 : ℝ) ≤ |(n i : ℝ)| := by
    have : (1 : ℤ) ≤ |n i| := Int.one_le_abs hi
    exact_mod_cast this
  calc (1 : ℝ) ≤ |(n i : ℝ)| := h1
    _ = ‖(ivec n) i‖ := by simp [ivec, Real.norm_eq_abs]
    _ ≤ ‖ivec n‖ := PiLp.norm_apply_le (ivec n) i

/-- **The quotient is isometric at scale 1/2**: `dist (q x) (q y) = ‖x - y‖` when `‖x - y‖ ≤ 1/2`
(the first step towards lifting torus isometries locally). -/
theorem dist_quotient_of_small (x y : Cover) (h : ‖x - y‖ ≤ 1 / 2) :
    dist (quotientMap x) (quotientMap y) = ‖x - y‖ := by
  obtain ⟨n, hn⟩ := dist_quotient_eq x y
  refine le_antisymm ?_ ?_
  · have := dist_quotient_le x y 0
    rwa [ivec_zero, sub_zero] at this
  · rw [hn]
    by_cases h0 : n = 0
    · subst h0; rw [ivec_zero, sub_zero]
    · have h1 := ivec_norm_ge_one n h0
      have h2 : ‖ivec n‖ ≤ ‖x - y - ivec n‖ + ‖x - y‖ := by
        have := norm_sub_le (x - y) (x - y - ivec n)
        simp only [sub_sub_cancel] at this
        linarith [norm_sub_rev (x - y) (x - y - ivec n)]
      linarith

/-- The second conjunct of run 0028Z's `TorusIsometryLift`. -/
theorem torusIsometryLift_descent :
    ∀ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g →
      ∃ φ : Torus ≃ᵢ Torus, ∀ x, quotientMap (g x) = φ (quotientMap x) :=
  descend

end

end CubicClosure

#print axioms CubicClosure.dist_quotient_le
#print axioms CubicClosure.torusIsometryLift_descent
#print axioms CubicClosure.dist_quotient_of_small
