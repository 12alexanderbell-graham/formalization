import Closure.CubicTorusDescent

/-!
# O126: the lifting half of `TorusIsometryLift` (target O, run 2026-12-03T1828Z)

Every isometry `φ` of the frozen torus `PiLp 2 (AddCircle 1)` lifts to a Euclidean isometry
`g x = d + A x` of the cover (`A` a linear isometry) with `q ∘ g = φ ∘ q`, and `g` is in reader A's
lift class (`g (x + n) - g x` and `g⁻¹ (x + n) - g⁻¹ x` are lattice vectors): `torusIsometryLift_lift`,
the first conjunct of run 0028Z's named bridge `TorusIsometryLift`. With run 1628Z's descent half
(`torusIsometryLift_descent`) the whole bridge is proved (`torusIsometryLift`).

Route (no covering-space theory, no Mazur–Ulam):
1. `q` is isometric at scale `1/2` (`dist_quotient_of_small`, run 1628Z), and lattice vectors other
   than `0` have norm at least `1`, so a lift of a torus point within `1/4` of a given lift is unique
   (`lift_unique`) and exists (`lift_near`).
2. Near any point `c`, the lifts of `φ ∘ q` within `1/4` of a chosen base lift form a
   distance-preserving map of the ball of radius `1/4`; such a map preserves inner products
   (polarization) and is therefore `d + A (x - c)` with `A` a linear isometry: the images of
   three scaled basis vectors form an orthonormal basis, and both maps have the same inner products
   with it (`local_linear`, `local_lift`).
3. The global candidate `d + A x` from the ball at `0` is continued along the segment from `0` to
   `x` in steps shorter than `1/16`: on each step the new local linear part agrees with `A` on a
   small ball (uniqueness of lifts), hence everywhere (`lift_exists`).
-/

set_option autoImplicit false

open Set

namespace CubicClosure
open OAI.CubicTorus

noncomputable section

/-! ### Lifts near a point -/

theorem lift_unique {y y' : Cover} (h : quotientMap y = quotientMap y') (hd : ‖y - y'‖ < 1) :
    y = y' := by
  rw [quotientMap_eq_iff, mem_lattice_iff] at h
  obtain ⟨n, hn⟩ := h
  by_contra hne
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [ivec_zero, sub_eq_zero] at hn
    exact hne hn
  have := ivec_norm_ge_one n hn0
  rw [← hn] at this
  linarith

theorem lift_near (d : Cover) (t : Torus) :
    ∃ y, quotientMap y = t ∧ ‖y - d‖ = dist t (quotientMap d) := by
  obtain ⟨x, rfl⟩ := quotientMap_surjective t
  obtain ⟨n, hn⟩ := dist_quotient_eq x d
  refine ⟨x - ivec n, ?_, ?_⟩
  · rw [quotientMap_eq_iff]
    have : x - ivec n - x = -ivec n := by abel
    rw [this]
    exact neg_mem (ivec_mem n)
  · rw [hn]
    congr 1
    abel

/-! ### A distance-preserving map of a ball at `0` fixing `0` is linear -/

theorem inner_of_dist {F : Cover → Cover} {r : ℝ} (hr : 0 < r) (hF0 : F 0 = 0)
    (hF : ∀ v w, ‖v‖ < r → ‖w‖ < r → ‖F v - F w‖ = ‖v - w‖)
    (v w : Cover) (hv : ‖v‖ < r) (hw : ‖w‖ < r) :
    inner ℝ (F v) (F w) = inner ℝ v w := by
  have h0 : ‖(0 : Cover)‖ < r := by simpa using hr
  have h1 : ‖F v‖ = ‖v‖ := by simpa [hF0] using hF v 0 hv h0
  have h2 : ‖F w‖ = ‖w‖ := by simpa [hF0] using hF w 0 hw h0
  have h3 := hF v w hv hw
  have e1 := norm_sub_sq_real (F v) (F w)
  have e2 := norm_sub_sq_real v w
  rw [h3, h1, h2] at e1
  linarith

theorem local_linear {F : Cover → Cover} {r : ℝ} (hr : 0 < r) (hF0 : F 0 = 0)
    (hF : ∀ v w, ‖v‖ < r → ‖w‖ < r → ‖F v - F w‖ = ‖v - w‖) :
    ∃ A : Cover ≃ₗᵢ[ℝ] Cover, ∀ v, ‖v‖ < r → F v = A v := by
  classical
  set s : ℝ := r / 2 with hs
  have hs0 : 0 < s := by positivity
  let e : Fin 3 → Cover := fun i => EuclideanSpace.single i (1 : ℝ)
  have hen : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have he : ∀ i, ‖s • e i‖ < r := by
    intro i
    rw [norm_smul, hen, Real.norm_eq_abs, abs_of_pos hs0]
    linarith
  have hee : ∀ i j, inner ℝ (e i) (e j) = if i = j then (1 : ℝ) else 0 := by
    intro i j
    exact orthonormal_iff_ite.mp (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)) i j
  have hinner := inner_of_dist hr hF0 hF
  let w : Fin 3 → Cover := fun i => s⁻¹ • F (s • e i)
  have hon : Orthonormal ℝ w := by
    rw [orthonormal_iff_ite]
    intro i j
    simp only [w, real_inner_smul_left, real_inner_smul_right]
    rw [hinner _ _ (he i) (he j), real_inner_smul_left, real_inner_smul_right, hee]
    have : s⁻¹ * (s⁻¹ * (s * s)) = 1 := by field_simp
    split_ifs <;> simp [this]
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range w) :=
    (hon.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp)).ge
  let ob : OrthonormalBasis (Fin 3) ℝ Cover := OrthonormalBasis.mk hon hsp
  have hob : ∀ i, ob i = w i := fun i => by simp [ob]
  let A : Cover ≃ₗᵢ[ℝ] Cover := (EuclideanSpace.basisFun (Fin 3) ℝ).repr.trans ob.repr.symm
  have hAe : ∀ i, A (e i) = w i := by
    intro i
    have : (EuclideanSpace.basisFun (Fin 3) ℝ).repr (e i) = EuclideanSpace.single i 1 := by
      ext j; simp [e, EuclideanSpace.basisFun_repr]
    simp only [A, LinearIsometryEquiv.trans_apply, this, OrthonormalBasis.repr_symm_single, hob]
  refine ⟨A, fun v hv => ?_⟩
  refine InnerProductSpace.ext_inner_left_basis ob.toBasis (fun j => ?_)
  rw [OrthonormalBasis.coe_toBasis, hob]
  have h1 : inner ℝ (w j) (F v) = inner ℝ (e j) v := by
    simp only [w, real_inner_smul_left]
    rw [hinner _ _ (he j) hv, real_inner_smul_left]
    field_simp
  have h2 : inner ℝ (w j) (A v) = inner ℝ (e j) v := by
    rw [← hAe, LinearIsometryEquiv.inner_map_map]
  rw [h1, h2]

/-! ### Local lifts of a torus isometry -/

theorem local_lift (φ : Torus ≃ᵢ Torus) (c d : Cover) (hd : quotientMap d = φ (quotientMap c)) :
    ∃ A : Cover ≃ₗᵢ[ℝ] Cover, ∀ x, ‖x - c‖ < 1 / 4 →
      quotientMap (d + A (x - c)) = φ (quotientMap x) := by
  have hex : ∀ x, ∃ y, quotientMap y = φ (quotientMap x) ∧
      ‖y - d‖ = dist (φ (quotientMap x)) (quotientMap d) := fun x => lift_near d _
  choose h hq hn using hex
  have hdist : ∀ x, ‖x - c‖ ≤ 1 / 2 → ‖h x - d‖ = ‖x - c‖ := by
    intro x hx
    rw [hn, hd, φ.dist_eq, dist_quotient_of_small _ _ hx]
  let F : Cover → Cover := fun v => h (c + v) - d
  have hF0 : F 0 = 0 := by
    have := hdist c (by simp)
    rw [sub_self, norm_zero, norm_eq_zero] at this
    simp only [F, add_zero]
    exact this
  have hnorm : ∀ v, ‖v‖ < 1 / 4 → ‖h (c + v) - d‖ = ‖v‖ := by
    intro v hv
    have := hdist (c + v) (by rw [add_sub_cancel_left]; linarith)
    rwa [add_sub_cancel_left] at this
  have hF : ∀ v w, ‖v‖ < 1 / 4 → ‖w‖ < 1 / 4 → ‖F v - F w‖ = ‖v - w‖ := by
    intro v w hv hw
    simp only [F, sub_sub_sub_cancel_right]
    have hsmall : ‖h (c + v) - h (c + w)‖ ≤ 1 / 2 := by
      calc ‖h (c + v) - h (c + w)‖ = ‖(h (c + v) - d) - (h (c + w) - d)‖ := by
            congr 1; abel
        _ ≤ ‖h (c + v) - d‖ + ‖h (c + w) - d‖ := norm_sub_le _ _
        _ ≤ 1 / 2 := by rw [hnorm v hv, hnorm w hw]; linarith
    have hvw : ‖(c + v) - (c + w)‖ ≤ 1 / 2 := by
      rw [add_sub_add_left_eq_sub]
      calc ‖v - w‖ ≤ ‖v‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 1 / 2 := by linarith
    rw [← dist_quotient_of_small _ _ hsmall, hq, hq, φ.dist_eq, dist_quotient_of_small _ _ hvw,
      add_sub_add_left_eq_sub]
  obtain ⟨A, hA⟩ := local_linear (by norm_num) hF0 hF
  refine ⟨A, fun x hx => ?_⟩
  have := hA (x - c) hx
  simp only [F, add_sub_cancel] at this
  rw [← this, add_sub_cancel]
  exact hq x

/-! ### Continuation along segments -/

theorem lift_exists (φ : Torus ≃ᵢ Torus) :
    ∃ (d : Cover) (A : Cover ≃ₗᵢ[ℝ] Cover), ∀ x, quotientMap (d + A x) = φ (quotientMap x) := by
  obtain ⟨d, hd⟩ := quotientMap_surjective (φ (quotientMap 0))
  obtain ⟨A, hA⟩ := local_lift φ 0 d hd
  refine ⟨d, A, ?_⟩
  let P : Cover → Prop := fun c => ∀ x, ‖x - c‖ < 1 / 8 → quotientMap (d + A x) = φ (quotientMap x)
  have P0 : P 0 := by
    intro x hx
    have := hA x (by linarith)
    simpa using this
  have step : ∀ c c', P c → ‖c' - c‖ < 1 / 16 → P c' := by
    intro c c' hc hcc'
    have hd' : quotientMap (d + A c') = φ (quotientMap c') := hc c' (by linarith)
    obtain ⟨A', hA'⟩ := local_lift φ c' (d + A c') hd'
    have hagree : ∀ v, ‖v‖ < 1 / 16 → A v = A' v := by
      intro v hv
      have h1 : quotientMap (d + A (c' + v)) = φ (quotientMap (c' + v)) := by
        refine hc _ ?_
        calc ‖c' + v - c‖ = ‖(c' - c) + v‖ := by congr 1; abel
          _ ≤ ‖c' - c‖ + ‖v‖ := norm_add_le _ _
          _ < 1 / 8 := by linarith
      have h2 := hA' (c' + v) (by rw [add_sub_cancel_left]; linarith)
      rw [add_sub_cancel_left] at h2
      have hu := lift_unique (h1.trans h2.symm) (by
        have : d + A (c' + v) - (d + A c' + A' v) = A v - A' v := by rw [map_add]; abel
        rw [this]
        calc ‖A v - A' v‖ ≤ ‖A v‖ + ‖A' v‖ := norm_sub_le _ _
          _ = ‖v‖ + ‖v‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
          _ < 1 := by linarith)
      rw [map_add, ← add_assoc] at hu
      exact add_left_cancel hu
    have hAA : A = A' := by
      ext1 v
      set t : ℝ := 1 / (32 * (‖v‖ + 1)) with ht
      have hpos : 0 < ‖v‖ + 1 := by positivity
      have ht0 : 0 < t := by positivity
      have htv : ‖t • v‖ < 1 / 16 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, ht]
        rw [div_mul_eq_mul_div, one_mul, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg v]
      have := hagree (t • v) htv
      rw [map_smul, map_smul] at this
      exact smul_right_injective Cover ht0.ne' this
    intro x hx
    have := hA' x (by linarith)
    rw [← hAA, add_assoc, ← map_add, add_sub_cancel] at this
    exact this
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * ‖x‖)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (by positivity) hN
  have hchain : ∀ k : ℕ, P (((k : ℝ) / N) • x) := by
    intro k
    induction k with
    | zero => simpa using P0
    | succ k ih =>
      refine step _ _ ih ?_
      have : ((((k + 1 : ℕ) : ℝ) / N) • x - ((k : ℝ) / N) • x) = (1 / (N : ℝ)) • x := by
        rw [← sub_smul]; congr 1; push_cast; ring
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_eq_mul_div,
        one_mul, div_lt_iff₀ hN0]
      linarith
  have := hchain N
  rw [div_self hN0.ne', one_smul] at this
  exact this x (by simp)

/-! ### The lifting half and the whole bridge -/

/-- **Lifting**: every isometry of the frozen torus lifts to a lift-class Euclidean isometry. -/
theorem torusIsometryLift_lift :
    ∀ φ : Torus ≃ᵢ Torus, ∃ g : Cover ≃ᵢ Cover, ReaderA.IsTorusIsometryLift g ∧
      ∀ x, quotientMap (g x) = φ (quotientMap x) := by
  intro φ
  obtain ⟨d, A, hA⟩ := lift_exists φ
  let g : Cover ≃ᵢ Cover := A.toIsometryEquiv.trans (IsometryEquiv.addLeft d)
  have hg : ∀ x, g x = d + A x := fun x => rfl
  have hcomm : ∀ x, quotientMap (g x) = φ (quotientMap x) := fun x => by rw [hg]; exact hA x
  refine ⟨g, fun x n hn => ⟨?_, ?_⟩, hcomm⟩
  · rw [← quotientMap_eq_iff, hcomm, hcomm]
    congr 1
    rw [quotientMap_eq_iff]
    simpa using hn
  · rw [← quotientMap_eq_iff]
    apply φ.injective
    rw [← hcomm, ← hcomm, g.apply_symm_apply, g.apply_symm_apply, quotientMap_eq_iff]
    simpa using hn

/-- **Run 0028Z's named bridge `TorusIsometryLift`, proved** (both conjuncts). -/
theorem torusIsometryLift : TorusIsometryLift :=
  ⟨torusIsometryLift_lift, torusIsometryLift_descent⟩

end

end CubicClosure

#print axioms CubicClosure.torusIsometryLift_lift
#print axioms CubicClosure.torusIsometryLift
