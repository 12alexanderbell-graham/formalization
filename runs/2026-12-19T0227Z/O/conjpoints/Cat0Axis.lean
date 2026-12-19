import OAI.Geometry.ConjugatePoints.ThreeManifold
import Readings.conjpoints

/-!
# O143: OpenAI's shear obstruction on every proper CAT(0) space; general tool: axes of isometries in CN spaces from geodesic segments (run 2026-12-19T0227Z)

OpenAI's library proves the group obstruction behind the manuscript's CAT(0) corollaries,
`NonpositiveMetric.CNMidpoint.cyclic_shear_obstruction`, only for spaces in which every two points
lie on a bi-infinite line parametrized linearly (`∀ s t : ℝ`): a proper CAT(0) space need not have
that (a closed half-plane, a tree with leaves). The hypothesis is used once, to get an axis through
a point of the minset of a fixed-point-free isometry (`exists_minimizing_axis`). This file proves
the axis from geodesic segments alone (Bridson–Haefliger II.6.8), so the obstruction holds on every
proper space that is CAT(0) in reader B's sense (`ReaderB.Conj.IsCAT0`: geodesic segments and the
Bruhat–Tits CN inequality).

* `cnOf`: reader B's CAT(0) gives the library's `CNMidpoint` structure.
* `btw_unique`: in a CN space a point between `a` and `b` is fixed by its distance to `a`.
* `exists_axis`: an isometry with a minimizing point `x` of positive displacement `L` has an axis
  through `x` (`c` isometric, `c 0 = x`, `f (c t) = c (t + L)`): the axis point at `t` is the point
  between `f⁻ᴺ x` and `fᴺ x` at distance `t + N L` from `f⁻ᴺ x`, for any `N` with `|t| ≤ N L`.
* `shear_obstruction_cat0`: the library's obstruction with the line hypothesis replaced by
  reader B's CAT(0); the rest of the proof is the library's (`commuting_common_minimum`,
  `axisShift_commutator`, `axisShift_mul`, `axisShift_self`, `centralizer_line_distance`).
-/

open Set

namespace CPCat0

open OAI.ThreeManifold.NonpositiveMetric

variable {X : Type*} [MetricSpace X]

/-- Geodesic segments, as reader B's `IsCAT0` states them. -/
def Geodesic (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
    ∀ s ∈ Icc (0 : ℝ) (dist x y), ∀ t ∈ Icc (0 : ℝ) (dist x y), dist (γ s) (γ t) = |s - t|

/-- Reader B's CAT(0) gives the library's CN-midpoint structure (midpoint of the segment). -/
noncomputable def cnOf (hX : ReaderB.Conj.IsCAT0 X) : CNMidpoint X where
  mid x y := Classical.choose (hX.1 x y) (dist x y / 2)
  cn x y z := by
    obtain ⟨h0, h1, hiso⟩ := Classical.choose_spec (hX.1 x y)
    have hd : 0 ≤ dist x y := dist_nonneg
    have ha := hiso 0 ⟨le_rfl, hd⟩ (dist x y / 2) ⟨by linarith, by linarith⟩
    have hb := hiso (dist x y) ⟨hd, le_rfl⟩ (dist x y / 2) ⟨by linarith, by linarith⟩
    rw [h0] at ha; rw [h1] at hb
    rw [abs_of_nonpos (by linarith)] at ha
    rw [abs_of_nonneg (by linarith)] at hb
    have := hX.2 z x y (Classical.choose (hX.1 x y) (dist x y / 2)) (by rw [ha]; ring)
      (by rw [hb]; ring)
    rw [dist_comm z x, dist_comm z y, dist_comm z] at this
    exact this

/-- `y` lies between `a` and `b`, at distance `s` from `a`. -/
def Btw (a b : X) (s : ℝ) (y : X) : Prop := dist a y = s ∧ dist y b = dist a b - s

/-- In a CN space a point between `a` and `b` is determined by its distance to `a`. -/
theorem btw_unique (C : CNMidpoint X) {a b y y' : X} {s : ℝ} (hy : Btw a b s y)
    (hy' : Btw a b s y') : y = y' := by
  obtain ⟨h1, h2⟩ := hy; obtain ⟨h1', h2'⟩ := hy'
  have ca := C.cn y y' a
  have cb := C.cn y y' b
  rw [dist_comm y a, dist_comm y' a, h1, h1'] at ca
  rw [h2, h2'] at cb
  set m := C.mid y y'
  have hs : 0 ≤ s := h1 ▸ dist_nonneg
  have ht : 0 ≤ dist a b - s := h2 ▸ dist_nonneg
  have hu : dist m a ≤ s := by
    have : dist m a ^ 2 ≤ s ^ 2 := by nlinarith [sq_nonneg (dist y y')]
    exact (pow_le_pow_iff_left₀ dist_nonneg hs (by norm_num)).1 this
  have hv : dist m b ≤ dist a b - s := by
    have : dist m b ^ 2 ≤ (dist a b - s) ^ 2 := by nlinarith [sq_nonneg (dist y y')]
    exact (pow_le_pow_iff_left₀ dist_nonneg ht (by norm_num)).1 this
  have htri : dist a b ≤ dist m a + dist m b := by
    have := dist_triangle a m b; rw [dist_comm a m] at this; exact this
  have hu' : dist m a = s := by linarith
  rw [hu'] at ca
  have : dist y y' ^ 2 ≤ 0 := by nlinarith
  have : dist y y' = 0 := by nlinarith [dist_nonneg (x := y) (y := y')]
  exact dist_eq_zero.1 this

/-- Moving the left end outward along a geodesic keeps a point between. -/
theorem btw_extend_left {a a' b y : X} {s : ℝ} (hy : Btw a b s y)
    (h : dist a' b = dist a' a + dist a b) : Btw a' b (dist a' a + s) y := by
  obtain ⟨h1, h2⟩ := hy
  have t1 := dist_triangle a' a y
  have t2 := dist_triangle a' y b
  refine ⟨by linarith, by linarith⟩

/-- Moving the right end outward along a geodesic keeps a point between. -/
theorem btw_extend_right {a b b' y : X} {s : ℝ} (hy : Btw a b s y)
    (h : dist a b' = dist a b + dist b b') : Btw a b' s y := by
  obtain ⟨h1, h2⟩ := hy
  have t1 := dist_triangle y b b'
  have t2 := dist_triangle a y b'
  refine ⟨h1, by linarith⟩

/-- An isometry with a minimizing point `x` of positive displacement has an axis through `x`
(Bridson–Haefliger II.6.8(1)), from geodesic segments and CN alone. -/
theorem exists_axis (C : CNMidpoint X) (hgeo : Geodesic X) (f : X ≃ᵢ X) {x : X}
    (hm : ∀ y : X, dist x (f x) ≤ dist y (f y)) (hL : 0 < dist x (f x)) :
    ∃ c : ℝ → X, Isometry c ∧ c 0 = x ∧ ∀ t : ℝ, f (c t) = c (t + dist x (f x)) := by
  set L := dist x (f x) with hLdef
  let P : ℤ → X := fun k => (f ^ k) x
  have hP : ∀ k l : ℤ, dist (P k) (P l) = |(l : ℝ) - k| * L := fun k l =>
    CNMidpoint.minimizing_zpow_dist_pair C f hm k l
  have hfP : ∀ k : ℤ, f (P k) = P (k + 1) := by
    intro k; simp only [P]; rw [add_comm, zpow_add, zpow_one]; rfl
  -- distances between the symmetric orbit points
  have hPN : ∀ N : ℕ, dist (P (-N)) (P N) = 2 * N * L := by
    intro N; rw [hP]; push_cast
    rw [abs_of_nonneg (by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith)]; ring
  -- the point of the segment `[P (-N), P N]` at `t + N L`
  let γ : ℕ → ℝ → X := fun N => Classical.choose (hgeo (P (-N)) (P N))
  have hγ : ∀ N : ℕ, γ N 0 = P (-N) ∧ γ N (dist (P (-N)) (P N)) = P N ∧
      ∀ s ∈ Icc (0 : ℝ) (dist (P (-N)) (P N)), ∀ t ∈ Icc (0 : ℝ) (dist (P (-N)) (P N)),
        dist (γ N s) (γ N t) = |s - t| := fun N => Classical.choose_spec (hgeo (P (-N)) (P N))
  have hγbtw : ∀ (N : ℕ) (s : ℝ), 0 ≤ s → s ≤ 2 * N * L → Btw (P (-N)) (P N) s (γ N s) := by
    intro N s hs0 hs1
    obtain ⟨h0, h1, hiso⟩ := hγ N
    rw [hPN] at h1 hiso
    have hN : (0 : ℝ) ≤ 2 * N * L := mul_nonneg (by positivity) hL.le
    refine ⟨?_, ?_⟩
    · have := hiso 0 ⟨le_rfl, hN⟩ s ⟨hs0, hs1⟩
      rw [h0] at this; rw [this, abs_of_nonpos (by linarith)]; ring
    · have := hiso s ⟨hs0, hs1⟩ (2 * N * L) ⟨hN, le_rfl⟩
      rw [h1] at this; rw [this, hPN, abs_of_nonpos (by linarith)]; ring
  -- a point between at level `N` is between at every level `M ≥ N`
  have hlevel : ∀ (N M : ℕ) (s : ℝ) (y : X), N ≤ M → Btw (P (-N)) (P N) (s + N * L) y →
      Btw (P (-M)) (P M) (s + M * L) y := by
    intro N M s y hNM hy
    have hNMr : (N : ℝ) ≤ M := by exact_mod_cast hNM
    have e1 : dist (P (-M)) (P N) = dist (P (-M)) (P (-N)) + dist (P (-N)) (P N) := by
      rw [hP, hP, hP]; push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith)]; ring
    have y1 := btw_extend_left hy e1
    have e2 : dist (P (-M)) (P M) = dist (P (-M)) (P N) + dist (P N) (P M) := by
      rw [hP, hP, hP]; push_cast
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; ring
    have y2 := btw_extend_right y1 e2
    have : dist (P (-M)) (P (-N)) + (s + N * L) = s + M * L := by
      rw [hP]; push_cast; rw [abs_of_nonneg (by linarith)]; ring
    rw [this] at y2; exact y2
  -- the level of `t`
  let lev : ℝ → ℕ := fun t => ⌈|t| / L⌉₊
  have hlev : ∀ t : ℝ, |t| ≤ lev t * L := by
    intro t
    have := Nat.le_ceil (|t| / L)
    rwa [div_le_iff₀ hL] at this
  let c : ℝ → X := fun t => γ (lev t) (t + lev t * L)
  have hcbtw : ∀ (t : ℝ) (M : ℕ), lev t ≤ M → Btw (P (-M)) (P M) (t + M * L) (c t) := by
    intro t M hM
    apply hlevel (lev t) M t (c t) hM
    have := abs_le.1 (hlev t)
    exact hγbtw (lev t) _ (by linarith) (by linarith)
  -- `c t` is the segment point at every level `M ≥ lev t`
  have hcγ : ∀ (t : ℝ) (M : ℕ), lev t ≤ M → c t = γ M (t + M * L) := by
    intro t M hM
    have hMr : ((lev t : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
    have := abs_le.1 (hlev t)
    have hLM : (lev t : ℝ) * L ≤ M * L := mul_le_mul_of_nonneg_right hMr hL.le
    exact btw_unique C (hcbtw t M hM) (hγbtw M _ (by linarith) (by linarith))
  refine ⟨c, ?_, ?_, ?_⟩
  · -- isometry
    refine Isometry.of_dist_eq fun s t => ?_
    set M := max (lev s) (lev t)
    rw [hcγ s M (le_max_left _ _), hcγ t M (le_max_right _ _)]
    have hs := abs_le.1 (hlev s); have ht := abs_le.1 (hlev t)
    have hMs : ((lev s : ℕ) : ℝ) * L ≤ M * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_left _ _) hL.le
    have hMt : ((lev t : ℕ) : ℝ) * L ≤ M * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_max_right _ _) hL.le
    obtain ⟨-, -, hiso⟩ := hγ M
    rw [hiso _ ⟨by linarith, by rw [hPN]; linarith⟩ _ ⟨by linarith, by rw [hPN]; linarith⟩,
      Real.dist_eq]
    congr 1; ring
  · -- `c 0 = x`
    have h0 := hcbtw 0 (lev 0) le_rfl
    have hx : Btw (P (-(lev 0 : ℕ))) (P (lev 0 : ℕ)) (0 + (lev 0 : ℕ) * L) x := by
      have e0 : P 0 = x := by simp [P]
      refine ⟨?_, ?_⟩
      · rw [← e0, hP]; push_cast; rw [abs_of_nonneg (by have := (Nat.cast_nonneg (lev 0) : (0:ℝ) ≤ lev 0); linarith)]; ring
      · rw [← e0, hP, hPN]; push_cast; rw [abs_of_nonneg (by have := (Nat.cast_nonneg (lev 0) : (0:ℝ) ≤ lev 0); linarith)]; ring
    exact btw_unique C h0 hx
  · -- `f (c t) = c (t + L)`
    intro t
    set N := lev t
    have hy := hcbtw t N le_rfl
    -- apply `f`
    have hfy : Btw (P (-N + 1)) (P (N + 1)) (t + N * L) (f (c t)) := by
      obtain ⟨h1, h2⟩ := hy
      refine ⟨?_, ?_⟩
      · rw [← hfP, f.dist_eq, h1]
      · rw [← hfP, ← hfP, f.dist_eq, f.dist_eq, h2]
    have e1 : dist (P (-((N + 1 : ℕ) : ℤ))) (P (N + 1)) =
        dist (P (-((N + 1 : ℕ) : ℤ))) (P (-N + 1)) + dist (P (-N + 1)) (P (N + 1)) := by
      rw [hP, hP, hP]; push_cast
      rw [abs_of_nonneg (by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith), abs_of_nonneg (by norm_num),
        abs_of_nonneg (by have := (Nat.cast_nonneg N : (0:ℝ) ≤ N); linarith)]; ring
    have y1 := btw_extend_left hfy e1
    have e2 : dist (P (-((N + 1 : ℕ) : ℤ))) (P (-N + 1)) + (t + N * L) =
        (t + L) + ((N + 1 : ℕ) : ℝ) * L := by
      rw [hP]; push_cast; rw [abs_of_nonneg (by norm_num)]; ring
    rw [e2] at y1
    have y1' : Btw (P (-((N + 1 : ℕ) : ℤ))) (P ((N + 1 : ℕ) : ℤ)) ((t + L) + ((N + 1 : ℕ) : ℝ) * L)
        (f (c t)) := by
      have : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by push_cast; ring
      rw [this]; exact y1
    have hlev' : lev (t + L) ≤ N + 1 := by
      apply Nat.ceil_le.2
      rw [div_le_iff₀ hL]; push_cast
      have := hlev t
      have := abs_add_le t L
      rw [abs_of_pos hL] at this
      linarith
    exact btw_unique C y1' (hcbtw (t + L) (N + 1) hlev')

/-- OpenAI's `cyclic_shear_obstruction` on every proper CAT(0) space in reader B's sense:
no line hypothesis. -/
theorem shear_obstruction_cat0 [ProperSpace X] (hX : ReaderB.Conj.IsCAT0 X)
    (f h a b c d : X ≃ᵢ X) (hfmin : (CNMidpoint.minset ⇑f).Nonempty)
    (hhmin : (CNMidpoint.minset ⇑h).Nonempty) (hfpos : ∀ x : X, f x ≠ x)
    (hhpos : ∀ x : X, h x ≠ x) (hfh : Commute f h) (hfa : Commute f a) (hfb : Commute f b)
    (hhc : Commute h c) (hhd : Commute h d) (hrel : h = a * b * a⁻¹ * b⁻¹)
    (hrel2 : h * f = c * d * c⁻¹ * d⁻¹) : False := by
  let C := cnOf hX
  have hgeo : Geodesic X := hX.1
  obtain ⟨x, hx⟩ := hhmin
  have hcom : Function.Commute ⇑f ⇑h := fun y => congrArg (fun e : X ≃ᵢ X => e y) hfh.eq
  obtain ⟨p, hpf, hph⟩ := CNMidpoint.commuting_common_minimum C f.isometry h.isometry
    h.surjective hcom hfmin hx
  have hLf : 0 < dist p (f p) := dist_pos.2 (Ne.symm (hfpos p))
  have hLh : 0 < dist p (h p) := dist_pos.2 (Ne.symm (hhpos p))
  obtain ⟨u, hu, hu0, huf⟩ := exists_axis C hgeo f hpf hLf
  obtain ⟨v, hv, hv0, hvh⟩ := exists_axis C hgeo h hph hLh
  have hτu : CNMidpoint.axisShift u hu h = 0 := by
    rw [hrel]; exact CNMidpoint.axisShift_commutator C u hu hLf huf a b hfa hfb
  have hz : CNMidpoint.axisShift v hv (h * f) = 0 := by
    rw [hrel2]; exact CNMidpoint.axisShift_commutator C v hv hLh hvh c d hhc hhd
  rw [CNMidpoint.axisShift_mul C v hv hLh hvh h f (Commute.refl h) hfh.symm,
    CNMidpoint.axisShift_self C v hv hvh] at hz
  have h1 := CNMidpoint.centralizer_line_distance C u hu hLf huf h hfh (dist p (f p)) 0
  have h2 := CNMidpoint.centralizer_line_distance C v hv hLh hvh f hfh.symm (dist p (h p)) 0
  have hfu : u (dist p (f p)) = f p := by have := huf 0; rw [zero_add, hu0] at this; exact this.symm
  have hhv : v (dist p (h p)) = h p := by have := hvh 0; rw [zero_add, hv0] at this; exact this.symm
  rw [hfu, hu0, hτu] at h1
  rw [hhv, hv0] at h2
  rw [dist_comm (h p) (f p)] at h2
  nlinarith [hLh]

end CPCat0
