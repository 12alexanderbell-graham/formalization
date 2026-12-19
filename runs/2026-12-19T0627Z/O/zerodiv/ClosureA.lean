import Mathlib
import Readings.zerodiv
import ComparatorChallenges.TorsionFreeZeroDivisors

/-! # Target O, family O45 (Kaplansky's zero-divisor conjecture): reader A's classifying space (run 2026-12-19T0627Z).

Open since run 2026-11-27T1428Z, filed there as "deriving [vanishing higher homotopy groups] from the frozen
'contractible covering space of a finite CW complex' needs theory Mathlib lacks (lifting homotopy groups through
covering maps)". At OpenAI's pin (Mathlib d13f23b) it does not: `IsCoveringMap.existsUnique_continuousMap_lifts`
(lifting from a simply connected, locally path-connected domain) and `IsCoveringMap.eq_of_comp_eq` (uniqueness of
lifts) are there. What is proved here, all from Mathlib at the pin:

* `cube_contractible`, `cube_locPathConnected`: the cube `I^N` (`N` finite) is contractible and locally
  path-connected (homeomorphic to a convex subset of `N → ℝ`).
* `genLoop_homotopic_const`: in a contractible space every generalized loop `Iᴺ → E` (boundary to `e₀`) is
  homotopic to the constant loop relative to the boundary, for every finite `N` (explicit homotopies: stretch the
  cube about its centre so that a collar maps to the boundary, then run the contraction with a time that is `0` on
  the boundary and `1` off the collar; the result is the contraction path of `e₀`, which shrinks rel boundary).
* `homotopyGroup_subsingleton`: if `p : E → X` is a surjective covering map and `E` is contractible, then
  `π_n(X, x)` is trivial for every `n ≥ 2` (lift a loop `Iⁿ → X` to `E`; the boundary is path-connected for
  `n ≥ 2`, so the lift sends it to one point; contract the lift in `E`; push the homotopy down by `p`).
* `cs_A`: the frozen `HasFiniteTwoDimensionalClassifyingSpace G` implies reader A's
  `AdmitsFiniteTwoDimClassifyingSpace G`; hence reader A's "Moreover" clause and full Theorem 1.1 close from the
  frozen `MainTheorem` (`A_moreover`, `A_full`). -/

namespace TargetO.ZeroDivA

open unitInterval Topology Topology.Homotopy ContinuousMap

/-! ## The cube is contractible and locally path-connected. -/

/-- The cube as a convex subset of `N → ℝ`. -/
def cubeSet (N : Type) : Set (N → ℝ) := Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1

theorem convex_cubeSet (N : Type) : Convex ℝ (cubeSet N) :=
  convex_pi fun _ _ => convex_Icc 0 1

/-- `I^N` is homeomorphic to `cubeSet N`. -/
def cubeHomeo (N : Type) : (N → I) ≃ₜ cubeSet N where
  toFun t := ⟨fun i => (t i : ℝ), fun i _ => (t i).2⟩
  invFun s := fun i => ⟨s.1 i, s.2 i (Set.mem_univ i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    Continuous.subtype_mk (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)) _
  continuous_invFun :=
    continuous_pi fun i => Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

theorem cube_contractible (N : Type) [Finite N] : ContractibleSpace (N → I) := by
  have : ContractibleSpace (cubeSet N) :=
    (convex_cubeSet N).contractibleSpace ⟨0, fun i _ => ⟨le_refl _, zero_le_one⟩⟩
  exact (cubeHomeo N).contractibleSpace

theorem cube_locPathConnected (N : Type) [Finite N] : LocallyPathConnectedSpace (N → I) := by
  have : LocallyPathConnectedSpace (cubeSet N) := (convex_cubeSet N).locallyPathConnectedSpace
  exact (cubeHomeo N).isOpenEmbedding.locallyPathConnectedSpace

/-! ## Contractible spaces have trivial homotopy groups (rel boundary). -/

/-- Stretch `[0,1]` about `1/2` by the factor `1 + s`, clamped to `[0,1]`. -/
noncomputable def stretch (s r : I) : I :=
  Set.projIcc 0 1 zero_le_one ((1 + (s : ℝ)) * ((r : ℝ) - 1 / 2) + 1 / 2)

theorem continuous_stretch : Continuous fun q : I × I => stretch q.1 q.2 :=
  continuous_projIcc.comp (by fun_prop)

theorem stretch_zero (r : I) : stretch 0 r = r := by
  unfold stretch
  have : (1 + ((0 : I) : ℝ)) * ((r : ℝ) - 1 / 2) + 1 / 2 = r := by simp
  rw [this, Set.projIcc_of_mem _ r.2]

theorem stretch_left (s : I) : stretch s 0 = 0 := by
  unfold stretch
  rw [Set.projIcc_of_le_left]
  · rfl
  · have := s.2.1
    push_cast; nlinarith

theorem stretch_right (s : I) : stretch s 1 = 1 := by
  unfold stretch
  rw [Set.projIcc_of_right_le]
  · rfl
  · have := s.2.1
    push_cast; nlinarith

theorem stretch_one_of_le (r : I) (h : (r : ℝ) ≤ 1 / 4) : stretch 1 r = 0 := by
  unfold stretch
  rw [Set.projIcc_of_le_left]
  · rfl
  · push_cast; linarith

theorem stretch_one_of_ge (r : I) (h : 3 / 4 ≤ (r : ℝ)) : stretch 1 r = 1 := by
  unfold stretch
  rw [Set.projIcc_of_right_le]
  · rfl
  · push_cast; linarith

/-- A bump on `[0,1]`: `0` at the ends, `1` on `[1/4, 3/4]`. -/
noncomputable def bump (r : I) : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one (4 * min (r : ℝ) (1 - r))

theorem continuous_bump : Continuous bump :=
  continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))

theorem bump_zero : bump 0 = 0 := by
  unfold bump; rw [Set.projIcc_of_le_left]; simp

theorem bump_one : bump 1 = 0 := by
  unfold bump; rw [Set.projIcc_of_le_left]; simp

theorem bump_mid (r : I) (h1 : 1 / 4 < (r : ℝ)) (h2 : (r : ℝ) < 3 / 4) : bump r = 1 := by
  unfold bump
  rw [Set.projIcc_of_right_le]
  rcases min_cases (r : ℝ) (1 - r) with ⟨h, -⟩ | ⟨h, -⟩ <;> (rw [h]; linarith)

variable {N : Type} [Fintype N]

/-- The time profile: `0` on the boundary of the cube, `1` on the inner cube `[1/4, 3/4]ᴺ`. -/
noncomputable def prof (t : N → I) : ℝ := ∏ i, bump (t i)

theorem continuous_prof : Continuous (prof (N := N)) :=
  continuous_finsetProd _ fun i _ => continuous_bump.comp (continuous_apply i)

theorem prof_boundary {t : N → I} (ht : t ∈ Cube.boundary N) : prof t = 0 := by
  obtain ⟨i, hi⟩ := ht
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rcases hi with hi | hi <;> rw [hi]
  exacts [bump_zero, bump_one]

/-- Clamp a real time into `I`. -/
noncomputable def clampI (a : ℝ) : I := Set.projIcc 0 1 zero_le_one a

theorem clampI_zero : clampI 0 = 0 := by
  unfold clampI; rw [Set.projIcc_left]; rfl

theorem clampI_one : clampI 1 = 1 := by
  unfold clampI; rw [Set.projIcc_right]; rfl

variable {E : Type} [TopologicalSpace E]

/-- Every generalized loop in a contractible space is homotopic to the constant loop rel the boundary. -/
theorem genLoop_homotopic_const [ContractibleSpace E] (e₀ : E) (F : Ω^ N E e₀) :
    GenLoop.Homotopic F GenLoop.const := by
  obtain ⟨c, ⟨H⟩⟩ := id_nullhomotopic E
  have H0 : ∀ y, H (0, y) = y := fun y => by simp
  have H1 : ∀ y, H (1, y) = c := fun y => by simp
  have hFb : ∀ y ∈ Cube.boundary N, F y = e₀ := GenLoop.boundary F
  -- the middle map: the contraction path of `e₀`, read off at time `prof t`
  let M : C(N → I, E) :=
    ⟨fun t => H (clampI (prof t), e₀), by
      have : Continuous fun t : N → I => clampI (prof t) := continuous_projIcc.comp continuous_prof
      fun_prop⟩
  have hstretch_bd : ∀ (s : I) (t : N → I), t ∈ Cube.boundary N →
      (fun i => stretch s (t i)) ∈ Cube.boundary N := by
    rintro s t ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rcases hi with hi | hi
    · left; simp only [hi, stretch_left]
    · right; simp only [hi, stretch_right]
  -- first homotopy: F ≃ M rel boundary
  have K : (F : C(N → I, E)).HomotopyRel M (Cube.boundary N) :=
    { toFun := fun q => H (clampI (q.1 * prof q.2), F (fun i => stretch q.1 (q.2 i)))
      continuous_toFun := by
        have h1 : Continuous fun q : I × (N → I) => clampI (q.1 * prof q.2) :=
          continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst |>.mul
            (continuous_prof.comp continuous_snd))
        have h2 : Continuous fun q : I × (N → I) => fun i => stretch q.1 (q.2 i) :=
          continuous_pi fun i => continuous_stretch.comp
            (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
        exact H.continuous.comp (h1.prodMk (F.1.continuous.comp h2))
      map_zero_left := fun t => by
        simp only [Set.Icc.coe_zero, zero_mul, clampI_zero, stretch_zero, H0]
        rfl
      map_one_left := fun t => by
        simp only [Set.Icc.coe_one, one_mul]
        show H (clampI (prof t), F fun i => stretch 1 (t i)) = H (clampI (prof t), e₀)
        by_cases hc : ∃ i, (t i : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t i : ℝ)
        · obtain ⟨i, hi⟩ := hc
          rw [hFb]
          refine ⟨i, ?_⟩
          rcases hi with hi | hi
          · left; exact stretch_one_of_le _ hi
          · right; exact stretch_one_of_ge _ hi
        · push Not at hc
          have hp : prof t = 1 := Finset.prod_eq_one fun i _ => bump_mid _ (hc i).1 (hc i).2
          rw [hp, clampI_one, H1, H1]
      prop' := fun s t ht => by
        show H (clampI (s * prof t), F fun i => stretch s (t i)) = F t
        rw [prof_boundary ht, mul_zero, clampI_zero, H0, hFb _ (hstretch_bd s t ht), hFb t ht] }
  -- second homotopy: const ≃ M rel boundary
  have L : (GenLoop.const : Ω^ N E e₀).1.HomotopyRel M (Cube.boundary N) :=
    { toFun := fun q => H (clampI (q.1 * prof q.2), e₀)
      continuous_toFun := by
        have h1 : Continuous fun q : I × (N → I) => clampI (q.1 * prof q.2) :=
          continuous_projIcc.comp (continuous_subtype_val.comp continuous_fst |>.mul
            (continuous_prof.comp continuous_snd))
        exact H.continuous.comp (h1.prodMk continuous_const)
      map_zero_left := fun t => by
        simp only [Set.Icc.coe_zero, zero_mul, clampI_zero, H0]
        rfl
      map_one_left := fun t => by
        simp only [Set.Icc.coe_one, one_mul]
        rfl
      prop' := fun s t ht => by
        show H (clampI (s * prof t), e₀) = e₀
        rw [prof_boundary ht, mul_zero, clampI_zero, H0] }
  exact ContinuousMap.HomotopicRel.trans ⟨K⟩ (ContinuousMap.HomotopicRel.symm ⟨L⟩)

/-! ## Covering spaces with contractible total space: `π_n` vanishes for `n ≥ 2`. -/

/-- Lifts of a map through a covering map are constant along a path whose image the map sends to the base point. -/
theorem lift_const_along {X : Type} [TopologicalSpace X] {p : E → X} (hp : IsCoveringMap p) {A : Type}
    [TopologicalSpace A] (F : C(A, E)) (x : X) (γ : C(I, A)) (hγ : ∀ s, p (F (γ s)) = x) :
    F (γ 1) = F (γ 0) := by
  have h := hp.eq_of_comp_eq (g₁ := fun s => F (γ s)) (g₂ := fun _ => F (γ 0))
    (F.continuous.comp γ.continuous) continuous_const (by funext s; simp [hγ]) 0 rfl
  exact congrFun h 1

theorem homotopyGroup_subsingleton {X : Type} [TopologicalSpace X] [ContractibleSpace E] {p : E → X}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (x : X) (n : ℕ) (hn : 2 ≤ n) :
    Subsingleton (π_ n X x) := by
  have := cube_contractible (Fin n)
  have := cube_locPathConnected (Fin n)
  have : SimplyConnectedSpace (Fin n → I) := SimplyConnectedSpace.ofContractible _
  obtain ⟨e₀, he₀⟩ := hs x
  have i0 : Fin n := ⟨0, by omega⟩
  have key : ∀ f : Ω^ (Fin n) X x, GenLoop.Homotopic f GenLoop.const := by
    intro f
    have h0 : (0 : Fin n → I) ∈ Cube.boundary (Fin n) := ⟨i0, Or.inl rfl⟩
    obtain ⟨F, ⟨hF0, hF⟩, -⟩ :=
      hp.existsUnique_continuousMap_lifts (f : C(Fin n → I, X)) 0 e₀ (by rw [he₀]; exact (f.2 0 h0).symm)
    have hpF : ∀ y, p (F y) = f y := fun y => congrFun hF y
    -- along a path in the boundary, the lift is constant
    have along : ∀ γ : C(I, Fin n → I), (∀ s, γ s ∈ Cube.boundary (Fin n)) → F (γ 1) = F (γ 0) :=
      fun γ hγ => lift_const_along hp F x γ fun s => by rw [hpF]; exact f.2 _ (hγ s)
    -- scaling a point with a zero coordinate to the corner `0`
    have zero_case : ∀ y : Fin n → I, (∃ i, y i = 0) → F y = e₀ := by
      rintro y ⟨i, hi⟩
      let γ : C(I, Fin n → I) := ⟨fun s j => s * y j, by fun_prop⟩
      have := along γ fun s => ⟨i, Or.inl (by simp [γ, hi])⟩
      simp only [γ, ContinuousMap.coe_mk, one_mul, zero_mul] at this
      exact this.trans hF0
    have hbd : ∀ y ∈ Cube.boundary (Fin n), F y = e₀ := by
      rintro y ⟨i, hi | hi⟩
      · exact zero_case y ⟨i, hi⟩
      · -- move another coordinate `j` to `0` inside the face `y i = 1`
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
          by_cases h : i = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
        let γ : C(I, Fin n → I) := ⟨fun s => Function.update y j (s * y j), by
          refine continuous_pi fun k => ?_
          by_cases hk : k = j
          · subst hk; simp only [Function.update_self]; fun_prop
          · simp only [Function.update_of_ne hk]; exact continuous_const⟩
        have h1 := along γ fun s => ⟨i, Or.inr (by simp [γ, Function.update_of_ne hj.symm, hi])⟩
        have hγ1 : γ 1 = y := by simp [γ]
        rw [hγ1] at h1
        rw [h1]
        exact zero_case _ ⟨j, by simp [γ]⟩
    let Fl : Ω^ (Fin n) E e₀ := ⟨F, hbd⟩
    have hE := genLoop_homotopic_const e₀ Fl
    have hX := ContinuousMap.HomotopicRel.comp_continuousMap hE ⟨p, hp.continuous⟩
    have e1 : (ContinuousMap.mk p hp.continuous).comp (Fl : C(Fin n → I, E)) = (f : C(Fin n → I, X)) :=
      ContinuousMap.ext fun y => hpF y
    have e2 : (ContinuousMap.mk p hp.continuous).comp ((GenLoop.const : Ω^ (Fin n) E e₀) : C(Fin n → I, E)) =
        ((GenLoop.const : Ω^ (Fin n) X x) : C(Fin n → I, X)) :=
      ContinuousMap.ext fun y => by simp [GenLoop.const_apply, he₀]
    rw [e1, e2] at hX
    exact hX
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun f g => ?_⟩
  exact (Quotient.sound (key f)).trans (Quotient.sound (key g)).symm

/-! ## Reader A's classifying space from the frozen one. -/

open OAI.TorsionFreeZeroDivisors

theorem cs_A (G : Type) [Group G] (h : HasFiniteTwoDimensionalClassifyingSpace G) :
    ReaderA.AdmitsFiniteTwoDimClassifyingSpace G := by
  obtain ⟨X, topX, hT2, hpc, cw, hfin, hdim, -, x, ⟨e⟩, E, topE, hE, p, hp, hsurj⟩ := h
  exact ⟨X, topX, hT2, cw, hfin, hdim, hpc, x, ⟨e.symm⟩,
    fun n hn => homotopyGroup_subsingleton hp hsurj x n hn⟩

theorem A_moreover (H : MainTheorem) : type_of% @ReaderA.reading_thm_1_1_moreover := by
  obtain ⟨G, _, -, -, hcs, α, β, hα, hβ, h⟩ := H
  exact ⟨G, _, ⟨α, β, hα, hβ, h⟩, cs_A G hcs⟩

theorem A_full (H : MainTheorem) : type_of% @ReaderA.reading_thm_1_1_full := by
  obtain ⟨G, _, hfp, htf, hcs, α, β, hα, hβ, h⟩ := H
  exact ⟨G, _, hfp, htf, ⟨α, β, hα, hβ, h⟩, cs_A G hcs⟩

end TargetO.ZeroDivA

#print axioms TargetO.ZeroDivA.homotopyGroup_subsingleton
#print axioms TargetO.ZeroDivA.cs_A
#print axioms TargetO.ZeroDivA.A_moreover
#print axioms TargetO.ZeroDivA.A_full
