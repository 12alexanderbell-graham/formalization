import Readings.symplectic
import ComparatorChallenges.BallPacking

/-!
# Closure of the symplectic family (O112) against `OAI.HigherDimensionalBallPacking.main_theorem`

Frozen challenge: `ComparatorChallenges/BallPacking.lean` (`main_theorem`, both directions).
The necessity-only challenge `BallPackingNecessity` declares the same names and is closed in
`Closure2.lean`.

## Bridges (all proved here, no missing bridge)

* `GPack`: a generic packing predicate over a real normed space (one map per ball, open domain
  containing the closed ball, `C^∞` on it, injective on it, derivative preserving a bilinear
  expression `ω`, closed ball mapped into a target `T`, images of the closed balls pairwise disjoint).
* `isEmbedding_of_good` (the main bridge): on `Fin n → ℂ`, an injective `C^∞` map on an open `U`
  whose derivative preserves `standardForm` has `Topology.IsEmbedding (fun x : U => f x)`.
  Proof: `standardForm` is nondegenerate (`ω₀(u, i·u) = ∑ |u_j|²`), so `fderiv ℝ f x` is injective,
  hence surjective (`LinearMap.injective_iff_surjective`); `ContDiffAt.hasStrictFDerivAt` and
  `HasStrictFDerivAt.map_nhds_eq_of_surj` make the restriction an open map
  (`IsOpenMap.of_nhds_le`), and `IsOpenEmbedding.of_continuous_injective_isOpenMap` concludes.
  Conversely `IsEmbedding` gives `InjOn`. Hence `hasPacking_iff : HasPacking ↔ GPack … openBall`.
* `interior_closedBall`: for `0 < R`, `interior (closedBall n R) = openBall n R` (scaling
  `(1+t)•z` for `t > 0` leaves the closed ball when `capacity z = R > 0`).
* Reader A (`Fin n → ℂ`, `‖z_j‖²`, target `interior`, `MapsTo f U target`): `A_iff`; the domain
  is shrunk to `U ∩ f⁻¹(openBall R)` for the frozen-to-reader direction.
* Readers B, C (`(Fin n → ℝ) × (Fin n → ℝ)`): transport along the real-linear equivalence
  `eC n : (x, y) ↦ (x_j + i y_j)_j` (`gpack_transport_iff`), which carries the readers' `ω₀` to
  `standardForm`, the readers' balls to `closedBall`, and `interior` to `interior`.
* Index convention: `ineq_iff` (frozen `i ≠ j` vs readers' `i < j`).

## Links

Reader A
* `reading_main` → `closure_A_main` (closed, `main_theorem` + `A_iff` + `ineq_iff`).
* `reading_only_if` → `closure_A_only_if` (closed, `main_theorem`).
* `reading_abstract` (`i ≠ j`) → `closure_A_abstract` (closed, `main_theorem`).
* `reading_one_ball_vacuous` → `closure_A_one_ball_vacuous` (closed, no frozen theorem needed).
* `reading_one_ball` → `closure_A_one_ball` (closed, `main_theorem` at `k = 1`).

Reader C
* `reading_symplectic_ball_packing` → `closure_C_main` (closed, `main_theorem`).
* `reading_symplectic_packing_only_if` → `closure_C_only_if` (closed, `main_theorem`).
* `reading_symplectic_abstract_sentence` → `closure_C_abstract` (closed, `main_theorem`).
* `reading_symplectic_one_ball` → `closure_C_one_ball` (closed, `main_theorem`).

Reader B — its embeddings are `ContDiffOn ℝ ⊤ f U`, and `⊤ : WithTop ℕ∞` is `ω`
(real-analytic), not `∞`. So reader B's packing notion is stronger than the frozen one.
* `readingOnlyIf` → `closure_B_only_if` (closed: analytic ⇒ smooth, then `main_theorem`).
* `readingOneBallVacuous` → `closure_B_one_ball_vacuous` (closed, direct).
* `readingOneBall` → `closure_B_one_ball` (closed: `→` by `main_theorem`; `←` directly, the
  identity map is analytic).
* `readingMain`, `readingAbstract` → GAP for the `←` direction (`→` is `closure_B_only_if`, and
  for `readingAbstract` with `i ≠ j` likewise `closure_B_abstract_mp`). The frozen theorem only
  produces `C^∞` embeddings; reader B asks for real-analytic ones. `gap_B_analytic` proves that
  the frozen embedding notion admits maps reader B rejects: the shear
  `(x, y) ↦ (x, y + expNegInvGlue(x₀) e₀)` is (after `eC 3`) a frozen `SymplecticOn univ` map
  but is not `ContDiffOn ℝ ⊤` on any open set containing `0`. Turning the frozen `C^∞` packings
  into analytic ones would need an analytic approximation theorem for symplectic embeddings,
  which is absent from Mathlib (and not part of the frozen statement).

## Findings
* The frozen statement matches the paper's Theorem / abstract: closed source balls by capacity
  `π ∑ |z_j|²`, open target `{capacity < R}` (= `Int B(R)`, `interior_closedBall`), `i ≠ j`
  (abstract; equivalent to `i < j`, `ineq_iff`), embeddings defined on an open neighbourhood.
  The frozen embedding asks `IsEmbedding` of `f|U` where the readers ask `InjOn`; these agree
  (`isEmbedding_of_good`). The frozen hypothesis is satisfiable (`hasPacking_example`).
-/

namespace SymplecticClosure

open Set Topology Filter
open scoped ContDiff

noncomputable section

/-! ## Generic packing predicate and transport -/

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An injective `C^∞` map on an open set whose derivative preserves `ω`. -/
def Good (w : E → E → ℝ) (U : Set E) (f : E → E) : Prop :=
  IsOpen U ∧ ContDiffOn ℝ ∞ f U ∧ InjOn f U ∧
    ∀ x ∈ U, ∀ u v : E, w (fderiv ℝ f x u) (fderiv ℝ f x v) = w u v

/-- Generic packing of the balls `ball (r i)` into `T`. -/
def GPack (w : E → E → ℝ) (ball : ℝ → Set E) (T : Set E) (k : ℕ) (r : Fin k → ℝ) : Prop :=
  ∃ (U : Fin k → Set E) (f : Fin k → E → E),
    (∀ i, Good w (U i) (f i) ∧ ball (r i) ⊆ U i ∧ MapsTo (f i) (ball (r i)) T) ∧
    ∀ i j, i ≠ j → Disjoint (f i '' ball (r i)) (f j '' ball (r j))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem good_transport (e : E ≃L[ℝ] F) {ω₁ : E → E → ℝ} {ω₂ : F → F → ℝ}
    (hω : ∀ a b, ω₂ (e a) (e b) = ω₁ a b) {U : Set E} {f : E → E} (h : Good ω₁ U f) :
    Good ω₂ (e.symm ⁻¹' U) (e ∘ f ∘ e.symm) := by
  obtain ⟨hU, hc, hinj, hd⟩ := h
  refine ⟨hU.preimage e.symm.continuous, ?_, ?_, ?_⟩
  · exact e.contDiff.comp_contDiffOn (hc.comp e.symm.contDiff.contDiffOn (fun x hx => hx))
  · intro x hx y hy hxy
    exact e.symm.injective (hinj hx hy (e.injective hxy))
  · intro x hx u v
    rw [show (e ∘ f ∘ e.symm) = e ∘ (f ∘ e.symm) from rfl, e.comp_fderiv,
      e.symm.comp_right_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    rw [hω, hd _ hx, ← hω, e.apply_symm_apply, e.apply_symm_apply]

theorem gpack_transport (e : E ≃L[ℝ] F) {ω₁ : E → E → ℝ} {ω₂ : F → F → ℝ}
    (hω : ∀ a b, ω₂ (e a) (e b) = ω₁ a b)
    {b₁ : ℝ → Set E} {b₂ : ℝ → Set F} (hb : ∀ r, b₁ r = e ⁻¹' b₂ r)
    {T₁ : Set E} {T₂ : Set F} (hT : T₁ = e ⁻¹' T₂) {k : ℕ} {r : Fin k → ℝ} :
    GPack ω₁ b₁ T₁ k r → GPack ω₂ b₂ T₂ k r := by
  rintro ⟨U, f, hf, hdisj⟩
  refine ⟨fun i => e.symm ⁻¹' U i, fun i => e ∘ f i ∘ e.symm, fun i => ?_, ?_⟩
  · obtain ⟨hg, hsub, hmap⟩ := hf i
    refine ⟨good_transport e hω hg, ?_, ?_⟩
    · intro x hx
      apply hsub
      rw [hb]
      simpa using hx
    · intro x hx
      have h1 : e.symm x ∈ b₁ (r i) := by rw [hb]; simpa using hx
      have h2 := hmap h1
      rw [hT] at h2
      exact h2
  · intro i j hij
    have key : ∀ i, (e ∘ f i ∘ e.symm) '' b₂ (r i) = e '' (f i '' b₁ (r i)) := by
      intro i
      rw [image_comp, image_comp, e.image_symm_eq_preimage, hb]
    rw [key, key, Set.disjoint_image_iff e.injective]
    exact hdisj i j hij

theorem gpack_transport_iff (e : E ≃L[ℝ] F) {ω₁ : E → E → ℝ} {ω₂ : F → F → ℝ}
    (hω : ∀ a b, ω₂ (e a) (e b) = ω₁ a b)
    {b₁ : ℝ → Set E} {b₂ : ℝ → Set F} (hb : ∀ r, b₁ r = e ⁻¹' b₂ r)
    {T₁ : Set E} {T₂ : Set F} (hT : T₁ = e ⁻¹' T₂) {k : ℕ} {r : Fin k → ℝ} :
    GPack ω₁ b₁ T₁ k r ↔ GPack ω₂ b₂ T₂ k r := by
  refine ⟨gpack_transport e hω hb hT, gpack_transport e.symm ?_ ?_ ?_⟩
  · intro a b
    rw [← hω, e.apply_symm_apply, e.apply_symm_apply]
  · intro r
    ext x
    simp [hb]
  · ext x
    simp [hT]

/-- One ball embeds by the identity when it lies in the target. -/
theorem gpack_id (w : E → E → ℝ) (ball : ℝ → Set E) (T : Set E) (r₁ : ℝ)
    (h : ball r₁ ⊆ T) : GPack w ball T 1 (fun _ => r₁) := by
  refine ⟨fun _ => univ, fun _ => id, fun _ => ⟨⟨isOpen_univ, contDiff_id.contDiffOn,
    injOn_id _, fun x _ u v => by simp [fderiv_id]⟩, subset_univ _, fun x hx => h hx⟩, ?_⟩
  intro i j hij
  exact absurd (Subsingleton.elim i j) hij

end Generic

/-! ## The frozen side -/

open OAI.HigherDimensionalBallPacking

theorem continuous_capacity (n : ℕ) : Continuous (capacity : Phase n → ℝ) := by
  unfold capacity
  exact continuous_const.mul
    (continuous_finset_sum _ fun j _ => Complex.continuous_normSq.comp (continuous_apply j))

theorem isOpen_openBall (n : ℕ) (R : ℝ) : IsOpen (openBall n R) :=
  isOpen_lt (continuous_capacity n) continuous_const

theorem capacity_smul {n : ℕ} (c : ℝ) (z : Phase n) :
    capacity (c • z) = c ^ 2 * capacity z := by
  simp only [capacity, Pi.smul_apply, Complex.real_smul, Complex.normSq_mul,
    Complex.normSq_ofReal, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem interior_closedBall {n : ℕ} {R : ℝ} (hR : 0 < R) :
    interior (closedBall n R) = openBall n R := by
  apply Subset.antisymm
  · intro z hz
    have hz'' : z ∈ closedBall n R := interior_subset hz
    have hz' : capacity z ≤ R := hz''
    by_contra hlt
    have heq : capacity z = R := le_antisymm hz' (not_lt.1 hlt)
    have hcont : Continuous (fun t : ℝ => (1 + t) • z) := by fun_prop
    have h0 : (fun t : ℝ => (1 + t) • z) 0 = z := by simp
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 + t) • z ∈ interior (closedBall n R) := by
      have := isOpen_interior.mem_nhds hz
      rw [← h0] at this
      exact hcont.continuousAt.preimage_mem_nhds this
    obtain ⟨t, ht, htpos⟩ :=
      ((hev.filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))).exists
    have h1' : (1 + t) • z ∈ closedBall n R := interior_subset ht
    have h1 : capacity ((1 + t) • z) ≤ R := h1'
    rw [capacity_smul, heq] at h1
    have htpos' : (0 : ℝ) < t := htpos
    nlinarith [mul_pos htpos' hR, mul_pos (mul_pos htpos' htpos') hR]
  · exact interior_maximal (fun z (hz : capacity z < R) => show capacity z ≤ R from le_of_lt hz)
      (isOpen_openBall n R)

theorem standardForm_I {n : ℕ} (u : Phase n) :
    standardForm u (fun j => Complex.I * u j) = ∑ j, Complex.normSq (u j) := by
  unfold standardForm
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
  ring

theorem eq_zero_of_standardForm {n : ℕ} {u : Phase n} (h : ∀ v, standardForm u v = 0) :
    u = 0 := by
  have hs := h (fun j => Complex.I * u j)
  rw [standardForm_I] at hs
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => Complex.normSq_nonneg (u j))).1 hs
  funext j
  exact Complex.normSq_eq_zero.1 (this j (Finset.mem_univ j))

theorem standardForm_zero_left {n : ℕ} (v : Phase n) : standardForm 0 v = 0 := by
  simp [standardForm]

/-- A linear map preserving the nondegenerate form `standardForm` is surjective. -/
theorem surjective_of_preserves {n : ℕ} (L : Phase n →L[ℝ] Phase n)
    (hL : ∀ u v, standardForm (L u) (L v) = standardForm u v) : Function.Surjective L := by
  have hinj : Function.Injective (L : Phase n →ₗ[ℝ] Phase n) := by
    refine (injective_iff_map_eq_zero (L : Phase n →ₗ[ℝ] Phase n)).2 fun u hu => ?_
    apply eq_zero_of_standardForm
    intro v
    rw [← hL u v]
    have hu' : L u = 0 := hu
    rw [hu', standardForm_zero_left]
  exact LinearMap.injective_iff_surjective.1 hinj

/-- Main bridge: injective + smooth + symplectic derivative on an open set gives a topological
embedding of the restriction (indeed an open embedding). -/
theorem isEmbedding_of_good {n : ℕ} {U : Set (Phase n)} {f : Phase n → Phase n}
    (h : Good standardForm U f) : IsEmbedding (fun x : U => f x) := by
  obtain ⟨hU, hc, hinj, hd⟩ := h
  have hopen : IsOpenMap (fun x : U => f x) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    have hcx : ContDiffAt ℝ ∞ f x := hc.contDiffAt (hU.mem_nhds x.2)
    have hs : HasStrictFDerivAt f (fderiv ℝ f x) x := hcx.hasStrictFDerivAt (by simp)
    have hsurj := surjective_of_preserves (fderiv ℝ f x) (hd x x.2)
    have hmap := hs.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
    have hfun : (fun y : U => f y) = f ∘ Subtype.val := rfl
    rw [hfun, ← Filter.map_map, map_nhds_subtype_val, hU.nhdsWithin_eq x.2, hmap]
  exact (IsOpenEmbedding.of_continuous_injective_isOpenMap hc.continuousOn.restrict
    (fun a b hab => Subtype.ext (hinj a.2 b.2 hab)) hopen).isEmbedding

theorem good_of_symplecticOn {n : ℕ} {U : Set (Phase n)} {f : Phase n → Phase n}
    (h : SymplecticOn U f) : Good standardForm U f := by
  obtain ⟨hU, hc, hemb, hd⟩ := h
  refine ⟨hU, hc, fun x hx y hy hxy => ?_, hd⟩
  have : (⟨x, hx⟩ : U) = ⟨y, hy⟩ := hemb.injective hxy
  exact congrArg Subtype.val this

theorem symplecticOn_of_good {n : ℕ} {U : Set (Phase n)} {f : Phase n → Phase n}
    (h : Good standardForm U f) : SymplecticOn U f :=
  ⟨h.1, h.2.1, isEmbedding_of_good h, h.2.2.2⟩

theorem hasPacking_iff {n k : ℕ} {R : ℝ} {r : Fin k → ℝ} :
    HasPacking n k R r ↔ GPack standardForm (closedBall n) (openBall n R) k r := by
  constructor
  · rintro ⟨U, f, h, hd⟩
    exact ⟨U, f, fun i => ⟨good_of_symplecticOn (h i).2.1, (h i).1, (h i).2.2⟩, hd⟩
  · rintro ⟨U, f, h, hd⟩
    exact ⟨U, f, fun i => ⟨(h i).2.1, symplecticOn_of_good (h i).1, (h i).2.2⟩, hd⟩

/-- The frozen hypothesis is satisfiable. -/
theorem hasPacking_example : HasPacking 3 1 1 (fun _ => 1 / 2) :=
  hasPacking_iff.2 (gpack_id _ _ _ _ fun z hz =>
    show capacity z < 1 from lt_of_le_of_lt (show capacity z ≤ 1 / 2 from hz) (by norm_num))

theorem ineq_iff {n k : ℕ} {R : ℝ} {r : Fin k → ℝ} :
    PackingInequalities n k R r ↔
      (∑ i, r i ^ n < R ^ n ∧ ∀ i j : Fin k, i < j → r i + r j < R) := by
  unfold PackingInequalities
  refine and_congr_right fun _ => ⟨fun h i j hij => h i j hij.ne, fun h i j hij => ?_⟩
  rcases hij.lt_or_gt with h' | h'
  · exact h i j h'
  · have := h j i h'
    linarith

theorem one_ball_ineq {n : ℕ} {R : ℝ} {r : Fin 1 → ℝ} :
    (∑ i, r i ^ n < R ^ n ∧ ∀ i j : Fin 1, i < j → r i + r j < R) ↔ r 0 ^ n < R ^ n := by
  simp only [Fin.sum_univ_one]
  refine ⟨And.left, fun h => ⟨h, fun i j hij => ?_⟩⟩
  rw [Subsingleton.elim i j] at hij
  exact absurd hij (lt_irrefl _)

/-! ## The coordinate change `(x, y) ↦ x + i y` -/

/-- `(Fin n → ℝ) × (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℂ)`, `(x, y) ↦ (x_j + i y_j)_j`. -/
def eLin (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] Phase n where
  toFun p j := ⟨p.1 j, p.2 j⟩
  invFun z := (fun j => (z j).re, fun j => (z j).im)
  map_add' p q := by funext j; apply Complex.ext <;> simp
  map_smul' c p := by funext j; apply Complex.ext <;> simp
  left_inv p := by ext j <;> simp
  right_inv z := by ext j <;> simp

def eC (n : ℕ) : ((Fin n → ℝ) × (Fin n → ℝ)) ≃L[ℝ] Phase n :=
  (eLin n).toContinuousLinearEquiv

@[simp] theorem eC_apply (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) (j : Fin n) :
    eC n p j = ⟨p.1 j, p.2 j⟩ := rfl

theorem capacity_eC (n : ℕ) (p : (Fin n → ℝ) × (Fin n → ℝ)) :
    capacity (eC n p) = Real.pi * ∑ j, (p.1 j ^ 2 + p.2 j ^ 2) := by
  simp [capacity, Complex.normSq_mk, sq]

/-! ## Reader A -/

theorem A_ballCap (n : ℕ) : ReaderA.ballCap n = closedBall n := by
  funext R
  ext z
  simp [ReaderA.ballCap, closedBall, capacity, Complex.normSq_eq_norm_sq]

theorem A_iff {n k : ℕ} {R : ℝ} (hR : 0 < R) (Rs : Fin k → ℝ) :
    ReaderA.SymplecticPacking n k R Rs ↔
      GPack standardForm (closedBall n) (openBall n R) k Rs := by
  unfold ReaderA.SymplecticPacking ReaderA.IsSymplecticEmbeddingOn
  rw [A_ballCap, interior_closedBall hR]
  constructor
  · rintro ⟨U, f, h, hd⟩
    refine ⟨U, f, fun i => ?_, hd⟩
    obtain ⟨hU, hB, hc, hinj, hω, hmap⟩ := h i
    exact ⟨⟨hU, hc, hinj, hω⟩, hB, hmap.mono_left hB⟩
  · rintro ⟨U, f, h, hd⟩
    refine ⟨fun i => U i ∩ f i ⁻¹' openBall n R, f, fun i => ?_, hd⟩
    obtain ⟨⟨hU, hc, hinj, hω⟩, hB, hmap⟩ := h i
    exact ⟨hc.continuousOn.isOpen_inter_preimage hU (isOpen_openBall n R),
      fun x hx => ⟨hB hx, hmap hx⟩, hc.mono inter_subset_left, hinj.mono inter_subset_left,
      fun x hx => hω x hx.1, fun x hx => hx.2⟩

theorem closure_A_main : type_of% @ReaderA.reading_main := by
  intro n k hn hk R hR Rs hRs
  rw [A_iff hR, ← hasPacking_iff, main_theorem n k hn hk R Rs hR hRs, ineq_iff]

theorem closure_A_only_if : type_of% @ReaderA.reading_only_if := by
  intro n k hn hk R hR Rs hRs h
  exact (closure_A_main n k hn hk R hR Rs hRs).1 h

theorem closure_A_abstract : type_of% @ReaderA.reading_abstract := by
  intro n k hn hk Rs hRs R hR
  rw [A_iff hR, ← hasPacking_iff]
  exact main_theorem n k hn hk R Rs hR hRs

theorem closure_A_one_ball_vacuous : type_of% @ReaderA.reading_one_ball_vacuous := by
  intro R Rs i j hij
  rw [Subsingleton.elim i j] at hij
  exact absurd hij (lt_irrefl _)

theorem closure_A_one_ball : type_of% @ReaderA.reading_one_ball := by
  intro n hn R R₁ hR hR₁
  rw [closure_A_main n 1 hn le_rfl R hR (fun _ => R₁) (fun _ => hR₁)]
  exact one_ball_ineq

/-! ## Reader C -/

theorem C_omega (n : ℕ) (a b : (Fin n → ℝ) × (Fin n → ℝ)) :
    standardForm (eC n a) (eC n b) = ReaderC.omega n a b := rfl

theorem C_ball (n : ℕ) (r : ℝ) : ReaderC.ballR n r = eC n ⁻¹' closedBall n r := by
  ext p
  simp only [ReaderC.ballR, closedBall, mem_setOf_eq, mem_preimage, capacity_eC]

theorem C_int (n : ℕ) (R : ℝ) :
    interior (ReaderC.ballR n R) = eC n ⁻¹' interior (closedBall n R) := by
  rw [C_ball]
  exact ((eC n).toHomeomorph.preimage_interior _).symm

theorem C_iff_gpack {n k : ℕ} {R : ℝ} {Rs : Fin k → ℝ} :
    ReaderC.PackingEmbeds n k Rs R ↔
      GPack (ReaderC.omega n) (ReaderC.ballR n) (interior (ReaderC.ballR n R)) k Rs := by
  constructor
  · rintro ⟨U, f, h1, h2, h3, h4⟩
    exact ⟨U, f, fun i => ⟨h1 i, h2 i, h3 i⟩, h4⟩
  · rintro ⟨U, f, h, hd⟩
    exact ⟨U, f, fun i => (h i).1, fun i => (h i).2.1, fun i => (h i).2.2, hd⟩

theorem C_iff {n k : ℕ} {R : ℝ} (hR : 0 < R) (Rs : Fin k → ℝ) :
    ReaderC.PackingEmbeds n k Rs R ↔ HasPacking n k R Rs := by
  rw [C_iff_gpack, gpack_transport_iff (eC n) (C_omega n) (C_ball n) (C_int n R),
    interior_closedBall hR, hasPacking_iff]

theorem closure_C_main : type_of% @ReaderC.reading_symplectic_ball_packing := by
  intro n k hn hk R Rs hR hRs
  rw [C_iff hR, main_theorem n k hn hk R Rs hR hRs, ineq_iff]

theorem closure_C_only_if : type_of% @ReaderC.reading_symplectic_packing_only_if := by
  intro n k hn hk R Rs hR hRs h
  exact (closure_C_main n k hn hk R Rs hR hRs).1 h

theorem closure_C_abstract : type_of% @ReaderC.reading_symplectic_abstract_sentence := by
  intro n k hn hk R Rs hR hRs
  exact closure_C_main n k hn hk R Rs hR hRs

theorem closure_C_one_ball : type_of% @ReaderC.reading_symplectic_one_ball := by
  intro n hn R1 R hR1 hR
  rw [closure_C_main n 1 hn le_rfl R (fun _ => R1) hR (fun _ => hR1)]
  exact one_ball_ineq

/-! ## Reader B -/

theorem B_omega (n : ℕ) (a b : ReaderB.XY n) :
    standardForm (eC n a) (eC n b) = ReaderB.omega0 a b := rfl

theorem B_ball (n : ℕ) (r : ℝ) : ReaderB.ballCap n r = eC n ⁻¹' closedBall n r := by
  ext p
  simp only [ReaderB.ballCap, closedBall, mem_setOf_eq, mem_preimage, capacity_eC]

theorem B_int (n : ℕ) (R : ℝ) :
    interior (ReaderB.ballCap n R) = eC n ⁻¹' interior (closedBall n R) := by
  rw [B_ball]
  exact ((eC n).toHomeomorph.preimage_interior _).symm

/-- Reader B's packings (analytic maps) are frozen packings. -/
theorem B_to_hasPacking {n k : ℕ} {R₀ : ℝ} (hR₀ : 0 < R₀) {R : Fin k → ℝ}
    (h : ReaderB.SympEmbedsUnion n k R₀ R) : HasPacking n k R₀ R := by
  have hg : GPack (@ReaderB.omega0 n) (ReaderB.ballCap n) (interior (ReaderB.ballCap n R₀))
      k R := by
    obtain ⟨U, f, h, hd⟩ := h
    refine ⟨U, f, fun i => ?_, hd⟩
    obtain ⟨hU, hB, hc, hinj, hω, himg⟩ := h i
    exact ⟨⟨hU, hc.of_le le_top, hinj, hω⟩, hB, fun x hx => himg (mem_image_of_mem _ hx)⟩
  rw [gpack_transport_iff (eC n) (B_omega n) (B_ball n) (B_int n R₀),
    interior_closedBall hR₀] at hg
  exact hasPacking_iff.2 hg

theorem closure_B_only_if : type_of% @ReaderB.readingOnlyIf := by
  intro n k hn hk R₀ R hR₀ hR h
  exact ineq_iff.1 (main_theorem n k hn hk R₀ R hR₀ hR |>.1 (B_to_hasPacking hR₀ h))

/-- The `→` half of `readingAbstract` (`i ≠ j`); the `←` half is the gap. -/
theorem closure_B_abstract_mp (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R₀ : ℝ) (R : Fin k → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) (h : ReaderB.SympEmbedsUnion n k R₀ R) :
    (∑ i, (R i) ^ n < R₀ ^ n) ∧ ∀ i j : Fin k, i ≠ j → R i + R j < R₀ :=
  main_theorem n k hn hk R₀ R hR₀ hR |>.1 (B_to_hasPacking hR₀ h)

theorem closure_B_one_ball_vacuous : type_of% @ReaderB.readingOneBallVacuous := by
  intro R₀ R i j hij
  rw [Subsingleton.elim i j] at hij
  exact absurd hij (lt_irrefl _)

/-- One ball, reader B: the identity map is analytic. -/
theorem B_identity {n : ℕ} {R₀ : ℝ} {R : Fin 1 → ℝ} (h : R 0 < R₀) :
    ReaderB.SympEmbedsUnion n 1 R₀ R := by
  have hopen : IsOpen {p : ReaderB.XY n | Real.pi * ∑ j, ((p.1 j) ^ 2 + (p.2 j) ^ 2) < R₀} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ⟨fun _ => univ, fun _ => id, fun i => ⟨isOpen_univ, subset_univ _,
    contDiff_id.contDiffOn, injOn_id _, fun p _ u v => by simp [fderiv_id], ?_⟩, ?_⟩
  · rw [image_id]
    intro p hp
    refine interior_maximal (t := {p : ReaderB.XY n | Real.pi * ∑ j, ((p.1 j) ^ 2 + (p.2 j) ^ 2) < R₀})
      (fun q (hq : Real.pi * ∑ j, ((q.1 j) ^ 2 + (q.2 j) ^ 2) < R₀) =>
        show Real.pi * ∑ j, ((q.1 j) ^ 2 + (q.2 j) ^ 2) ≤ R₀ from le_of_lt hq) hopen ?_
    have hp' : Real.pi * ∑ j, ((p.1 j) ^ 2 + (p.2 j) ^ 2) ≤ R i := hp
    rw [Subsingleton.elim i 0] at hp'
    exact lt_of_le_of_lt hp' h
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij

theorem closure_B_one_ball : type_of% @ReaderB.readingOneBall := by
  intro n hn R₀ R hR₀ hR
  constructor
  · intro h
    exact one_ball_ineq.1 (closure_B_only_if n 1 hn le_rfl R₀ R hR₀ hR h)
  · intro h
    have hlt : R 0 < R₀ := (pow_lt_pow_iff_left₀ (hR 0).le hR₀.le (by omega)).1 h
    exact B_identity hlt

/-! ### The gap for reader B's `←` directions: `⊤ = ω` (analytic) is strictly stronger -/

/-- The shear `(x, y) ↦ (x, y + expNegInvGlue (x₀) e₀)` on `ℝ⁶`. -/
def shear (p : ReaderB.XY 3) : ReaderB.XY 3 :=
  (p.1, p.2 + expNegInvGlue (p.1 0) • (Pi.single 0 1 : Fin 3 → ℝ))

theorem shear_contDiff : ContDiff ℝ ∞ shear := by
  unfold shear
  have h1 : ContDiff ℝ ∞ (fun p : ReaderB.XY 3 => p.1 0) := by fun_prop
  exact contDiff_fst.prodMk (contDiff_snd.add
    (((expNegInvGlue.contDiff (n := ⊤)).comp h1).smul contDiff_const))

theorem shear_hasFDerivAt (p : ReaderB.XY 3) :
    HasFDerivAt shear ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)).prod
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) +
        (deriv expNegInvGlue (p.1 0) • ((ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin 3 => ℝ) 0).comp
            (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ)))).smulRight
          (Pi.single 0 1 : Fin 3 → ℝ))) p := by
  have h1 : HasFDerivAt (fun q : ReaderB.XY 3 => q.1 0)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))) p :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).comp
        (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) (Fin 3 → ℝ))).hasFDerivAt
  have h2 : HasDerivAt expNegInvGlue (deriv expNegInvGlue (p.1 0)) (p.1 0) :=
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
  have h3 := (h2.comp_hasFDerivAt p h1).smul_const (Pi.single 0 1 : Fin 3 → ℝ)
  exact hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add h3)

theorem shear_good : Good (@ReaderB.omega0 3) univ shear := by
  refine ⟨isOpen_univ, shear_contDiff.contDiffOn, ?_, ?_⟩
  · intro p _ q _ hpq
    have h1 : p.1 = q.1 := by simpa [shear] using congrArg Prod.fst hpq
    have h2 := congrArg Prod.snd hpq
    simp only [shear, h1] at h2
    exact Prod.ext h1 (add_right_cancel h2)
  · intro x _ u v
    rw [(shear_hasFDerivAt x).fderiv]
    simp [ReaderB.omega0, Fin.sum_univ_three, Pi.single_apply]
    ring

/-- GAP (reader B): the frozen embedding notion contains a map whose reader-B form is not
`ContDiffOn ℝ ⊤` (= analytic) on any open set around `0`. -/
theorem gap_B_analytic :
    SymplecticOn univ (eC 3 ∘ shear ∘ (eC 3).symm) ∧
      (eC 3).symm ∘ (eC 3 ∘ shear ∘ (eC 3).symm) ∘ eC 3 = shear ∧
      ∀ U : Set (ReaderB.XY 3), IsOpen U → (0 : ReaderB.XY 3) ∈ U →
        ¬ ContDiffOn ℝ ⊤ shear U := by
  refine ⟨?_, ?_, ?_⟩
  · have := good_transport (eC 3) (B_omega 3) shear_good
    rw [preimage_univ] at this
    exact symplecticOn_of_good this
  · funext p
    simp
  · intro U hU h0 hc
    let φ : ℝ → ReaderB.XY 3 := fun t => (t • (Pi.single 0 1 : Fin 3 → ℝ), 0)
    have hφ0 : φ 0 = 0 := by simp [φ]
    have hca : ContDiffAt ℝ ⊤ shear (φ 0) := hc.contDiffAt (hU.mem_nhds (by rw [hφ0]; exact h0))
    have hφ : ContDiffAt ℝ ⊤ φ 0 :=
      ((contDiff_id.smul contDiff_const).prodMk contDiff_const).contDiffAt
    have hπ' : ContDiff ℝ ⊤ (fun q : ReaderB.XY 3 => q.2 0) := by fun_prop
    have hπ : ContDiffAt ℝ ⊤ (fun q : ReaderB.XY 3 => q.2 0) (shear (φ 0)) := hπ'.contDiffAt
    have hcomp := hπ.comp 0 (hca.comp 0 hφ)
    have hfun : ((fun q : ReaderB.XY 3 => q.2 0) ∘ shear ∘ φ) = expNegInvGlue := by
      funext t
      simp [φ, shear]
    rw [hfun] at hcomp
    exact expNegInvGlue.not_analyticAt_zero hcomp.analyticAt

end

end SymplecticClosure

#print axioms SymplecticClosure.closure_A_main
#print axioms SymplecticClosure.closure_A_only_if
#print axioms SymplecticClosure.closure_A_abstract
#print axioms SymplecticClosure.closure_A_one_ball_vacuous
#print axioms SymplecticClosure.closure_A_one_ball
#print axioms SymplecticClosure.closure_B_only_if
#print axioms SymplecticClosure.closure_B_abstract_mp
#print axioms SymplecticClosure.closure_B_one_ball_vacuous
#print axioms SymplecticClosure.closure_B_one_ball
#print axioms SymplecticClosure.gap_B_analytic
#print axioms SymplecticClosure.closure_C_main
#print axioms SymplecticClosure.closure_C_only_if
#print axioms SymplecticClosure.closure_C_abstract
#print axioms SymplecticClosure.closure_C_one_ball
#print axioms SymplecticClosure.hasPacking_example
