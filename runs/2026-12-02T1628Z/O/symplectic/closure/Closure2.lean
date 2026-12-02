import Readings.symplectic
import ComparatorChallenges.BallPackingNecessity

/-!
# Closure of the symplectic family (O112) against
# `OAI.HigherDimensionalBallPacking.packing_necessity`

Frozen challenge: `ComparatorChallenges/BallPackingNecessity.lean` (the "only if" direction only).
It declares the same names as `BallPacking`, so this module is separate from `Closure.lean`; the
bridges are repeated verbatim (same proofs; see `Closure.lean` for their description):
`isEmbedding_of_good` (injective + `C^∞` + symplectic derivative on an open set ⇒
`Topology.IsEmbedding` of the restriction), `interior_closedBall`, `hasPacking_iff`, `A_iff`,
`C_iff`, `B_to_hasPacking` (analytic ⇒ smooth), `ineq_iff` (`i ≠ j` vs `i < j`).

## Links (necessity challenge)
* A `reading_only_if` → `closure2_A_only_if` (closed, `packing_necessity`).
* B `readingOnlyIf` → `closure2_B_only_if` (closed, `packing_necessity`).
* C `reading_symplectic_packing_only_if` → `closure2_C_only_if` (closed, `packing_necessity`).
* One-ball readings, which need sufficiency only for one ball, where the identity map works:
  A `reading_one_ball` → `closure2_A_one_ball`, B `readingOneBall` → `closure2_B_one_ball`,
  C `reading_symplectic_one_ball` → `closure2_C_one_ball` (closed: `→` by `packing_necessity`,
  `←` by the identity map, proved here).
* The `→` halves of the iff readings (`reading_main`, `reading_abstract`, `readingMain`,
  `readingAbstract`, `reading_symplectic_ball_packing`, `reading_symplectic_abstract_sentence`)
  are the only-if theorems above (for `i ≠ j`: `closure2_abstract_mp_*`); their `←` halves need
  sufficiency, which this challenge does not state; they are closed in `Closure.lean` from
  `main_theorem` (reader B's `←` for `k ≥ 2` is a gap there: B asks analytic maps).
  The vacuity readings need no frozen theorem (`Closure.lean`).
* `hasPacking_example`: the necessity hypothesis `HasPacking` is satisfiable.
-/

namespace SymplecticClosure2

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

/-! ## Closures from `packing_necessity` -/

theorem closure2_A_only_if : type_of% @ReaderA.reading_only_if := by
  intro n k hn hk R hR Rs hRs h
  exact ineq_iff.1 (packing_necessity n k hn hk R Rs hR hRs (hasPacking_iff.2 ((A_iff hR Rs).1 h)))

theorem closure2_B_only_if : type_of% @ReaderB.readingOnlyIf := by
  intro n k hn hk R₀ R hR₀ hR h
  exact ineq_iff.1 (packing_necessity n k hn hk R₀ R hR₀ hR (B_to_hasPacking hR₀ h))

theorem closure2_C_only_if : type_of% @ReaderC.reading_symplectic_packing_only_if := by
  intro n k hn hk R Rs hR hRs h
  exact ineq_iff.1 (packing_necessity n k hn hk R Rs hR hRs ((C_iff hR Rs).1 h))

/-- `→` half of reader A's `reading_abstract` (`i ≠ j`). -/
theorem closure2_abstract_mp_A (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (Rs : Fin k → ℝ)
    (hRs : ∀ i, 0 < Rs i) (R : ℝ) (hR : 0 < R) (h : ReaderA.SymplecticPacking n k R Rs) :
    ∑ i, Rs i ^ n < R ^ n ∧ ∀ i j : Fin k, i ≠ j → Rs i + Rs j < R :=
  packing_necessity n k hn hk R Rs hR hRs (hasPacking_iff.2 ((A_iff hR Rs).1 h))

/-- `→` half of reader B's `readingAbstract` (`i ≠ j`). -/
theorem closure2_abstract_mp_B (n k : ℕ) (hn : 3 ≤ n) (hk : 1 ≤ k) (R₀ : ℝ) (R : Fin k → ℝ)
    (hR₀ : 0 < R₀) (hR : ∀ i, 0 < R i) (h : ReaderB.SympEmbedsUnion n k R₀ R) :
    (∑ i, (R i) ^ n < R₀ ^ n) ∧ ∀ i j : Fin k, i ≠ j → R i + R j < R₀ :=
  packing_necessity n k hn hk R₀ R hR₀ hR (B_to_hasPacking hR₀ h)

theorem closure2_A_one_ball : type_of% @ReaderA.reading_one_ball := by
  intro n hn R R₁ hR hR₁
  constructor
  · intro h
    exact one_ball_ineq.1 (closure2_A_only_if n 1 hn le_rfl R hR (fun _ => R₁) (fun _ => hR₁) h)
  · intro h
    have hlt : R₁ < R := (pow_lt_pow_iff_left₀ hR₁.le hR.le (by omega)).1 h
    exact (A_iff hR _).2 (gpack_id _ _ _ _ fun z hz =>
      show capacity z < R from lt_of_le_of_lt (show capacity z ≤ R₁ from hz) hlt)

theorem closure2_B_one_ball : type_of% @ReaderB.readingOneBall := by
  intro n hn R₀ R hR₀ hR
  constructor
  · intro h
    exact one_ball_ineq.1 (closure2_B_only_if n 1 hn le_rfl R₀ R hR₀ hR h)
  · intro h
    have hlt : R 0 < R₀ := (pow_lt_pow_iff_left₀ (hR 0).le hR₀.le (by omega)).1 h
    exact B_identity hlt

theorem closure2_C_one_ball : type_of% @ReaderC.reading_symplectic_one_ball := by
  intro n hn R1 R hR1 hR
  constructor
  · intro h
    exact one_ball_ineq.1 (closure2_C_only_if n 1 hn le_rfl R (fun _ => R1) hR (fun _ => hR1) h)
  · intro h
    have hlt : R1 < R := (pow_lt_pow_iff_left₀ hR1.le hR.le (by omega)).1 h
    exact (C_iff hR _).2 (hasPacking_iff.2 (gpack_id _ _ _ _ fun z hz =>
      show capacity z < R from lt_of_le_of_lt (show capacity z ≤ R1 from hz) hlt))

end

end SymplecticClosure2

#print axioms SymplecticClosure2.closure2_A_only_if
#print axioms SymplecticClosure2.closure2_B_only_if
#print axioms SymplecticClosure2.closure2_C_only_if
#print axioms SymplecticClosure2.closure2_abstract_mp_A
#print axioms SymplecticClosure2.closure2_abstract_mp_B
#print axioms SymplecticClosure2.closure2_A_one_ball
#print axioms SymplecticClosure2.closure2_B_one_ball
#print axioms SymplecticClosure2.closure2_C_one_ball
#print axioms SymplecticClosure2.hasPacking_example
