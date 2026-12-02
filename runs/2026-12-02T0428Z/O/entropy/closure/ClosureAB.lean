import Readings.entropy
import ComparatorChallenges.MetricEntropyDuality
import Closure.Entropy

/-! # Target O, family O78 (scope document 329): readers A and B closed against the frozen statement
`OAI.MetricEntropyDuality.exists_entropy_duality_counterexample_with_covers` (run 2026-12-02T0428Z).

Readers A and B work in `EuclideanSpace ℝ (Fin n)` with covers by finite sets of translation vectors; the frozen
statement works in `Fin n → ℝ` with covers indexed by `Fin M` and `coveringNumber` an `sInf` under `Coverable`.
Everything is carried along `e = EuclideanSpace.equiv (Fin n) ℝ`, a linear homeomorphism under which the
Euclidean inner product is OpenAI's `pairing`: bodies, cubes, polars and scalings are preimages of the frozen ones
(`body_pre`, `cube_A`, `cube_B`, `polar_A`, `polar_B`, `smul_pre`), and under `Coverable` the frozen
`coveringNumber` is the least size of a finite set of translates in each reader's sense (`cov_pre`). The two-sided
conjecture needs a covering number of `L°` by `a K°` too: it exists because `a⁻¹ K° ⊆ a K°` for `a ≥ 1`
(`smul_inv_subset`), so the frozen `Coverable` for `a⁻¹ K°` gives it. -/

open OAI.MetricEntropyDuality
open scoped Pointwise

namespace TargetO.EntropyAB

variable {n : ℕ}

local notation "Eₙ" n => EuclideanSpace ℝ (Fin n)

/-- The coordinate map. -/
noncomputable abbrev e (n : ℕ) := EuclideanSpace.equiv (Fin n) ℝ

theorem e_apply (x : Eₙ n) (i : Fin n) : e n x i = x i := rfl

/-- A cover by `Fin M`-indexed translates gives a finite set of at most `M` translation vectors. -/
theorem finset_of_covers {A B : Set (Fin n → ℝ)} {M : ℕ} (c : Fin M → (Fin n → ℝ)) (h : Covers A B c) :
    ∃ t : Finset (Eₙ n), t.card ≤ M ∧ e n ⁻¹' A ⊆ ⋃ x ∈ t, (fun b => x + b) '' (e n ⁻¹' B) := by
  classical
  refine ⟨Finset.univ.image (fun j => (e n).symm (c j)), ?_, ?_⟩
  · exact (Finset.card_image_le).trans (by simp)
  · intro y hy
    obtain ⟨j, hj⟩ := h (e n y) hy
    refine Set.mem_iUnion₂.mpr ⟨(e n).symm (c j), Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
    refine ⟨y - (e n).symm (c j), ?_, by simp⟩
    show e n (y - (e n).symm (c j)) ∈ B
    rw [map_sub, ContinuousLinearEquiv.apply_symm_apply]
    exact hj

/-- A finite set of translation vectors gives a `Fin`-indexed cover of the same size. -/
theorem covers_of_finset {A B : Set (Fin n → ℝ)} (t : Finset (Eₙ n))
    (h : e n ⁻¹' A ⊆ ⋃ x ∈ t, (fun b => x + b) '' (e n ⁻¹' B)) :
    Covers A B (fun j : Fin t.card => e n (t.equivFin.symm j : Eₙ n)) := by
  intro x hx
  have hy : (e n).symm x ∈ e n ⁻¹' A := by
    rw [Set.mem_preimage, ContinuousLinearEquiv.apply_symm_apply]; exact hx
  obtain ⟨x0, hx0, b, hb, hxb⟩ := Set.mem_iUnion₂.mp (h hy)
  refine ⟨t.equivFin ⟨x0, hx0⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  have hxb' : x0 + b = (e n).symm x := hxb
  have : x = e n (x0 + b) := by rw [hxb', ContinuousLinearEquiv.apply_symm_apply]
  rw [this, map_add, add_sub_cancel_left]
  exact hb

/-- Under `Coverable`, the frozen covering number is the least size of a finite set of translates. -/
theorem cov_pre {A B : Set (Fin n → ℝ)} (h : Coverable A B) :
    (∃ t : Finset (Eₙ n), t.card = coveringNumber A B ∧
        e n ⁻¹' A ⊆ ⋃ x ∈ t, (fun b => x + b) '' (e n ⁻¹' B)) ∧
      ∀ t : Finset (Eₙ n), e n ⁻¹' A ⊆ ⋃ x ∈ t, (fun b => x + b) '' (e n ⁻¹' B) →
        coveringNumber A B ≤ t.card := by
  have lower : ∀ t : Finset (Eₙ n), e n ⁻¹' A ⊆ ⋃ x ∈ t, (fun b => x + b) '' (e n ⁻¹' B) →
      coveringNumber A B ≤ t.card := fun t ht => Nat.sInf_le ⟨_, covers_of_finset t ht⟩
  refine ⟨?_, lower⟩
  obtain ⟨c, hc⟩ := Nat.sInf_mem (show {M : ℕ | ∃ centers : Fin M → (Fin n → ℝ), Covers A B centers}.Nonempty from h)
  obtain ⟨t, hcard, ht⟩ := finset_of_covers c hc
  exact ⟨t, le_antisymm hcard (lower t ht), ht⟩

theorem body_pre {K : Set (Fin n → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (hs : ∀ x ∈ K, -x ∈ K) :
    Convex ℝ (e n ⁻¹' K) ∧ IsCompact (e n ⁻¹' K) ∧ (interior (e n ⁻¹' K)).Nonempty ∧
      ∀ x ∈ e n ⁻¹' K, -x ∈ e n ⁻¹' K := by
  refine ⟨hv.linear_preimage (e n).toLinearEquiv.toLinearMap, ?_, ?_, ?_⟩
  · exact (e n).toHomeomorph.isCompact_preimage.mpr hc
  · obtain ⟨x, hx⟩ := hi
    refine ⟨(e n).symm x, ?_⟩
    rw [show e n ⁻¹' K = (e n).toHomeomorph ⁻¹' K from rfl, ← (e n).toHomeomorph.preimage_interior]
    show e n ((e n).symm x) ∈ interior K
    rw [ContinuousLinearEquiv.apply_symm_apply]; exact hx
  · intro x hx
    simpa [map_neg] using hs _ hx

theorem body_frozen {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvexBody K) :
    Convex ℝ (e n ⁻¹' K) ∧ IsCompact (e n ⁻¹' K) ∧ (interior (e n ⁻¹' K)).Nonempty ∧
      ∀ x ∈ e n ⁻¹' K, -x ∈ e n ⁻¹' K :=
  body_pre hK.isCompact hK.convex hK.interior_nonempty (fun x hx => (hK.symmetric x).1 hx)

theorem cube_body_pre :
    Convex ℝ (e n ⁻¹' cube (Fin n)) ∧ IsCompact (e n ⁻¹' cube (Fin n)) ∧
      (interior (e n ⁻¹' cube (Fin n))).Nonempty ∧
      ∀ x ∈ e n ⁻¹' cube (Fin n), -x ∈ e n ⁻¹' cube (Fin n) := by
  have h := TargetO.Entropy.cube_body (n := n)
  rw [TargetO.Entropy.cubeC] at h
  exact body_pre h.1 h.2.1 h.2.2.1 h.2.2.2

theorem polar_pre (K : Set (Fin n → ℝ)) :
    {y : Eₙ n | ∀ x ∈ e n ⁻¹' K, inner ℝ x y ≤ 1} = e n ⁻¹' polar K := by
  ext y
  simp only [Set.mem_setOf_eq, Set.mem_preimage, polar]
  constructor
  · intro h z hz
    have := h ((e n).symm z) (by show e n ((e n).symm z) ∈ K; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz)
    rw [PiLp.inner_apply] at this
    simp only [RCLike.inner_apply, conj_trivial] at this
    unfold pairing
    convert this using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e_apply, mul_comm]
  · intro h x hx
    have := h (e n x) hx
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    unfold pairing at this
    convert this using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [e_apply, mul_comm]

theorem smul_pre (c : ℝ) (S : Set (Fin n → ℝ)) : c • (e n ⁻¹' S) = e n ⁻¹' (c • S) := by
  ext y
  simp only [Set.mem_smul_set, Set.mem_preimage]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e n x, hx, (map_smul (e n) c x).symm⟩
  · rintro ⟨z, hz, hzy⟩
    refine ⟨(e n).symm z, by show e n ((e n).symm z) ∈ S; rw [ContinuousLinearEquiv.apply_symm_apply]; exact hz, ?_⟩
    apply (e n).injective
    rw [map_smul, ContinuousLinearEquiv.apply_symm_apply, hzy]

theorem image_smul_eq (c : ℝ) (S : Set (Eₙ n)) : (fun x => c • x) '' S = c • S := rfl

theorem pairing_smul (x z : Fin n → ℝ) (c : ℝ) : pairing x (c • z) = c * pairing x z := by
  unfold pairing
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- For `a ≥ 1`, `a⁻¹ K° ⊆ a K°` (the polar is convex and contains the origin). -/
theorem smul_inv_subset {a : ℝ} (ha : 1 ≤ a) (K : Set (Fin n → ℝ)) : a⁻¹ • polar K ⊆ a • polar K := by
  rintro _ ⟨z, hz, rfl⟩
  have ha0 : 0 < a := by linarith
  refine ⟨(a⁻¹ * a⁻¹) • z, ?_, ?_⟩
  · intro x hx
    rw [pairing_smul]
    have hp := hz x hx
    have ht0 : 0 ≤ a⁻¹ * a⁻¹ := by positivity
    have ht1 : a⁻¹ * a⁻¹ ≤ 1 := by
      have : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
      nlinarith [inv_nonneg.mpr ha0.le]
    by_cases hpz : pairing x z ≤ 0
    · nlinarith
    · nlinarith
  · show a • ((a⁻¹ * a⁻¹) • z) = a⁻¹ • z
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ ha0.ne', one_mul]

theorem covers_mono {A B B' : Set (Fin n → ℝ)} {M : ℕ} {c : Fin M → (Fin n → ℝ)} (h : Covers A B c)
    (hB : B ⊆ B') : Covers A B' c := fun x hx => (h x hx).imp fun _ hj => hB hj

/-! ## Reader A -/

theorem cube_A : ReaderA.cube n = e n ⁻¹' cube (Fin n) := by
  ext x
  simp only [ReaderA.cube, cube, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, abs_le, e_apply]

theorem polar_A (K : Set (Fin n → ℝ)) : ReaderA.polar (e n ⁻¹' K) = e n ⁻¹' polar K := polar_pre K

theorem cov_A {A B : Set (Fin n → ℝ)} (h : Coverable A B) :
    ReaderA.IsCoveringNumber (e n ⁻¹' A) (e n ⁻¹' B) (coveringNumber A B) := cov_pre h

theorem body_A {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvexBody K) : ReaderA.IsSymmConvexBody (e n ⁻¹' K) :=
  body_frozen hK

theorem cube_body_A : ReaderA.IsSymmConvexBody (ReaderA.cube n) := by
  rw [cube_A]; exact cube_body_pre

theorem closure_A_main (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderA.reading_main := by
  intro a b ha hb
  obtain ⟨n, hn, K, hK, hc1, hc2, hlt⟩ := hF a b ha hb
  refine ⟨n, hn, e n ⁻¹' K, body_A hK, coveringNumber K (cube (Fin n)),
    coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K), ?_, ?_, hlt⟩
  · rw [cube_A]; exact cov_A hc1
  · rw [cube_A, polar_A, polar_A, smul_pre]; exact cov_A hc2

theorem closure_A_upper_fails (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderA.reading_upper_bound_fails := by
  intro a b ha hb hall
  obtain ⟨n, -, K, hK, N₁, N₂, h1, h2, hlt⟩ := closure_A_main hF a b ha hb
  have := hall n K (ReaderA.cube n) hK cube_body_A N₁ N₂ h1 h2
  linarith

theorem closure_A_conjecture_fails (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderA.reading_conjecture_fails := by
  rintro ⟨a, b, ha, hb, hall⟩
  obtain ⟨n, -, K, hK, hc1, hc2, hlt⟩ := hF a b ha hb
  obtain ⟨M, c, hcov⟩ := hc2
  have hc3 : Coverable (polar (cube (Fin n))) (a • polar K) :=
    ⟨M, c, covers_mono hcov (smul_inv_subset ha K)⟩
  have h1 : ReaderA.IsCoveringNumber (ReaderA.polar (ReaderA.cube n)) (a • ReaderA.polar (e n ⁻¹' K))
      (coveringNumber (polar (cube (Fin n))) (a • polar K)) := by
    rw [cube_A, polar_A, polar_A, smul_pre]; exact cov_A hc3
  have h2 : ReaderA.IsCoveringNumber (e n ⁻¹' K) (ReaderA.cube n) (coveringNumber K (cube (Fin n))) := by
    rw [cube_A]; exact cov_A hc1
  have h3 : ReaderA.IsCoveringNumber (ReaderA.polar (ReaderA.cube n)) (a⁻¹ • ReaderA.polar (e n ⁻¹' K))
      (coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K)) := by
    rw [cube_A, polar_A, polar_A, smul_pre]; exact cov_A ⟨M, c, hcov⟩
  have := (hall n (e n ⁻¹' K) (ReaderA.cube n) (body_A hK) cube_body_A _ _ _ h1 h2 h3).2
  linarith

/-! ## Reader B -/

theorem cube_B : ReaderB.cube n = e n ⁻¹' cube (Fin n) := by
  ext x
  simp only [ReaderB.cube, cube, Set.mem_setOf_eq, Set.mem_preimage, e_apply]

theorem polar_B (K : Set (Fin n → ℝ)) : ReaderB.polar (e n ⁻¹' K) = e n ⁻¹' polar K := polar_pre K

theorem cov_B {A B : Set (Fin n → ℝ)} (h : Coverable A B) :
    ReaderB.IsCoveringNumber (e n ⁻¹' A) (e n ⁻¹' B) (coveringNumber A B) := by
  obtain ⟨⟨t, ht, hcov⟩, hle⟩ := cov_pre h
  exact ⟨⟨t, ht, hcov⟩, fun m ⟨s, hs, hcs⟩ => hs ▸ hle s hcs⟩

theorem dil_B (c : ℝ) (S : Set (Fin n → ℝ)) : ReaderB.dil c (e n ⁻¹' S) = e n ⁻¹' (c • S) := by
  rw [ReaderB.dil, image_smul_eq, smul_pre]

theorem body_B {K : Set (Fin n → ℝ)} (hK : IsSymmetricConvexBody K) : ReaderB.IsSymConvexBody (e n ⁻¹' K) :=
  body_frozen hK

theorem cube_body_B : ReaderB.IsSymConvexBody (ReaderB.cube n) := by
  rw [cube_B]; exact cube_body_pre

theorem closure_B_main (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderB.readingEntropyMain := by
  intro a b ha hb
  obtain ⟨n, hn, K, hK, hc1, hc2, hlt⟩ := hF a b ha hb
  refine ⟨n, e n ⁻¹' K, hn, body_B hK, coveringNumber K (cube (Fin n)),
    coveringNumber (polar (cube (Fin n))) (a⁻¹ • polar K), ?_, ?_, hlt⟩
  · rw [cube_B]; exact cov_B hc1
  · rw [cube_B, polar_B, polar_B, dil_B]; exact cov_B hc2

theorem closure_B_upper_fails (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderB.readingUpperBoundFails := by
  intro a b ha hb hall
  obtain ⟨n, K, -, hK, N₁, N₃, h1, h3, hlt⟩ := closure_B_main hF a b ha hb
  have := hall n K (ReaderB.cube n) hK cube_body_B N₁ N₃ h1 h3
  linarith

theorem closure_B_conjecture_fails (hF : type_of% @exists_entropy_duality_counterexample_with_covers) :
    type_of% @ReaderB.readingConjectureFails := by
  rintro ⟨a, b, ha, hb, -, hup⟩
  exact closure_B_upper_fails hF a b ha hb hup

end TargetO.EntropyAB

#print axioms TargetO.EntropyAB.closure_A_main
#print axioms TargetO.EntropyAB.closure_A_upper_fails
#print axioms TargetO.EntropyAB.closure_A_conjecture_fails
#print axioms TargetO.EntropyAB.closure_B_main
#print axioms TargetO.EntropyAB.closure_B_upper_fails
#print axioms TargetO.EntropyAB.closure_B_conjecture_fails
