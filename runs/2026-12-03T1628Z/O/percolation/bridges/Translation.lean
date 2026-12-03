import Closure.PercolationZ3

/-!
# Bridges `BondTranslationInvariance`, `SiteTranslationInvariance` proved
(target O, O145, auditor run 2026-12-03T1628Z)

On the frozen ℤ³ model (`OAI.CriticalZ3`), the shift `ω ↦ ω ∘ τ_x` of configurations
(`τ_x (y, i) = (y + x, i)` on bonds, `τ_x y = y + x` on sites) carries the event "the origin is
in an infinite cluster" back to "`x` is in an infinite cluster" (clusters translate by `x`), and the
product law is invariant under the reindexing (`infinitePi_reindex`, every set). Hence
`θ_x(p) = θ_0(p)` for every `p` and `x`, which closes reader B's `readingCubicSameThreshold`
(origin and any-vertex thresholds agree, bond and site) outright.
-/

set_option autoImplicit false

namespace PercClosure

open MeasureTheory ProbabilityTheory OAI.CriticalZ3

section Translation

theorem tr_step (a x : Vertex) (i : Fin 3) : step (a+x) i = step a i+x := by
  funext j; simp only [step, Pi.add_apply]; ring

theorem tr_step_sub (a x : Vertex) (i : Fin 3) : step (a-x) i = step a i-x := by
  funext j; simp only [step, Pi.sub_apply]; ring

theorem tr_nn {a b : Vertex} (x : Vertex) (h : NearestNeighbor a b) :
    NearestNeighbor (a+x) (b+x) := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inl (by rw [tr_step, h])⟩
  · exact ⟨i, Or.inr (by rw [tr_step, h])⟩

theorem rtg_map' {α β : Type*} {r : α → α → Prop} {q : β → β → Prop} (f : α → β)
    (h : ∀ a b, r a b → q (f a) (f b)) {a b : α} (hab : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen q (f a) (f b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

/-- Bond configuration seen from `x`. -/
def bondShift (x : Vertex) (ω : BondConfig) : BondConfig := fun b => ω (b.1+x, b.2)

theorem bondOpen_shift (x : Vertex) (ω : BondConfig) (a b : Vertex) :
    BondOpen (bondShift x ω) a b → BondOpen ω (a+x) (b+x) := by
  rintro (⟨i, rfl, h⟩ | ⟨i, rfl, h⟩)
  · exact Or.inl ⟨i, (tr_step a x i).symm, h⟩
  · exact Or.inr ⟨i, (tr_step b x i).symm, h⟩

theorem bondOpen_unshift (x : Vertex) (ω : BondConfig) (a b : Vertex) :
    BondOpen ω a b → BondOpen (bondShift x ω) (a-x) (b-x) := by
  rintro (⟨i, rfl, h⟩ | ⟨i, rfl, h⟩)
  · exact Or.inl ⟨i, (tr_step_sub a x i).symm, by simpa [bondShift] using h⟩
  · exact Or.inr ⟨i, (tr_step_sub b x i).symm, by simpa [bondShift] using h⟩

theorem bondCluster_shift (x : Vertex) (ω : BondConfig) :
    bondCluster ω x = (· + x) '' bondCluster (bondShift x ω) 0 := by
  ext z
  constructor
  · intro hz
    refine ⟨z - x, ?_, by simp⟩
    have := rtg_map' (q := BondOpen (bondShift x ω)) (· - x) (bondOpen_unshift x ω) hz
    simp only [sub_self] at this
    exact this
  · rintro ⟨y, hy, rfl⟩
    have := rtg_map' (q := BondOpen ω) (· + x) (bondOpen_shift x ω) hy
    simp only [zero_add] at this
    exact this

/-- Site configuration seen from `x`. -/
def siteShift (x : Vertex) (ω : SiteConfig) : SiteConfig := fun y => ω (y+x)

theorem siteOpen_shift (x : Vertex) (ω : SiteConfig) (a b : Vertex) :
    SiteOpen (siteShift x ω) a b → SiteOpen ω (a+x) (b+x) :=
  fun ⟨hn, ha, hb⟩ => ⟨tr_nn x hn, ha, hb⟩

theorem siteOpen_unshift (x : Vertex) (ω : SiteConfig) (a b : Vertex) :
    SiteOpen ω a b → SiteOpen (siteShift x ω) (a-x) (b-x) := by
  rintro ⟨hn, ha, hb⟩
  refine ⟨?_, by simpa [siteShift] using ha, by simpa [siteShift] using hb⟩
  have := tr_nn (-x) hn
  simpa [sub_eq_add_neg] using this

theorem siteCluster_shift (x : Vertex) (ω : SiteConfig) :
    siteCluster ω x = (· + x) '' siteCluster (siteShift x ω) 0 := by
  ext z
  constructor
  · rintro ⟨h0, hz⟩
    refine ⟨z - x, ⟨by simpa [siteShift] using h0, ?_⟩, by simp⟩
    have := rtg_map' (q := SiteOpen (siteShift x ω)) (· - x) (siteOpen_unshift x ω) hz
    simp only [sub_self] at this
    exact this
  · rintro ⟨y, ⟨h0, hy⟩, rfl⟩
    refine ⟨by simpa [siteShift] using h0, ?_⟩
    have := rtg_map' (q := SiteOpen ω) (· + x) (siteOpen_shift x ω) hy
    simp only [zero_add] at this
    exact this

theorem add_injective (x : Vertex) : Function.Injective (· + x : Vertex → Vertex) :=
  fun a b h => add_right_cancel h

/-- Translation invariance of `θ_x` for the frozen bond model. -/
theorem bondTranslationInvariance : BondTranslationInvariance := by
  intro p x
  let e : Bond ≃ Bond :=
    { toFun := fun b => (b.1 - x, b.2), invFun := fun b => (b.1 + x, b.2),
      left_inv := fun b => by simp, right_inv := fun b => by simp }
  have h := infinitePi_reindex (bernoulliMeasure true false (parameter (p : ℝ))) e (bondInfiniteAt 0)
  have hs : ((fun ω : Bond → Bool => fun i => ω (e.symm i)) ⁻¹' bondInfiniteAt 0) = bondInfiniteAt x := by
    ext ω
    simp only [Set.mem_preimage, bondInfiniteAt, Set.mem_setOf_eq]
    change (bondCluster (bondShift x ω) 0).Infinite ↔ (bondCluster ω x).Infinite
    rw [bondCluster_shift x ω, Set.infinite_image_iff (add_injective x).injOn]
  rw [hs] at h
  exact h.symm

/-- Translation invariance of `θ_x` for the frozen site model. -/
theorem siteTranslationInvariance : SiteTranslationInvariance := by
  intro p x
  let e : Vertex ≃ Vertex :=
    { toFun := fun y => y - x, invFun := fun y => y + x,
      left_inv := fun y => by simp, right_inv := fun y => by simp }
  have h := infinitePi_reindex (bernoulliMeasure true false (parameter (p : ℝ))) e (siteInfiniteAt 0)
  have hs : ((fun ω : Vertex → Bool => fun i => ω (e.symm i)) ⁻¹' siteInfiniteAt 0) = siteInfiniteAt x := by
    ext ω
    simp only [Set.mem_preimage, siteInfiniteAt, Set.mem_setOf_eq]
    change (siteCluster (siteShift x ω) 0).Infinite ↔ (siteCluster ω x).Infinite
    rw [siteCluster_shift x ω, Set.infinite_image_iff (add_injective x).injOn]
  rw [hs] at h
  exact h.symm

/-- Reader B's `readingCubicSameThreshold`, closed outright. -/
theorem closure_B_cubic_same_threshold_full : type_of% @ReaderB.readingCubicSameThreshold :=
  closure_B_cubic_same_threshold bondTranslationInvariance siteTranslationInvariance

end Translation

end PercClosure

#print axioms PercClosure.bondTranslationInvariance
#print axioms PercClosure.siteTranslationInvariance
#print axioms PercClosure.closure_B_cubic_same_threshold_full
