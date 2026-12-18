import Mathlib
import Readings.Ramsey
import ComparatorChallenges.EuclideanRamseyTransitive

/-! # Target O, family O21: every reader's "subtransitive sets are Ramsey" from the frozen
`subset_of_finite_transitive_ramsey` (run 2026-12-18T1027Z)

Frozen statement taken with `type_of%`, never retyped: an injective enumeration `a` whose range lies in the range of
an injective enumeration `y` (same space) on which distance-preserving index maps act transitively is Ramsey.
Each reader's subtransitive set is isometric (on the set) to a subset of a finite transitive set in another space:
`sub_core` enumerates the image and the transitive set, builds the index maps from the reader's isometries
(functions preserving T, isometries `T ≃ᵢ T`, or distance-preserving bijections `S ≃ S`), applies the frozen
theorem, and pulls Ramsey-ness back along the map (`body_transfer`). Plumbing (`enum`, `toSet`) copied from
`runs/2026-11-27T0628Z/O/ramsey/closure/Closure.lean`, against this challenge's own `Ramsey` (the O21 challenges
cannot be imported together). Line O-ramsey-trans had no closure until this run. -/

namespace TargetO.RamseyTrans

open OAI.EuclideanRamsey

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Body {d : ℕ} (A : Set (E d)) : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ c : E D → Fin r, ∃ f : E d → E D,
    (∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) ∧ ∃ k : Fin r, ∀ x ∈ A, c (f x) = k

theorem enum {d : ℕ} {A : Set (E d)} (hA : A.Finite) :
    ∃ (s : ℕ) (a : Fin s → E d), Function.Injective a ∧ Set.range a = A := by
  classical
  let e := hA.toFinset.equivFin
  refine ⟨_, fun i => (e.symm i).1, fun i j h => e.symm.injective (Subtype.ext h), ?_⟩
  ext x
  constructor
  · rintro ⟨i, rfl⟩; exact (Set.Finite.mem_toFinset hA).mp (e.symm i).2
  · intro hx
    exact ⟨e ⟨x, (Set.Finite.mem_toFinset hA).mpr hx⟩, by simp⟩

theorem toSet {d s : ℕ} {A : Set (E d)} {a : Fin s → E d} (ha : Function.Injective a)
    (hr : Set.range a = A) (h : Ramsey a) : Body A := by
  classical
  intro r hr2
  obtain ⟨D, hD, hc⟩ := h r hr2
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨b, hb, k, hk⟩ := hc c
  let f : E d → E D := fun x => if hx : ∃ i, a i = x then b hx.choose else 0
  have hfa : ∀ i, f (a i) = b i := by
    intro i
    have hx : ∃ j, a j = a i := ⟨i, rfl⟩
    simp only [f, dif_pos hx]
    rw [ha hx.choose_spec]
  refine ⟨f, ?_, k, ?_⟩
  · rintro x hx y hy
    rw [← hr] at hx hy
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨j, rfl⟩ := hy
    rw [hfa, hfa]; exact hb i j
  · rintro x hx
    rw [← hr] at hx
    obtain ⟨i, rfl⟩ := hx
    rw [hfa]; exact hk i

theorem body_transfer {m n : ℕ} {A : Set (E m)} (φ : E m → E n)
    (hφ : ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y) (h : Body (φ '' A)) : Body A := by
  intro r hr
  obtain ⟨D, hD, hc⟩ := h r hr
  refine ⟨D, hD, fun c => ?_⟩
  obtain ⟨f, hf, k, hk⟩ := hc c
  refine ⟨f ∘ φ, fun x hx y hy => ?_, k, fun x hx => hk _ ⟨x, hx, rfl⟩⟩
  simp only [Function.comp]
  rw [hf _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩, hφ x hx y hy]

theorem injOn_of_dist {m n : ℕ} {A : Set (E m)} {φ : E m → E n}
    (hφ : ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) = dist x y) : Set.InjOn φ A := by
  intro x hx y hy hxy
  have := hφ x hx y hy
  rw [hxy, dist_self] at this
  exact dist_eq_zero.mp this.symm

/-- The core: a nonempty set isometric (on the set) to a subset of a finite set `T` on which distance-preserving
self-maps act transitively is finite, nonempty and Ramsey. -/
theorem sub_core (H : type_of% @OAI.EuclideanRamsey.TransitiveConsequence.subset_of_finite_transitive_ramsey)
    {m k : ℕ} (A : Set (E m)) (hne : A.Nonempty) (T : Set (E k)) (hT : T.Finite)
    (htr : ∀ x ∈ T, ∀ y ∈ T, ∃ g : E k → E k, (∀ u ∈ T, g u ∈ T) ∧
      (∀ u ∈ T, ∀ v ∈ T, dist (g u) (g v) = dist u v) ∧ g x = y)
    (f : E m → E k) (hf : ∀ x ∈ A, ∀ y ∈ A, dist (f x) (f y) = dist x y) (hfT : f '' A ⊆ T) :
    A.Finite ∧ A.Nonempty ∧ Body A := by
  classical
  have hinj := injOn_of_dist hf
  have hAfin : A.Finite := Set.Finite.of_finite_image (hT.subset hfT) hinj
  obtain ⟨s, a, ha, hra⟩ := enum (hAfin.image f)
  obtain ⟨t, y, hy, hry⟩ := enum hT
  have hs : 0 < s := by
    obtain ⟨x, hx⟩ := hne
    have : f x ∈ Set.range a := hra ▸ ⟨x, hx, rfl⟩
    obtain ⟨i, -⟩ := this
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) i.2
  have hyT : ∀ i, y i ∈ T := fun i => hry ▸ ⟨i, rfl⟩
  have htrans : ∀ i j : Fin t, ∃ σ : Equiv.Perm (Fin t),
      (∀ k l : Fin t, dist (y (σ k)) (y (σ l)) = dist (y k) (y l)) ∧ σ i = j := by
    intro i j
    obtain ⟨g, hgT, hgd, hgij⟩ := htr (y i) (hyT i) (y j) (hyT j)
    have hex : ∀ l, ∃ l', y l' = g (y l) := fun l => by
      have : g (y l) ∈ Set.range y := hry ▸ hgT _ (hyT l)
      exact this
    let σf : Fin t → Fin t := fun l => (hex l).choose
    have hσd : ∀ k l, dist (y (σf k)) (y (σf l)) = dist (y k) (y l) := fun k l => by
      simp only [σf]
      rw [(hex k).choose_spec, (hex l).choose_spec]; exact hgd _ (hyT k) _ (hyT l)
    have hσi : Function.Injective σf := fun k l hkl => by
      have := hσd k l
      rw [hkl, dist_self] at this
      exact hy (dist_eq_zero.mp this.symm)
    refine ⟨Equiv.ofBijective σf (Finite.injective_iff_bijective.mp hσi), fun k l => hσd k l, ?_⟩
    show σf i = j
    apply hy; simp only [σf]; rw [(hex i).choose_spec, hgij]
  have hsub : Set.range a ⊆ Set.range y := by rw [hra, hry]; exact hfT
  have hR := H a y hs ha hy htrans hsub
  exact ⟨hAfin, hne, body_transfer f hf (toSet ha hra hR)⟩

theorem A_sub : (type_of% @OAI.EuclideanRamsey.TransitiveConsequence.subset_of_finite_transitive_ramsey) →
    (type_of% @ReaderA.reading_subtransitive_ramsey) := by
  intro H m A hne hA
  obtain ⟨k, T, ⟨hTfin, htr⟩, f, hf, hfT⟩ := hA
  exact sub_core H A hne T hTfin htr f hf hfT

theorem B_sub : (type_of% @OAI.EuclideanRamsey.TransitiveConsequence.subset_of_finite_transitive_ramsey) →
    (type_of% @ReaderB.readingSubtransitive) := by
  intro H d A hne hA
  classical
  obtain ⟨e, T, hTfin, htr, f, hfT, hf⟩ := hA
  refine sub_core H A hne T hTfin ?_ f hf (by rintro _ ⟨x, hx, rfl⟩; exact hfT x hx)
  intro x hx y hy
  obtain ⟨g, hg⟩ := htr ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun u => if hu : u ∈ T then (g ⟨u, hu⟩ : E e) else u, fun u hu => ?_, fun u hu v hv => ?_, ?_⟩
  · simp only [dif_pos hu]; exact (g ⟨u, hu⟩).2
  · simp only [dif_pos hu, dif_pos hv]
    have := g.dist_eq ⟨u, hu⟩ ⟨v, hv⟩
    simpa [Subtype.dist_eq] using this
  · simp only [dif_pos hx, hg]

theorem C_sub : (type_of% @OAI.EuclideanRamsey.TransitiveConsequence.subset_of_finite_transitive_ramsey) →
    (type_of% @ReaderC.readingC_subtransitive_ramsey) := by
  intro H d A hne hA
  classical
  obtain ⟨e, S, hSfin, -, htr, T, hTS, f, hbij, hf⟩ := hA
  refine sub_core H A hne S hSfin ?_ f hf (fun z hz => hTS (hbij.image_eq ▸ hz))
  intro x hx y hy
  obtain ⟨g, hgd, hg⟩ := htr ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun u => if hu : u ∈ S then (g ⟨u, hu⟩ : E e) else u, fun u hu => ?_, fun u hu v hv => ?_, ?_⟩
  · simp only [dif_pos hu]; exact (g ⟨u, hu⟩).2
  · simp only [dif_pos hu, dif_pos hv]; exact hgd ⟨u, hu⟩ ⟨v, hv⟩
  · simp only [dif_pos hx, hg]

end TargetO.RamseyTrans

#print axioms TargetO.RamseyTrans.A_sub
#print axioms TargetO.RamseyTrans.B_sub
#print axioms TargetO.RamseyTrans.C_sub
