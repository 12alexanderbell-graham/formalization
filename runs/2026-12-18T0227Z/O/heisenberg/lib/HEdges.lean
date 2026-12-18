import Mathlib
import OAI.MathematicalPhysics.Heisenberg.Main
import Readings.Heisenberg

/-!
# Closure.HEdges (run 2026-12-09T0828Z, O157)

Pure combinatorics of nearest-neighbour edges: the frozen edge set `volumeEdges` (ordered pairs
oriented by `WellOrderingRel`) against the three readings' edge sets (reader A: unordered `Sym2`
edges with `Quot.out`; reader B: `x ↦ x + e_i`; reader C: ordered pairs oriented by `toLex`),
for any summand symmetric in its two sites; and the three readings' boxes against the frozen box.
-/

open OAI.Heisenberg

namespace ClosureH

/-! ## Two orientations of the same symmetric relation give the same sum -/

/-- If `P` and `Q` each contain exactly one orientation of every pair the other one contains
(up to swap), the sums of a symmetric summand over them agree. -/
theorem sum_orient {α M : Type*} [AddCommMonoid M] (f : α → α → M) (hf : ∀ x y, f x y = f y x)
    (P Q : Finset (α × α))
    (hPQ : ∀ p ∈ P, p ∈ Q ∨ p.swap ∈ Q) (hQP : ∀ q ∈ Q, q ∈ P ∨ q.swap ∈ P)
    (hP : ∀ p ∈ P, p.swap ∉ P) (hQ : ∀ q ∈ Q, q.swap ∉ Q) :
    ∑ p ∈ P, f p.1 p.2 = ∑ q ∈ Q, f q.1 q.2 := by
  classical
  refine Finset.sum_bij' (fun p _ => if p ∈ Q then p else p.swap)
    (fun q _ => if q ∈ P then q else q.swap) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    by_cases h : p ∈ Q
    · simp [h]
    · simp only [h, ite_false]; exact (hPQ p hp).resolve_left h
  · intro q hq
    by_cases h : q ∈ P
    · simp [h]
    · simp only [h, ite_false]; exact (hQP q hq).resolve_left h
  · intro p hp
    by_cases h : p ∈ Q
    · simp [h, hp]
    · simp [h, hP p hp]
  · intro q hq
    by_cases h : q ∈ P
    · simp [h, hq]
    · simp [h, hQ q hq]
  · intro p hp
    by_cases h : p ∈ Q
    · simp [h]
    · simp only [h, ite_false, Prod.fst_swap, Prod.snd_swap]
      exact hf _ _

/-! ## Nearest neighbours -/

variable {d : ℕ}

theorem nn_symm {x y : Site d} : NearestNeighbor x y ↔ NearestNeighbor y x := by
  unfold NearestNeighbor
  rw [Finset.sum_congr rfl (fun i _ => abs_sub_comm (x i) (y i))]

theorem nn_ne {x y : Site d} (h : NearestNeighbor x y) : x ≠ y := by
  rintro rfl
  simp [NearestNeighbor] at h

theorem nn_add_single (x : Site d) (i : Fin d) : NearestNeighbor x (x + Pi.single i 1) := by
  unfold NearestNeighbor
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem nn_cases {x y : Site d} (h : NearestNeighbor x y) :
    ∃ i, y = x + Pi.single i 1 ∨ x = y + Pi.single i 1 := by
  unfold NearestNeighbor at h
  have hne : ∃ i, x i ≠ y i := by
    by_contra hc
    push Not at hc
    simp [hc] at h
  obtain ⟨i, hi⟩ := hne
  have hsplit := Finset.add_sum_erase Finset.univ (fun j => |x j - y j|) (Finset.mem_univ i)
  rw [h] at hsplit
  have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, |x j - y j| :=
    Finset.sum_nonneg (fun j _ => abs_nonneg _)
  have hpos : 0 < |x i - y i| := abs_pos.mpr (sub_ne_zero.mpr hi)
  have hi1 : |x i - y i| = 1 := by omega
  have hrest0 : ∑ j ∈ Finset.univ.erase i, |x j - y j| = 0 := by omega
  have hz : ∀ j ∈ Finset.univ.erase i, |x j - y j| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg _)).mp hrest0
  have hother : ∀ j, j ≠ i → x j = y j := by
    intro j hj
    have := hz j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    rwa [abs_eq_zero, sub_eq_zero] at this
  refine ⟨i, ?_⟩
  rcases (abs_eq (zero_le_one' ℤ)).mp hi1 with h1 | h1
  · right
    funext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj, hother j hj]
  · left
    funext j
    by_cases hj : j = i
    · subst hj; simp; omega
    · simp [hj, hother j hj]

theorem single_ne_neg {i j : Fin d} {x : Site d} :
    x + Pi.single i 1 + Pi.single j 1 ≠ x := by
  intro h
  have := congrFun h i
  by_cases hij : j = i
  · subst hij; simp at this; omega
  · simp [hij] at this

/-! ## Membership in the frozen edge set -/

theorem mem_volumeEdges {Λ : Finset (Site d)} {p : Site d × Site d} :
    p ∈ volumeEdges Λ ↔
      p.1 ∈ Λ ∧ p.2 ∈ Λ ∧ NearestNeighbor p.1 p.2 ∧ WellOrderingRel p.1 p.2 := by
  simp [volumeEdges, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem volumeEdges_swap {Λ : Finset (Site d)} {p : Site d × Site d} (hp : p ∈ volumeEdges Λ) :
    p.swap ∉ volumeEdges Λ := by
  rw [mem_volumeEdges] at hp ⊢
  intro h
  exact asymm hp.2.2.2 h.2.2.2

/-- Every nearest-neighbour pair in `Λ` has exactly one orientation in `volumeEdges Λ`. -/
theorem volumeEdges_or_swap {Λ : Finset (Site d)} {p : Site d × Site d} (h1 : p.1 ∈ Λ)
    (h2 : p.2 ∈ Λ) (hn : NearestNeighbor p.1 p.2) : p ∈ volumeEdges Λ ∨ p.swap ∈ volumeEdges Λ := by
  rcases trichotomous_of WellOrderingRel p.1 p.2 with h | h | h
  · exact Or.inl (mem_volumeEdges.mpr ⟨h1, h2, hn, h⟩)
  · exact absurd h (nn_ne hn)
  · exact Or.inr (mem_volumeEdges.mpr ⟨h2, h1, nn_symm.mp hn, h⟩)

variable {M : Type*} [AddCommMonoid M]

/-- Generic form: any finset of ordered pairs containing exactly one orientation of each
nearest-neighbour pair of `Λ` (and nothing else) gives the frozen edge sum. -/
theorem sum_volumeEdges_eq_of_orient (f : Site d → Site d → M) (hf : ∀ x y, f x y = f y x)
    (Λ : Finset (Site d)) (Q : Finset (Site d × Site d))
    (hQmem : ∀ q ∈ Q, q.1 ∈ Λ ∧ q.2 ∈ Λ ∧ NearestNeighbor q.1 q.2)
    (hQcov : ∀ p : Site d × Site d, p.1 ∈ Λ → p.2 ∈ Λ → NearestNeighbor p.1 p.2 →
      p ∈ Q ∨ p.swap ∈ Q)
    (hQ : ∀ q ∈ Q, q.swap ∉ Q) :
    ∑ e ∈ volumeEdges Λ, f e.1 e.2 = ∑ q ∈ Q, f q.1 q.2 := by
  refine sum_orient f hf _ _ ?_ ?_ (fun p hp => volumeEdges_swap hp) hQ
  · intro p hp
    obtain ⟨h1, h2, hn, -⟩ := mem_volumeEdges.mp hp
    exact hQcov p h1 h2 hn
  · intro q hq
    obtain ⟨h1, h2, hn⟩ := hQmem q hq
    exact volumeEdges_or_swap h1 h2 hn

/-! ## Reader B: `∑_{x ∈ Λ} ∑_i [x + e_i ∈ Λ]` -/

theorem sum_volumeEdges_eq_B (f : Site d → Site d → M) (hf : ∀ x y, f x y = f y x)
    (Λ : Finset (Site d)) :
    ∑ e ∈ volumeEdges Λ, f e.1 e.2 =
      ∑ x ∈ Λ, ∑ i : Fin d, if x + Pi.single i 1 ∈ Λ then f x (x + Pi.single i 1) else 0 := by
  classical
  set Q : Finset (Site d × Site d) := ((Λ ×ˢ (Finset.univ : Finset (Fin d))).filter
      (fun p => p.1 + Pi.single p.2 1 ∈ Λ)).image (fun p => (p.1, p.1 + Pi.single p.2 1)) with hQ
  have hRHS : (∑ x ∈ Λ, ∑ i : Fin d,
      if x + Pi.single i 1 ∈ Λ then f x (x + Pi.single i 1) else 0) = ∑ q ∈ Q, f q.1 q.2 := by
    rw [hQ, Finset.sum_image, Finset.sum_filter, Finset.sum_product]
    rintro ⟨x, i⟩ _ ⟨y, j⟩ _ hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨rfl, h2⟩ := hxy
    have h3 : (Pi.single i 1 : Site d) = Pi.single j 1 := add_left_cancel h2
    have h4 := congrFun h3 i
    by_cases hij : j = i
    · subst hij; rfl
    · simp [hij] at h4
  have hmemQ : ∀ q : Site d × Site d, q ∈ Q ↔
      q.1 ∈ Λ ∧ q.2 ∈ Λ ∧ ∃ i, q.2 = q.1 + Pi.single i 1 := by
    rintro ⟨a, b⟩
    simp only [hQ, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨x, i, ⟨hx, hxi⟩, rfl, rfl⟩
      exact ⟨hx, hxi, i, rfl⟩
    · rintro ⟨ha, hb, i, rfl⟩
      exact ⟨a, i, ⟨ha, hb⟩, rfl, rfl⟩
  rw [hRHS]
  refine sum_volumeEdges_eq_of_orient f hf Λ Q ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1, h2, i, hi⟩ := (hmemQ q).mp hq
    exact ⟨h1, h2, hi ▸ nn_add_single q.1 i⟩
  · intro p h1 h2 hn
    obtain ⟨i, hi | hi⟩ := nn_cases hn
    · exact Or.inl ((hmemQ p).mpr ⟨h1, h2, i, hi⟩)
    · exact Or.inr ((hmemQ p.swap).mpr ⟨h2, h1, i, hi⟩)
  · intro q hq hsw
    obtain ⟨-, -, i, hi⟩ := (hmemQ q).mp hq
    obtain ⟨-, -, j, hj⟩ := (hmemQ q.swap).mp hsw
    simp only [Prod.fst_swap, Prod.snd_swap] at hj
    rw [hi] at hj
    exact single_ne_neg hj.symm

/-! ## Reader C: ordered pairs oriented by `toLex` -/

theorem l1C_eq_one_iff (x y : Site d) : ReaderHC.l1 x y = 1 ↔ NearestNeighbor x y := by
  unfold ReaderHC.l1 NearestNeighbor
  rw [← Nat.cast_inj (R := ℤ), Nat.cast_sum]
  simp only [Int.natCast_natAbs, Nat.cast_one]

theorem sum_volumeEdges_eq_C (f : Site d → Site d → M) (hf : ∀ x y, f x y = f y x)
    (Λ : Finset (Site d)) :
    ∑ e ∈ volumeEdges Λ, f e.1 e.2 = ∑ p ∈ ReaderHC.edgeSet Λ, f p.1 p.2 := by
  have hmem : ∀ q : Site d × Site d, q ∈ ReaderHC.edgeSet Λ ↔
      q.1 ∈ Λ ∧ q.2 ∈ Λ ∧ toLex q.1 < toLex q.2 ∧ NearestNeighbor q.1 q.2 := by
    intro q
    simp only [ReaderHC.edgeSet, Finset.mem_filter, Finset.mem_product, l1C_eq_one_iff, and_assoc]
  refine sum_volumeEdges_eq_of_orient f hf Λ _ ?_ ?_ ?_
  · intro q hq
    obtain ⟨h1, h2, -, hn⟩ := (hmem q).mp hq
    exact ⟨h1, h2, hn⟩
  · intro p h1 h2 hn
    rcases lt_trichotomy (toLex p.1) (toLex p.2) with h | h | h
    · exact Or.inl ((hmem p).mpr ⟨h1, h2, h, hn⟩)
    · exact absurd (toLex.injective h) (nn_ne hn)
    · exact Or.inr ((hmem p.swap).mpr ⟨h2, h1, h, nn_symm.mp hn⟩)
  · intro q hq hsw
    obtain ⟨-, -, h, -⟩ := (hmem q).mp hq
    obtain ⟨-, -, h', -⟩ := (hmem q.swap).mp hsw
    exact lt_asymm h h'

/-! ## Reader A: unordered `Sym2` edges with a chosen representative -/

theorem sum_volumeEdges_eq_A (f : Site d → Site d → M) (hf : ∀ x y, f x y = f y x)
    (Λ : Finset (Site d)) :
    ∑ e ∈ volumeEdges Λ, f e.1 e.2 =
      ∑ e ∈ ReaderHA.edges Λ, f (Quot.out e).1 (Quot.out e).2 := by
  classical
  have hout : ∀ e : Sym2 (Site d), Sym2.mk (Quot.out e).1 (Quot.out e).2 = e := fun e =>
    Quot.out_eq e
  have hmemA : ∀ x y : Site d, Sym2.mk x y ∈ ReaderHA.edges Λ ↔
      x ∈ Λ ∧ y ∈ Λ ∧ NearestNeighbor x y := by
    intro x y
    unfold ReaderHA.edges
    rw [Finset.mem_filter, Finset.mk_mem_sym2_iff, and_assoc]
    rfl
  have hinj : Set.InjOn (fun e : Sym2 (Site d) => Quot.out e) (ReaderHA.edges Λ) := by
    intro e₁ _ e₂ _ h
    rw [← hout e₁, ← hout e₂]
    simp only at h
    rw [h]
  rw [← Finset.sum_image (f := fun p : Site d × Site d => f p.1 p.2) hinj]
  have hmem : ∀ q : Site d × Site d,
      q ∈ (ReaderHA.edges Λ).image (fun e => Quot.out e) ↔
        Sym2.mk q.1 q.2 ∈ ReaderHA.edges Λ ∧ Quot.out (Sym2.mk q.1 q.2) = q := by
    intro q
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨e, he, rfl⟩
      rw [hout e]
      exact ⟨he, rfl⟩
    · rintro ⟨he, hq⟩
      exact ⟨_, he, hq⟩
  -- the chosen representative of `s(x, y)` is `(x, y)` or `(y, x)`
  have hrep : ∀ x y : Site d, Quot.out (Sym2.mk x y) = (x, y) ∨ Quot.out (Sym2.mk x y) = (y, x) := by
    intro x y
    have h := hout (Sym2.mk x y)
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact Prod.ext h1 h2
    · right; exact Prod.ext h1 h2
  refine sum_volumeEdges_eq_of_orient f hf Λ _ ?_ ?_ ?_
  · intro q hq
    exact (hmemA q.1 q.2).mp ((hmem q).mp hq).1
  · intro p h1 h2 hn
    have he : Sym2.mk p.1 p.2 ∈ ReaderHA.edges Λ := (hmemA _ _).mpr ⟨h1, h2, hn⟩
    rcases hrep p.1 p.2 with h | h
    · exact Or.inl ((hmem p).mpr ⟨he, h⟩)
    · right
      refine (hmem p.swap).mpr ⟨?_, ?_⟩
      · simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Sym2.eq_swap]
        exact he
      · simp only [Prod.fst_swap, Prod.snd_swap]
        rw [Sym2.eq_swap, h]
        rfl
  · intro q hq hsw
    obtain ⟨he, hq'⟩ := (hmem q).mp hq
    obtain ⟨-, hsw'⟩ := (hmem q.swap).mp hsw
    have hn := ((hmemA q.1 q.2).mp he).2.2
    simp only [Prod.fst_swap, Prod.snd_swap] at hsw'
    rw [Sym2.eq_swap, hq'] at hsw'
    exact nn_ne hn (congrArg Prod.fst hsw')

/-! ## Boxes -/

theorem box_eq_A (n : ℕ) : ReaderHA.box d n = box d n := rfl

theorem box_eq_B (n : ℕ) : ReaderHB.box d n = box d n := rfl

theorem box_eq_C (n : ℕ) : ReaderHC.box d n = box d n := by
  ext x
  simp [ReaderHC.box, box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.le_def, forall_and]

end ClosureH

#print axioms ClosureH.sum_volumeEdges_eq_A
#print axioms ClosureH.sum_volumeEdges_eq_B
#print axioms ClosureH.sum_volumeEdges_eq_C
#print axioms ClosureH.box_eq_A
#print axioms ClosureH.box_eq_B
#print axioms ClosureH.box_eq_C
