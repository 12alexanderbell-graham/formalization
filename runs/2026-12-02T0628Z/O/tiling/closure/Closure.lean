import Readings.tiling
import ComparatorChallenges.PeriodicTilingThree

/-! # Target O, family O92 (scope document 155): item (i) of Theorem 1.1 and the minimality of dimension three, of
readers A, B, C, closed against the frozen statement
`OAI.PeriodicTilingThree.periodic_tiling_counterexample_and_minimality` (run 2026-12-02T0628Z).

Links. The readers' `A ⊕ F = G` (a unique pair `(a, f)`) is the frozen bijectivity of `(f, a) ↦ f + a` (`oplus_iff`);
finite index (reader A: finite quotient; B, C: `index ≠ 0`) is the frozen `FiniteIndex`; reader C's invariance
`(· + h) '' A = A` for all `h ∈ H` is the frozen `∀ x, x + h ∈ A ↔ x ∈ A` (a subgroup is closed under negation);
readers B and C's finite `Set` tile is a frozen `Finset`. Minimality: the frozen `IsLeast` gives readers A and B's
`IsLeast`, and its lower bound gives readers B and C's "every tile of ℤ^d, d < 3 (C: d = 1, 2), has a periodic tiling".

**Not closed: item (ii)** (the Euclidean thickening). Every reader writes "tiles up to null sets" as "the translates
cover ℝ³ up to a null set and distinct translates meet in null sets"; the frozen `AETiles` says "almost every point
lies in exactly one translate". The two agree when the translation set is countable, which holds for translates
of a bounded set of positive measure that pairwise meet in null sets (local finiteness by volume), but that argument
is not written here; reader B's full-rank invariance by three linearly independent generators and reader C's
`AddSubgroup.closure` of a linearly independent triple also need the passage to the ℤ-span of a basis. -/

open OAI.PeriodicTilingThree

namespace TargetO.Tiling

variable {G : Type} [AddCommGroup G]

theorem oplus_iff (A : Set G) (F : Finset G) :
    (∀ g : G, ∃! p : G × G, p.1 ∈ A ∧ p.2 ∈ (F : Set G) ∧ p.1 + p.2 = g) ↔ Tiles F A := by
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun g => ?_⟩
    · obtain ⟨p, -, hu⟩ := h (x.1 + x.2)
      have h1 := hu (x.2, x.1) ⟨x.2.2, x.1.2, add_comm _ _⟩
      have h2 := hu (y.2, y.1) ⟨y.2.2, y.1.2, by simp only at hxy ⊢; rw [add_comm, ← hxy]⟩
      have := h1.trans h2.symm
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Subtype.ext this.2) (Subtype.ext this.1)
    · obtain ⟨p, ⟨ha, hf, hs⟩, -⟩ := h g
      exact ⟨(⟨p.2, hf⟩, ⟨p.1, ha⟩), by simp only; rw [add_comm]; exact hs⟩
  · intro h g
    obtain ⟨⟨f, a⟩, hfa⟩ := h.2 g
    refine ⟨(a.1, f.1), ⟨a.2, f.2, by rw [add_comm]; exact hfa⟩, fun q ⟨hqa, hqf, hqs⟩ => ?_⟩
    have := @h.1 (⟨q.2, hqf⟩, ⟨q.1, hqa⟩) (f, a) (by simp only; rw [add_comm, hqs, ← hfa])
    simp only [Prod.mk.injEq, Subtype.ext_iff] at this
    exact Prod.ext this.2 this.1

theorem fp_iff (A : Set G) :
    FullyPeriodic A ↔ ∃ H : AddSubgroup G, H.index ≠ 0 ∧ ∀ h ∈ H, ∀ x : G, x + h ∈ A ↔ x ∈ A :=
  ⟨fun ⟨P, hP, hv⟩ => ⟨P, hP.index_ne_zero, hv⟩, fun ⟨P, hP, hv⟩ => ⟨P, ⟨hP⟩, hv⟩⟩

theorem image_iff (A : Set G) (H : AddSubgroup G) :
    (∀ h ∈ H, (fun a => a + h) '' A = A) ↔ ∀ h ∈ H, ∀ x : G, x + h ∈ A ↔ x ∈ A := by
  constructor
  · intro hI h hh x
    constructor
    · intro hx
      rw [← hI (-h) (H.neg_mem hh)]
      exact ⟨x + h, hx, by abel⟩
    · intro hx
      rw [← hI h hh]
      exact ⟨x, hx, rfl⟩
  · intro hI h hh
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (hI h hh x).2 hx
    · intro hy
      refine ⟨y + -h, ?_, by abel⟩
      exact (hI (-h) (H.neg_mem hh) y).2 hy

/-! ## Closures (item (i) and minimality) -/

theorem closure_A (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    ((∃ T : Finset (Fin 3 → ℤ), T.Nonempty ∧ ReaderA.IsTranslationalTile T ∧
        ∀ A : Set (Fin 3 → ℤ), ReaderA.DirectSumEq A (T : Set (Fin 3 → ℤ)) → ¬ ReaderA.FullyPeriodic A)) ∧
      (type_of% @ReaderA.reading_three_is_least) := by
  obtain ⟨⟨T, hne, ⟨A0, hA0⟩, hnp, -⟩, hleast⟩ := hF
  have hfp : ∀ {d : ℕ} (A : Set (Fin d → ℤ)), ReaderA.FullyPeriodic A ↔ FullyPeriodic A := fun A =>
    ⟨fun ⟨H, hH, hv⟩ => ⟨H, ⟨AddSubgroup.index_ne_zero_iff_finite.2 hH⟩, hv⟩,
      fun ⟨H, hH, hv⟩ => ⟨H, AddSubgroup.index_ne_zero_iff_finite.1 hH.index_ne_zero, hv⟩⟩
  have hlc : ∀ d, ReaderA.LatticeConclusion d ↔ HasTileWithoutPeriodicComplement d := by
    intro d
    constructor
    · rintro ⟨T, hT, ⟨-, A, hA⟩, hn⟩
      exact ⟨T, hT, ⟨A, (oplus_iff A T).1 hA⟩, fun A hA hp => hn A ((oplus_iff A T).2 hA) ((hfp A).2 hp)⟩
    · rintro ⟨T, hT, ⟨A, hA⟩, hn⟩
      exact ⟨T, hT, ⟨hT, A, (oplus_iff A T).2 hA⟩, fun A hA hp => hn A ((oplus_iff A T).1 hA) ((hfp A).1 hp)⟩
  refine ⟨⟨T, hne, ⟨hne, A0, (oplus_iff A0 T).2 hA0⟩, fun A hA hp => hnp A ((oplus_iff A T).1 hA) ((hfp A).1 hp)⟩, ?_⟩
  have : {d : ℕ | ReaderA.LatticeConclusion d} = {d : ℕ | HasTileWithoutPeriodicComplement d} := by
    ext d; exact hlc d
  rw [this]; exact hleast

/-- A finite `Set` tile as a frozen `Finset`. -/
theorem has_iff_B (d : ℕ) : ReaderB.HasNonperiodicTile d ↔ HasTileWithoutPeriodicComplement d := by
  constructor
  · rintro ⟨T, ⟨hfin, hne, A0, hA0⟩, hn⟩
    refine ⟨hfin.toFinset, by simpa using hne, ⟨A0, (oplus_iff A0 _).1 (by simpa [ReaderB.IsOplus] using hA0)⟩,
      fun A hA hp => hn ⟨A, by simpa [ReaderB.IsOplus] using (oplus_iff A _).2 hA, ?_⟩⟩
    obtain ⟨H, hH, hv⟩ := (fp_iff A).1 hp
    exact ⟨H, hH, fun h hh x => (hv h hh x).symm⟩
  · rintro ⟨T, hne, ⟨A0, hA0⟩, hn⟩
    refine ⟨(T : Set (Fin d → ℤ)), ⟨T.finite_toSet, hne, A0, (oplus_iff A0 T).2 hA0⟩, ?_⟩
    rintro ⟨A, hA, H, hH, hv⟩
    exact hn A ((oplus_iff A T).1 hA) ((fp_iff A).2 ⟨H, hH, fun h hh x => (hv h hh x).symm⟩)

theorem closure_B (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    (∃ T : Set (Fin 3 → ℤ), T.Finite ∧ T.Nonempty ∧
        ((∃ A : Set (Fin 3 → ℤ), ReaderB.IsOplus A T) ∧
          ¬ ∃ A : Set (Fin 3 → ℤ), ReaderB.IsOplus A T ∧ ReaderB.FullyPeriodic A)) ∧
      (type_of% @ReaderB.reading_low_dim_periodic) ∧ (type_of% @ReaderB.reading_three_is_least) := by
  obtain ⟨⟨T, hne, ⟨A0, hA0⟩, hnp, -⟩, hleast⟩ := hF
  have hset : {d : ℕ | ReaderB.HasNonperiodicTile d} = {d : ℕ | HasTileWithoutPeriodicComplement d} := by
    ext d; exact has_iff_B d
  refine ⟨⟨T, T.finite_toSet, hne, ⟨A0, (oplus_iff A0 T).2 hA0⟩, ?_⟩, fun d hd T hT => ?_, by rw [hset]; exact hleast⟩
  · rintro ⟨A, hA, H, hH, hv⟩
    exact hnp A ((oplus_iff A T).1 hA) ((fp_iff A).2 ⟨H, hH, fun h hh x => (hv h hh x).symm⟩)
  · by_contra hno
    have : d ∈ {d : ℕ | ReaderB.HasNonperiodicTile d} := ⟨T, hT, hno⟩
    rw [hset] at this
    exact absurd (hleast.2 this) (by omega)

theorem closure_C (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    (∃ T : Set (Fin 3 → ℤ), ReaderC.IsTranslationalTile T ∧
        ((∃ A : Set (Fin 3 → ℤ), ReaderC.SumDirect A T) ∧
          (∀ A : Set (Fin 3 → ℤ), ReaderC.SumDirect A T →
            ∀ H : AddSubgroup (Fin 3 → ℤ), H.index ≠ 0 → ¬ (∀ h ∈ H, (fun a => a + h) '' A = A)))) ∧
      (type_of% @ReaderC.reading_tiling_dim_three_least) := by
  obtain ⟨⟨T, hne, ⟨A0, hA0⟩, hnp, -⟩, hleast⟩ := hF
  refine ⟨⟨T, ⟨T.finite_toSet, hne, A0, (oplus_iff A0 T).2 hA0⟩, ⟨A0, (oplus_iff A0 T).2 hA0⟩,
    fun A hA H hH hI => hnp A ((oplus_iff A T).1 hA) ((fp_iff A).2 ⟨H, hH, (image_iff A H).1 hI⟩)⟩, ?_⟩
  intro d hd F hF
  by_contra hno
  have hmem : d ∈ {d : ℕ | HasTileWithoutPeriodicComplement d} := by
    obtain ⟨hfin, hne, A1, hA1⟩ := hF
    refine ⟨hfin.toFinset, by simpa using hne, ⟨A1, (oplus_iff A1 _).1 (by simpa [ReaderC.SumDirect] using hA1)⟩, fun A hA hp => hno ?_⟩
    obtain ⟨H, hH, hv⟩ := (fp_iff A).1 hp
    exact ⟨A, by simpa [ReaderC.SumDirect] using (oplus_iff A _).2 hA, H, hH, (image_iff A H).2 hv⟩
  have := hleast.2 hmem
  omega

end TargetO.Tiling

#print axioms TargetO.Tiling.closure_A
#print axioms TargetO.Tiling.closure_B
#print axioms TargetO.Tiling.closure_C
