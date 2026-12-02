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

**Item (ii)** (`closure_A_ii`, `closure_B_ii`, `closure_C_ii`, which also restate item (i) in each reader's own
`reading_main`). Every reader writes "tiles up to null sets" as "the translates cover ℝ³ up to a null set and
distinct translates meet in null sets"; the frozen `AETiles` says "almost every point lies in exactly one
translate". `can_iff_ae` proves them equivalent for every bounded measurable set of positive measure, with any
translation set: such a set's translates can pairwise meet in null sets only if the translation set is countable
(`countable_of_can`: finitely many translates by vectors of norm at most `n` fit, up to null overlaps, in a ball of
finite volume), and then the points in two translates form a countable union of null sets. The thickening is
bounded, measurable, of volume at least one (`thick_*`). Readers B's full-rank lattice (three linearly independent
periods) and C's (`AddSubgroup.closure` of a linearly independent triple) give the frozen ℤ-span of a basis
(`efp_of_span`, through the subgroup of periods). -/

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

/-! ## Item (ii): Euclidean tilings

`can_iff_ae`: for a bounded measurable `Ω` of positive measure, "translates cover up to a null set and distinct
translates meet in null sets" (every reader) is the frozen "almost every point lies in exactly one translate". The
nontrivial direction: a translation set whose translates pairwise meet in null sets is countable, because only
finitely many translates by vectors of norm at most `n` fit, up to null overlaps, in a ball of finite volume. -/

section Euclid

open MeasureTheory
open scoped Pointwise

variable {d : ℕ}

/-- The translate `a + Ω`, canonically. -/
def tr (a : Space d) (Ω : Set (Space d)) : Set (Space d) := (fun x => x - a) ⁻¹' Ω

/-- The readers' tiling up to null sets, canonically. -/
def Can (Ω A : Set (Space d)) : Prop :=
  (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → volume (tr a Ω ∩ tr a' Ω) = 0) ∧ volume (⋃ a ∈ A, tr a Ω)ᶜ = 0

theorem img_left (v : Space d) (S : Set (Space d)) : (fun x => v + x) '' S = tr v S := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show v + y - v ∈ S
    simpa using hy
  · intro hx
    exact ⟨x - v, hx, by abel⟩

theorem img_right (v : Space d) (S : Set (Space d)) : (fun x => x + v) '' S = tr v S := by
  rw [← img_left]
  congr 1
  funext x
  exact add_comm x v

theorem vadd_eq (v : Space d) (S : Set (Space d)) : v +ᵥ S = tr v S := by
  rw [← img_left]
  rfl

theorem vol_tr (a : Space d) (Ω : Set (Space d)) : volume (tr a Ω) = volume Ω := by
  have : tr a Ω = (fun x => x + -a) ⁻¹' Ω := by
    ext x; simp [tr, sub_eq_add_neg]
  rw [this, measure_preimage_add_right]

theorem ae_to_can (Ω A : Set (Space d)) (h : AETiles Ω A) : Can Ω A := by
  have h0 := ae_iff.1 h
  refine ⟨fun a ha a' ha' hne => measure_mono_null ?_ h0, measure_mono_null ?_ h0⟩
  · rintro x ⟨hx, hx'⟩ hu
    obtain ⟨b, -, hb⟩ := hu
    have e1 := hb ⟨a, ha⟩ hx
    have e2 := hb ⟨a', ha'⟩ hx'
    exact hne (congrArg Subtype.val (e1.trans e2.symm))
  · intro x hx hu
    obtain ⟨b, hb, -⟩ := hu
    exact hx (Set.mem_biUnion b.2 hb)

theorem countable_of_can (Ω A : Set (Space d)) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (h : ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → volume (tr a Ω ∩ tr a' Ω) = 0) : A.Countable := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall 0
  have hfin : ∀ n : ℕ, (A ∩ Metric.closedBall 0 n).Finite := by
    intro n
    by_contra hinf
    have hV : volume (Metric.closedBall (0 : Space d) (n + R)) ≠ ⊤ := measure_closedBall_lt_top.ne
    obtain ⟨k, hk⟩ := ENNReal.exists_nat_mul_gt hpos.ne' hV
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf k
    have hsum : volume (⋃ a ∈ S, tr a Ω) = ∑ a ∈ S, volume (tr a Ω) := by
      refine measure_biUnion_finset₀ (fun a ha a' ha' hne => ?_) fun a _ =>
        (hm.preimage (measurable_id.sub_const a)).nullMeasurableSet
      exact h a (hS ha).1 a' (hS ha').1 hne
    have hsub : (⋃ a ∈ S, tr a Ω) ⊆ Metric.closedBall 0 (n + R) := by
      intro x hx
      simp only [Set.mem_iUnion] at hx
      obtain ⟨a, ha, hxa⟩ := hx
      have h1 : ‖x - a‖ ≤ R := by simpa using hR hxa
      have h2 : ‖a‖ ≤ n := by simpa using (hS ha).2
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc ‖x‖ = ‖(x - a) + a‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ n + R := by linarith
    have : (k : ENNReal) * volume Ω ≤ volume (Metric.closedBall (0 : Space d) (n + R)) := by
      calc (k : ENNReal) * volume Ω = ∑ a ∈ S, volume (tr a Ω) := by
            simp [vol_tr, hcard]
        _ = volume (⋃ a ∈ S, tr a Ω) := hsum.symm
        _ ≤ _ := measure_mono hsub
    exact absurd hk (not_lt.2 this)
  have hA : A ⊆ ⋃ n : ℕ, A ∩ Metric.closedBall 0 n := by
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_ge ‖a‖
    exact Set.mem_iUnion.2 ⟨n, ha, by simpa using hn⟩
  exact (Set.countable_iUnion fun n => (hfin n).countable).mono hA

theorem can_to_ae (Ω A : Set (Space d)) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hpos : 0 < volume Ω) (h : Can Ω A) : AETiles Ω A := by
  have hA := countable_of_can Ω A hb hm hpos h.1
  have hpairs : volume (⋃ a ∈ A, ⋃ a' ∈ A, ⋃ (_ : a ≠ a'), tr a Ω ∩ tr a' Ω) = 0 := by
    refine (measure_biUnion_null_iff hA).2 fun a ha => (measure_biUnion_null_iff hA).2 fun a' ha' => ?_
    exact measure_iUnion_null fun hne => h.1 a ha a' ha' hne
  have hbad := measure_union_null h.2 hpairs
  refine measure_mono_null (fun x hx => ?_) hbad
  simp only [Set.mem_setOf_eq] at hx
  by_cases hc : x ∈ ⋃ a ∈ A, tr a Ω
  · right
    simp only [Set.mem_iUnion] at hc ⊢
    obtain ⟨a, ha, hxa⟩ := hc
    by_contra hno
    push_neg at hno
    refine hx ⟨⟨a, ha⟩, hxa, fun b hb => ?_⟩
    by_contra hba
    exact hno a ha b b.2 (fun e => hba (Subtype.ext e.symm)) ⟨hxa, hb⟩
  · left; exact hc

theorem can_iff_ae (Ω A : Set (Space d)) (hb : Bornology.IsBounded Ω) (hm : MeasurableSet Ω)
    (hpos : 0 < volume Ω) : Can Ω A ↔ AETiles Ω A :=
  ⟨can_to_ae Ω A hb hm hpos, ae_to_can Ω A⟩

/-! ### The thickening -/

theorem thick_eq (T : Finset (Lattice d)) :
    Thickening T = ⋃ z ∈ T, (fun x => x - castLattice z) ⁻¹' unitCube d := by
  ext x; simp [Thickening]

theorem thick_meas (T : Finset (Lattice d)) : MeasurableSet (Thickening T) := by
  rw [thick_eq]
  exact Finset.measurableSet_biUnion _ fun z _ => measurableSet_Icc.preimage (measurable_id.sub_const _)

theorem thick_bdd (T : Finset (Lattice d)) : Bornology.IsBounded (Thickening T) := by
  rw [thick_eq]
  refine (Bornology.isBounded_biUnion_finset T).2 fun z _ => ?_
  have : (fun x => x - castLattice z) ⁻¹' unitCube d = Set.Icc (castLattice z) (castLattice z + 1) := by
    ext x
    simp only [unitCube, Set.mem_preimage, Set.mem_Icc, sub_nonneg, sub_le_iff_le_add]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by rw [add_comm]; exact h2⟩
  rw [this]
  exact Metric.isBounded_Icc _ _

theorem thick_pos (T : Finset (Lattice d)) (hT : T.Nonempty) : 0 < volume (Thickening T) := by
  obtain ⟨z, hz⟩ := hT
  have hsub : (fun x => x - castLattice z) ⁻¹' unitCube d ⊆ Thickening T := by
    rw [thick_eq]; exact Set.subset_biUnion_of_mem (u := fun z => (fun x => x - castLattice z) ⁻¹' unitCube d) hz
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [show (fun x => x - castLattice z) ⁻¹' unitCube d = tr (castLattice z) (unitCube d) from rfl, vol_tr]
  simp [unitCube, Real.volume_Icc_pi]

/-! ### Lattices -/

/-- The set of periods of `A`, a subgroup. -/
def periods (A : Set (Space d)) : AddSubgroup (Space d) where
  carrier := {v | ∀ x, x + v ∈ A ↔ x ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw x
    simp only [Set.mem_setOf_eq] at hv hw
    rw [← add_assoc, hw, hv]
  neg_mem' := by
    intro v hv x
    simp only [Set.mem_setOf_eq] at hv
    rw [← hv (x + -v), neg_add_cancel_right]

theorem efp_of_span (A : Set (Space d)) (b : Module.Basis (Fin d) ℝ (Space d))
    (h : Set.range b ⊆ periods A) : EuclideanFullyPeriodic A := by
  refine ⟨b, fun v hv => ?_⟩
  have hle : Submodule.span ℤ (Set.range b) ≤ (periods A).toIntSubmodule :=
    Submodule.span_le.2 (fun x hx => by simpa using h hx)
  exact hle hv

end Euclid

/-! ### Item (ii) closures -/

open MeasureTheory in
theorem item2_frozen (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    ∃ T : Finset (Lattice 3), T.Nonempty ∧ (∃ A : Set (Lattice 3), Tiles T A) ∧
      (∀ A : Set (Lattice 3), Tiles T A → ¬ FullyPeriodic A) ∧
      (∃ A : Set (Space 3), Can (Thickening T) A) ∧
      (∀ A : Set (Space 3), Can (Thickening T) A → ¬ EuclideanFullyPeriodic A) := by
  obtain ⟨⟨T, hne, h1, h2, ⟨A0, hA0⟩, h4⟩, -⟩ := hF
  exact ⟨T, hne, h1, h2, ⟨A0, ae_to_can _ _ hA0⟩, fun A hA => h4 A
    (can_to_ae _ _ (thick_bdd T) (thick_meas T) (thick_pos T hne) hA)⟩

theorem cubeA (T : Finset (Fin 3 → ℤ)) : ReaderA.cubeThickening T = Thickening T := by
  ext x
  simp only [ReaderA.cubeThickening, Thickening, Set.mem_setOf_eq, unitCube]
  constructor
  · rintro ⟨t, ht, c, hc, rfl⟩
    exact ⟨t, ht, by convert hc using 1; ext i; simp [ReaderA.intToReal, castLattice]⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨t, ht, _, hc, by ext i; simp [ReaderA.intToReal, castLattice]⟩

theorem canA (Ω Λ : Set (Fin 3 → ℝ)) : ReaderA.PartitionsUpToNull Ω Λ ↔ Can Ω Λ := by
  simp only [ReaderA.PartitionsUpToNull, ReaderA.translate, img_left, Can]
  tauto

theorem closure_A_ii (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    type_of% @ReaderA.reading_main := by
  obtain ⟨T, hne, h1, h2, ⟨A0, hA0⟩, h4⟩ := item2_frozen hF
  have hfp : ∀ (A : Set (Fin 3 → ℤ)), ReaderA.FullyPeriodic A ↔ FullyPeriodic A := fun A =>
    ⟨fun ⟨H, hH, hv⟩ => ⟨H, ⟨AddSubgroup.index_ne_zero_iff_finite.2 hH⟩, hv⟩,
      fun ⟨H, hH, hv⟩ => ⟨H, AddSubgroup.index_ne_zero_iff_finite.1 hH.index_ne_zero, hv⟩⟩
  obtain ⟨B0, hB0⟩ := h1
  refine ⟨T, hne, ⟨⟨hne, B0, (oplus_iff B0 T).2 hB0⟩, fun A hA hp => h2 A ((oplus_iff A T).1 hA) ((hfp A).1 hp)⟩,
    ⟨⟨?_, ?_, ?_⟩, A0, ?_⟩, fun Λ hΛ hinv => ?_⟩
  · rw [cubeA]; exact thick_bdd T
  · rw [cubeA]; exact thick_meas T
  · rw [cubeA]; exact thick_pos T hne
  · rw [canA, cubeA]; exact hA0
  · rw [canA, cubeA] at hΛ
    obtain ⟨b, hb⟩ := hinv
    exact h4 Λ hΛ ⟨b, fun v hv => hb v (by simpa [latticeOfBasis] using hv)⟩

theorem thickB (T : Finset (Fin 3 → ℤ)) : ReaderB.thicken (T : Set (Fin 3 → ℤ)) = Thickening T := by
  ext x
  simp only [ReaderB.thicken, ReaderB.unitCube, Set.pi_univ_Icc, Set.mem_add, Set.mem_image, Thickening,
    Set.mem_setOf_eq, unitCube]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, c, hc, rfl⟩
    refine ⟨t, ht, ?_⟩
    convert hc using 1
    ext i; simp [ReaderB.toR3, castLattice]
  · rintro ⟨t, ht, hc⟩
    exact ⟨_, ⟨t, ht, rfl⟩, _, hc, by ext i; simp [ReaderB.toR3, castLattice]⟩

open scoped Pointwise in
theorem canB (Ω A : Set (Fin 3 → ℝ)) : ReaderB.TilesAE A Ω ↔ Can Ω A := by
  simp only [ReaderB.TilesAE, vadd_eq, Can]

theorem closure_B_ii (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    type_of% @ReaderB.reading_main := by
  obtain ⟨T, hne, ⟨B0, hB0⟩, h2, ⟨A0, hA0⟩, h4⟩ := item2_frozen hF
  refine ⟨T, T.finite_toSet, hne, ⟨⟨B0, (oplus_iff B0 T).2 hB0⟩, ?_⟩,
    ⟨?_, ?_, ?_, A0, ?_⟩, ?_⟩
  · rintro ⟨A, hA, H, hH, hv⟩
    exact h2 A ((oplus_iff A T).1 hA) ((fp_iff A).2 ⟨H, hH, fun h hh x => (hv h hh x).symm⟩)
  · rw [thickB]; exact thick_bdd T
  · rw [thickB]; exact thick_meas T
  · rw [thickB]; exact thick_pos T hne
  · rw [canB, thickB]; exact hA0
  · rintro ⟨A, hA, b, hli, hb⟩
    rw [canB, thickB] at hA
    refine h4 A hA (efp_of_span A (basisOfLinearIndependentOfCardEqFinrank hli (by simp)) ?_)
    rintro _ ⟨i, rfl⟩ x
    simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
    exact (hb i x).symm

theorem cubeC (T : Finset (Fin 3 → ℤ)) : ReaderC.cubeThickening (T : Set (Fin 3 → ℤ)) = Thickening T := by
  ext x
  simp only [ReaderC.cubeThickening, Thickening, Set.mem_setOf_eq, unitCube, Finset.mem_coe]
  constructor
  · rintro ⟨t, ht, c, hc, rfl⟩
    exact ⟨t, ht, by convert hc using 1; ext i; simp [castLattice]⟩
  · rintro ⟨t, ht, hc⟩
    exact ⟨t, ht, _, hc, by ext i; simp [castLattice]⟩

theorem canC (Ω A : Set (Fin 3 → ℝ)) : ReaderC.TilesUpToNull Ω A ↔ Can Ω A := by
  simp only [ReaderC.TilesUpToNull, img_right, Can]

theorem closure_C_ii (hF : type_of% @periodic_tiling_counterexample_and_minimality) :
    type_of% @ReaderC.reading_tiling_thm_1_1 := by
  obtain ⟨T, hne, ⟨B0, hB0⟩, h2, ⟨A0, hA0⟩, h4⟩ := item2_frozen hF
  refine ⟨T, ⟨T.finite_toSet, hne, B0, (oplus_iff B0 T).2 hB0⟩, ⟨⟨B0, (oplus_iff B0 T).2 hB0⟩,
    fun A hA H hH hI => h2 A ((oplus_iff A T).1 hA) ((fp_iff A).2 ⟨H, hH, (image_iff A H).1 hI⟩)⟩,
    ⟨A0, by rw [canC, cubeC]; exact hA0⟩, fun A hA L ⟨v, hli, hL⟩ hI => ?_⟩
  rw [canC, cubeC] at hA
  have hper := (image_iff A L).1 hI
  refine h4 A hA (efp_of_span A (basisOfLinearIndependentOfCardEqFinrank hli (by simp)) ?_)
  rintro _ ⟨i, rfl⟩ x
  simp only [coe_basisOfLinearIndependentOfCardEqFinrank]
  exact hper (v i) (hL ▸ AddSubgroup.subset_closure ⟨i, rfl⟩) x

end TargetO.Tiling

#print axioms TargetO.Tiling.closure_A
#print axioms TargetO.Tiling.closure_B
#print axioms TargetO.Tiling.closure_C
#print axioms TargetO.Tiling.closure_A_ii
#print axioms TargetO.Tiling.closure_B_ii
#print axioms TargetO.Tiling.closure_C_ii
