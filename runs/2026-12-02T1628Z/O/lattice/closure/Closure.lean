import Readings.lattice
import ComparatorChallenges.TriangularEnergy
import ComparatorChallenges.PlanarPacking

/-!
# Closure of the `lattice` family (O111), part 1: energy and packing (module `Closure.Lattice`)

Every theorem below that uses a frozen statement takes it as the hypothesis `frozen`
(`type_of% @OAI.AtomicTriangular.universal_energy_minimum` or `type_of% @OAI.sharp_fourier_certificate`),
so no declaration of this module depends on `sorryAx`. The instantiations with the frozen theorems are
in `InstEnergy.lean` (imports only `TriangularEnergy`) and `InstPacking.lean` (imports only
`PlanarPacking`).

Readings: `Readings.lattice` (readers A, B, C). Frozen challenges used here:
`ComparatorChallenges.TriangularEnergy` (`OAI.AtomicTriangular.universal_energy_minimum`) and
`ComparatorChallenges.PlanarPacking` (`OAI.sharp_fourier_certificate`). The Gaussian-minorant
readings are closed in `Closure2.lean` (from `AtomicGaussian`) and `Closure3.lean` (from
`TriangularGaussian`), which declare names clashing with `TriangularEnergy`.

## Links (reader theorem → frozen theorem used)

Reader A
* `reading_universal_energy_minimum` → `OAI.AtomicTriangular.universal_energy_minimum` (closed).
* `reading_lattice_energy` → `universal_energy_minimum` at `C := A` (closed), with
  `A_locallyFinite`, `A_densityOne` proved here from Mathlib (not from a frozen theorem).
* `reading_atomic_abstract` → `universal_energy_minimum` (closed; both conjuncts).
* `reading_sharp_fourier_certificate` → `OAI.sharp_fourier_certificate` (closed).
* `reading_packing_abstract` → `OAI.sharp_fourier_certificate` + `vol B(0,1/2) = π/4` (closed).
* `reading_packing_abstract_isLeast` → OPEN. The membership half is
  `partial_A_packing_abstract_isLeast_mem` (from `OAI.sharp_fourier_certificate`), and
  `reduction_A_packing_abstract_isLeast` proves the reading from the one missing bridge:
  the Cohn–Elkies inequality at the triangular lattice, `f(0) ≥ (2/√3)·Re f̂(0)` for every real
  Schwartz `f` on `ℝ²` with `f̂ ≥ 0` and `f ≤ 0` for `|x| ≥ 1`. Mathematically it is Poisson
  summation over the triangular lattice of minimal distance 1 (covolume `√3/2`). Mathlib has
  Poisson summation only on `ℝ` (`SchwartzMap.tsum_eq_tsum_fourier`,
  `Real.tsum_eq_tsum_fourier_of_rpow_decay`); there is no Poisson summation on `ℝ^d` or over a
  `ZLattice` (only the multivariable Fourier series `hasSum_mFourier_series_apply_of_summable`
  on `UnitAddTorus`, from which it would have to be built by periodization). No frozen statement
  asserts optimality of `π/(2√3)` among Cohn–Elkies bounds, so this does not follow from them.
* `reading_rescaled_witness_from_f`, `reading_rescaled_witness` → `OAI.sharp_fourier_certificate`
  + the dilation formula `fourier_rescale` (from `Measure.integral_comp_smul`) (closed).

Reader B
* `readingTriAdensityOne` → no frozen theorem; `A_locallyFinite`, `A_densityOne` (closed).
* `readingUniversalInequality`, `readingUniversalEquality`, `readingAbstract` →
  `universal_energy_minimum` (closed; the equality at `C := A`).
* `readingSharpCertificate`, `readingPackingAbstract` → `OAI.sharp_fourier_certificate`
  (closed; complexified by `SchwartzMap.postcompCLM Complex.ofRealCLM`).
* `readingRescaledWitness` → no frozen theorem needed: it is a conditional statement about an
  arbitrary `f`, proved outright by `fourier_rescale` (closed).
* `readingWitnessExists` → `OAI.sharp_fourier_certificate` + `readingRescaledWitness` (closed).

Reader C (plane `ℝ × ℝ`, transported to `EuclideanSpace ℝ (Fin 2)` by the linear isometry
`eL`, measure preserving: `eL_mp`)
* `reading_universal_minimum`, `reading_universal_lattice_energy`, `reading_atomic_abstract` →
  `universal_energy_minimum` applied to `eL '' C` (closed).
* `reading_lattice_density_one` → `A_locallyFinite`, `A_densityOne` (closed).
* `reading_sharp_fourier_certificate`, `reading_two_point_bound_attains`,
  `reading_rescaled_witness` → `OAI.sharp_fourier_certificate`, composed with `eL` (closed).

## Points settled in Lean
* Lattice: `ReaderA.latticeA = ReaderB.triA = OAI.AtomicTriangular.A` and
  `x ∈ ReaderC.latticeA ↔ eL x ∈ A` (`b^{-1/2}` as `rpow` is `(√b)⁻¹`). `A` is the `ℤ`-span of a
  basis of covolume 1 (`covolume_Lat`); local finiteness and centred-disk density one of `A`
  (`A_locallyFinite`, `A_densityOne`) come from `ZSpan.setFinite_inter` and Mathlib's lattice
  point count `ZLattice.covolume.tendsto_card_le_div'`.
* `N_R`: the frozen `diskCount` equals `Set.ncard (C ∩ B_R)` for every `C` (`diskCount_eq_ncard`),
  hence equals the readers' `ncard`/`encard` counts; readers' density predicates are the frozen one
  (B's also contains local finiteness; A's compact-set local finiteness is equivalent).
* Energy normalisation: the frozen `N_R⁻¹ · ∑_x ∑_{y ≠ x}` (ordered pairs) equals reader A's
  `pairSum / N_R` and reader B's `N_R⁻¹ · diskSum` for every `R` once `C` is locally finite
  (`tsum_pairs_eq`), so `lowerEnergy = energy` exactly (`lowerEnergyA_eq`, `lowerEnergyB_eq`).
  Reader C divides the real finsum and puts `⊤` when `N_R = 0`, where the frozen value is
  `0⁻¹ · 0 = 0`; density one makes `N_R ≠ 0` eventually, so the `liminf`s (both in `ℝ≥0∞`, along
  `atTop` on `ℝ`) agree (`energyC_eq`, using `g ≥ 0` on `(0,∞)` for `ofReal` of the sum).
* Completely monotone: `iteratedDerivWithin j g (Ioi 0) = iteratedDeriv j g` on `Ioi 0`
  (`iteratedDerivWithin_of_isOpen`). Reader B writes `ContDiffOn ℝ ⊤`, which elaborates to
  `ω` (analytic), a stronger hypothesis than the frozen `C^∞`; B's theorems are therefore weaker
  on this point and still follow (`ContDiffOn.of_le`).
* Fourier: the frozen explicit integral of `PlanarPacking` is Mathlib's `𝓕` of `x ↦ (f x : ℂ)`
  (`fourier_eq_F`, via `Real.fourier_eq'`); reader C's explicit integral on `ℝ × ℝ` is `𝓕` at
  `eL ξ` (`fourierT_eq`). "`f̂ ≥ 0`" is `im = 0 ∧ 0 ≤ re` everywhere. "Radial" has the same body
  (reader C: via `normSq` and `eL`).
-/

namespace LatticeClosure
open MeasureTheory Filter Topology Metric
open scoped ENNReal FourierTransform

noncomputable section

abbrev Pl := OAI.AtomicTriangular.Plane

lemma frozen_b_pos : 0 < OAI.AtomicTriangular.b := by
  unfold OAI.AtomicTriangular.b; positivity

def v0 : Pl := OAI.AtomicTriangular.triangularPoint (1, 0)
def v1 : Pl := OAI.AtomicTriangular.triangularPoint (0, 1)

lemma tp0 (jk : ℤ × ℤ) : OAI.AtomicTriangular.triangularPoint jk 0 =
    (Real.sqrt OAI.AtomicTriangular.b)⁻¹ * ((jk.1 : ℝ) + (jk.2 : ℝ) / 2) := by
  simp [OAI.AtomicTriangular.triangularPoint]

lemma tp1 (jk : ℤ × ℤ) : OAI.AtomicTriangular.triangularPoint jk 1 =
    (Real.sqrt OAI.AtomicTriangular.b)⁻¹ * ((jk.2 : ℝ) * OAI.AtomicTriangular.b) := by
  simp [OAI.AtomicTriangular.triangularPoint]

lemma tp_eq (jk : ℤ × ℤ) :
    OAI.AtomicTriangular.triangularPoint jk = (jk.1 : ℝ) • v0 + (jk.2 : ℝ) • v1 := by
  ext i; fin_cases i
  · simp [tp0, v0, v1]; ring
  · simp [tp1, v0, v1]; ring

lemma v_li : LinearIndependent ℝ ![v0, v1] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h0 := congrArg (fun x : Pl => x 0) hst
  have h1 := congrArg (fun x : Pl => x 1) hst
  have hb := frozen_b_pos
  have hsb : 0 < Real.sqrt OAI.AtomicTriangular.b := Real.sqrt_pos.2 hb
  simp [v0, v1, tp0, tp1] at h0 h1
  rcases h1 with h1 | h1 | h1
  · subst h1; simp at h0; rcases h0 with h0 | h0
    · exact ⟨h0, rfl⟩
    · exact absurd h0 hsb.ne'
  · exact absurd h1 hsb.ne'
  · exact absurd h1 hb.ne'

def bT : Module.Basis (Fin 2) ℝ Pl :=
  basisOfLinearIndependentOfCardEqFinrank v_li (by simp)

lemma bT_apply : ⇑bT = ![v0, v1] := by
  simp [bT]

def Lat : Submodule ℤ Pl := Submodule.span ℤ (Set.range bT)

lemma A_eq_Lat : OAI.AtomicTriangular.A = (Lat : Set Pl) := by
  ext x
  simp only [OAI.AtomicTriangular.A, Set.mem_range, Lat, SetLike.mem_coe,
    Submodule.mem_span_range_iff_exists_fun, Fin.sum_univ_two, bT_apply]
  constructor
  · rintro ⟨jk, rfl⟩
    refine ⟨![jk.1, jk.2], ?_⟩
    simp [tp_eq, ← Int.cast_smul_eq_zsmul ℝ]
  · rintro ⟨c, rfl⟩
    refine ⟨(c 0, c 1), ?_⟩
    simp [tp_eq, ← Int.cast_smul_eq_zsmul ℝ]

lemma covolume_Lat : ZLattice.covolume Lat = 1 := by
  classical
  rw [Lat, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain bT volume),
    ZSpan.measureReal_fundamentalDomain bT volume (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis]
  have h1 : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ volume)]
    rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped]; simp
  rw [h1, mul_one, Module.Basis.det_apply, Matrix.det_fin_two]
  have hb := frozen_b_pos
  have hsb : 0 < Real.sqrt OAI.AtomicTriangular.b := Real.sqrt_pos.2 hb
  simp [Module.Basis.toMatrix_apply, bT_apply, v0, v1, tp0, tp1]
  rw [abs_of_pos hsb, abs_of_pos hb, ← mul_assoc, ← mul_inv, ← sq, Real.sq_sqrt hb.le,
    inv_mul_cancel₀ hb.ne']

instance : DiscreteTopology Lat := by unfold Lat; infer_instance
instance : IsZLattice ℝ Lat := by unfold Lat; infer_instance

lemma diskCount_eq_ncard (C : Set Pl) (R : ℝ) :
    OAI.TriangularUniversal.diskCount C R = (C ∩ closedBall (0 : Pl) R).ncard := by
  unfold OAI.TriangularUniversal.diskCount OAI.TriangularUniversal.diskPoints
  split_ifs with h
  · exact (Set.ncard_eq_toFinset_card _ h).symm
  · simp [Set.Infinite.ncard h]

lemma A_locallyFinite : OAI.TriangularUniversal.LocallyFinite OAI.AtomicTriangular.A := by
  intro R
  rw [A_eq_Lat, Set.inter_comm, Lat]
  exact ZSpan.setFinite_inter bT isBounded_closedBall

lemma A_densityOne : OAI.TriangularUniversal.DensityOne OAI.AtomicTriangular.A := by
  have key := ZLattice.covolume.tendsto_card_le_div' Lat (X := Set.univ)
    (F := fun x : Pl => ‖x‖ ^ 2) (by simp) ?_ ?_ ?_ ?_
  rotate_left
  · intro x r hr; simp [norm_smul, mul_pow, abs_of_nonneg hr]
  · simpa using (isBounded_closedBall (x := (0 : Pl)) (r := 1)).subset (by
      intro x hx; simp at hx ⊢; nlinarith [norm_nonneg x])
  · simp only [Set.mem_univ, true_and]
    exact measurableSet_le ((continuous_norm (E := Pl)).pow 2).measurable measurable_const
  · have : {x : Pl | x ∈ Set.univ ∧ ‖x‖ ^ 2 ≤ 1} = closedBall 0 1 := by
      ext x; simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, mem_closedBall, dist_zero_right]
      rw [pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]
    rw [this, frontier_closedBall (0 : Pl) one_ne_zero]
    exact Measure.addHaar_sphere volume 0 1
  have hball : {x : Pl | x ∈ Set.univ ∧ ‖x‖ ^ 2 ≤ 1} = closedBall 0 1 := by
    ext x; simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, mem_closedBall, dist_zero_right]
    rw [pow_le_one_iff_of_nonneg (norm_nonneg x) two_ne_zero]
  rw [hball, covolume_Lat, div_one] at key
  have hvol : volume.real (closedBall (0 : Pl) 1) = Real.pi := by
    simp [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, Real.pi_pos.le]
  rw [hvol] at key
  have k2 := (key.comp (tendsto_pow_atTop (two_ne_zero (α := ℕ)))).div_const Real.pi
  rw [div_self Real.pi_pos.ne'] at k2
  refine k2.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  simp only [Function.comp_apply, diskCount_eq_ncard]
  rw [div_div, mul_comm (R ^ 2)]
  congr 2
  rw [← Nat.card_coe_set_eq, A_eq_Lat, Set.inter_comm]
  congr 3
  ext x
  simp only [Set.mem_univ, true_and, Set.mem_setOf_eq, mem_closedBall, dist_zero_right]
  exact (pow_le_pow_iff_left₀ (norm_nonneg x) hR two_ne_zero)

/-! ### Energy bridges -/

lemma sum_erase_eq_filter {α M : Type*} [DecidableEq α] [AddCommMonoid M] (S : Finset α)
    (F : α → α → M) :
    ∑ x ∈ S, ∑ y ∈ S.erase x, F x y = ∑ p ∈ (S ×ˢ S).filter (fun p => p.1 ≠ p.2), F p.1 p.2 := by
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_filter]; dsimp only; rw [Finset.filter_ne]

lemma diskPoints_eq (C : Set Pl) (R : ℝ) (hC : (C ∩ closedBall (0 : Pl) R).Finite) :
    OAI.TriangularUniversal.diskPoints C R = hC.toFinset := by
  simp [OAI.TriangularUniversal.diskPoints, hC]

/-- The ordered-pair `tsum` of the readers equals the frozen double finite sum. -/
lemma tsum_pairs_eq (g : ℝ → ℝ) (C : Set Pl) (R : ℝ) (hC : (C ∩ closedBall (0 : Pl) R).Finite)
    (P : Pl × Pl → Prop)
    (hP : ∀ p, P p ↔ (p.1 ∈ C ∩ closedBall 0 R ∧ p.2 ∈ C ∩ closedBall 0 R ∧ p.1 ≠ p.2)) :
    ∑' p : {p // P p}, ENNReal.ofReal (g (‖p.1.1 - p.1.2‖ ^ 2)) =
      ∑ x ∈ OAI.TriangularUniversal.diskPoints C R,
        ∑ y ∈ (OAI.TriangularUniversal.diskPoints C R).erase x,
          ENNReal.ofReal (g (‖x - y‖ ^ 2)) := by
  classical
  rw [sum_erase_eq_filter, diskPoints_eq C R hC, ← Finset.tsum_subtype]
  have h : ∀ p : Pl × Pl, P p ↔ p ∈ (hC.toFinset ×ˢ hC.toFinset).filter (fun p => p.1 ≠ p.2) := by
    intro p; rw [hP]; simp [Finset.mem_filter, Finset.mem_product, and_assoc]
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight h)
    (fun q : {x // x ∈ (hC.toFinset ×ˢ hC.toFinset).filter (fun p => p.1 ≠ p.2)} =>
      ENNReal.ofReal (g (‖q.1.1 - q.1.2‖ ^ 2)))

lemma ptA (m n : ℤ) : ReaderA.b ^ (-(1 / 2 : ℝ)) • ((m : ℝ) • !₂[1, 0] + (n : ℝ) • !₂[1 / 2, ReaderA.b])
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderA.b ^ (-(1 / 2 : ℝ)) = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; ring
  · simp [tp1, ReaderA.b, OAI.AtomicTriangular.b]

lemma latticeA_eq : ReaderA.latticeA = OAI.AtomicTriangular.A := by
  ext x; constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptA m n).symm⟩
  · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, (ptA m n).symm⟩

lemma locFinA_iff (C : Set Pl) :
    ReaderA.IsLocallyFiniteSet C ↔ OAI.TriangularUniversal.LocallyFinite C := by
  constructor
  · exact fun h R => h _ (isCompact_closedBall 0 R)
  · intro h K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact (h R).subset (Set.inter_subset_inter_right C hR)

lemma densA_iff (C : Set Pl) :
    ReaderA.HasCenteredDiskDensityOne C ↔ OAI.TriangularUniversal.DensityOne C := by
  simp only [OAI.TriangularUniversal.DensityOne, diskCount_eq_ncard]; rfl

lemma cmA (g : ℝ → ℝ) (hg : ReaderA.IsCompletelyMonotone g) :
    OAI.TriangularUniversal.AdmissiblePotential g := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨h1, h2, fun r t ht => ?_⟩
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioi ht]; exact h3 r t ht

lemma lowerEnergyA_eq (g : ℝ → ℝ) (C : Set Pl) (hC : OAI.TriangularUniversal.LocallyFinite C) :
    ReaderA.lowerEnergy g C = OAI.TriangularUniversal.energy g C := by
  unfold ReaderA.lowerEnergy OAI.TriangularUniversal.energy OAI.TriangularUniversal.diskEnergy
  congr 1; funext R
  have h1 := tsum_pairs_eq g C R (hC R)
    (fun p => p.1 ∈ C ∩ ReaderA.diskB R ∧ p.2 ∈ C ∩ ReaderA.diskB R ∧ p.1 ≠ p.2) (fun p => Iff.rfl)
  have h2 : (ReaderA.countN C R : ℝ≥0∞) = OAI.TriangularUniversal.diskCount C R := by
    rw [diskCount_eq_ncard]; rfl
  rw [ReaderA.pairSum, h1, h2, div_eq_mul_inv, mul_comm]

lemma latticeEnergyA_eq (g : ℝ → ℝ) :
    ReaderA.latticeEnergy g = OAI.AtomicTriangular.latticeEnergy g := by
  unfold ReaderA.latticeEnergy OAI.AtomicTriangular.latticeEnergy
  rw [latticeA_eq]
  exact Equiv.tsum_eq (Equiv.subtypeEquivRight (fun x => by simp))
    (fun a : {x : Pl // x ∈ OAI.AtomicTriangular.A ∧ x ≠ 0} => ENNReal.ofReal (g (‖a.1‖ ^ 2)))

theorem closure_A_universal_energy_minimum (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) :
    type_of% @ReaderA.reading_universal_energy_minimum := by
  intro g hg C hC hd
  obtain ⟨h1, h2⟩ := frozen g C (cmA g hg)
    ((locFinA_iff C).1 hC) ((densA_iff C).1 hd)
  rw [latticeEnergyA_eq, lowerEnergyA_eq g C ((locFinA_iff C).1 hC), latticeA_eq,
    lowerEnergyA_eq g _ A_locallyFinite]
  exact ⟨h1, h2⟩

theorem closure_A_lattice_energy (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderA.reading_lattice_energy := by
  intro g hg
  rw [latticeA_eq, locFinA_iff, densA_iff, latticeEnergyA_eq, lowerEnergyA_eq g _ A_locallyFinite]
  exact ⟨A_locallyFinite, A_densityOne, (frozen g _
    (cmA g hg) A_locallyFinite A_densityOne).2.symm⟩

theorem closure_A_atomic_abstract (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderA.reading_atomic_abstract := by
  rw [latticeA_eq, locFinA_iff, densA_iff]
  refine ⟨A_locallyFinite, A_densityOne, fun g hg C hC hd => ?_⟩
  obtain ⟨h1, h2⟩ := frozen g C (cmA g hg)
    ((locFinA_iff C).1 hC) ((densA_iff C).1 hd)
  rw [lowerEnergyA_eq g _ A_locallyFinite, lowerEnergyA_eq g C ((locFinA_iff C).1 hC)]
  exact h2.symm.trans_le h1

/-! Reader B -/

lemma ptB (m n : ℤ) : ReaderB.bb ^ (-(1 / 2 : ℝ)) •
    ((m : ℝ) • !₂[(1 : ℝ), 0] + (n : ℝ) • !₂[(1 : ℝ) / 2, ReaderB.bb])
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderB.bb ^ (-(1 / 2 : ℝ)) = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; ring
  · simp [tp1, ReaderB.bb, OAI.AtomicTriangular.b]

lemma triA_eq : ReaderB.triA = OAI.AtomicTriangular.A := by
  ext x; constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptB m n).symm⟩
  · rintro ⟨⟨m, n⟩, rfl⟩; exact ⟨m, n, (ptB m n).symm⟩

lemma densB_iff (C : Set Pl) : ReaderB.DensityOne C ↔
    OAI.TriangularUniversal.LocallyFinite C ∧ OAI.TriangularUniversal.DensityOne C := by
  simp only [OAI.TriangularUniversal.DensityOne, diskCount_eq_ncard]; rfl

lemma cmB (g : ℝ → ℝ) (hg : ReaderB.CompletelyMonotone g) :
    OAI.TriangularUniversal.AdmissiblePotential g := by
  obtain ⟨h1, h3⟩ := hg
  refine ⟨h1.of_le le_top, fun t ht => by simpa using h3 0 t ht, fun r t ht => ?_⟩
  rw [← iteratedDerivWithin_of_isOpen isOpen_Ioi ht]; exact h3 r t ht

lemma lowerEnergyB_eq (g : ℝ → ℝ) (C : Set Pl) (hC : OAI.TriangularUniversal.LocallyFinite C) :
    ReaderB.lowerEnergy g C = OAI.TriangularUniversal.energy g C := by
  unfold ReaderB.lowerEnergy OAI.TriangularUniversal.energy OAI.TriangularUniversal.diskEnergy
  congr 1; funext R
  have h1 := tsum_pairs_eq g C R (hC R) (· ∈ ReaderB.pairsIn C R) (fun p => Iff.rfl)
  have h2 : ((ReaderB.NR C R : ℕ∞) : ℝ≥0∞) = OAI.TriangularUniversal.diskCount C R := by
    rw [diskCount_eq_ncard, ReaderB.NR]
    show ((C ∩ closedBall (0 : Pl) R).encard : ℝ≥0∞) = _
    rw [← (hC R).cast_ncard_eq]; rfl
  rw [ReaderB.diskSum, h1, h2]

lemma latticeEnergyB_eq (g : ℝ → ℝ) :
    ReaderB.latticeEnergy g = OAI.AtomicTriangular.latticeEnergy g := by
  unfold ReaderB.latticeEnergy OAI.AtomicTriangular.latticeEnergy
  rw [triA_eq]

theorem closure_B_TriAdensityOne : type_of% @ReaderB.readingTriAdensityOne := by
  rw [triA_eq, densB_iff]; exact ⟨A_locallyFinite, A_densityOne⟩

theorem closure_B_UniversalInequality (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderB.readingUniversalInequality := by
  intro g hg C hC
  obtain ⟨hl, hd⟩ := (densB_iff C).1 hC
  rw [latticeEnergyB_eq, lowerEnergyB_eq g C hl]
  exact (frozen g C (cmB g hg) hl hd).1

theorem closure_B_UniversalEquality (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderB.readingUniversalEquality := by
  intro g hg
  rw [latticeEnergyB_eq, triA_eq, lowerEnergyB_eq g _ A_locallyFinite]
  exact (frozen g _ (cmB g hg) A_locallyFinite
    A_densityOne).2

theorem closure_B_Abstract (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderB.readingAbstract := by
  refine ⟨closure_B_TriAdensityOne, fun g hg C hC => ?_⟩
  obtain ⟨hl, hd⟩ := (densB_iff C).1 hC
  obtain ⟨h1, h2⟩ := frozen g C (cmB g hg) hl hd
  rw [triA_eq, lowerEnergyB_eq g _ A_locallyFinite, lowerEnergyB_eq g C hl]
  exact h2.symm.trans_le h1

/-! Reader C: the plane as `ℝ × ℝ`, transported to `Pl` by `eL`. -/

def eL : (ℝ × ℝ) ≃L[ℝ] Pl :=
  (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm

@[simp] lemma eL_apply0 (p : ℝ × ℝ) : eL p 0 = p.1 := rfl
@[simp] lemma eL_apply1 (p : ℝ × ℝ) : eL p 1 = p.2 := rfl

lemma norm_eL_sq (p : ℝ × ℝ) : ‖eL p‖ ^ 2 = ReaderC.normSq p := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [ReaderC.normSq]

lemma normR_eq (p : ℝ × ℝ) : ReaderC.normR p = ‖eL p‖ := by
  rw [ReaderC.normR, ← norm_eL_sq, Real.sqrt_sq (norm_nonneg _)]

lemma inner_eL (p q : ℝ × ℝ) : inner ℝ (eL p) (eL q) = p.1 * q.1 + p.2 * q.2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma ptC (m n : ℤ) : eL (ReaderC.scaleA * ((m : ℝ) * 1 + (n : ℝ) * (1 / 2)),
    ReaderC.scaleA * ((m : ℝ) * 0 + (n : ℝ) * ReaderC.bConst))
    = OAI.AtomicTriangular.triangularPoint (m, n) := by
  have hb := frozen_b_pos
  have hpow : ReaderC.scaleA = (Real.sqrt OAI.AtomicTriangular.b)⁻¹ := by
    show OAI.AtomicTriangular.b ^ (-(1 / 2 : ℝ)) = _
    rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
  rw [hpow]
  ext i; fin_cases i
  · simp [tp0]; left; ring
  · simp [tp1, ReaderC.bConst, OAI.AtomicTriangular.b]

lemma mem_latticeC (x : ℝ × ℝ) : x ∈ ReaderC.latticeA ↔ eL x ∈ OAI.AtomicTriangular.A := by
  constructor
  · rintro ⟨m, n, rfl⟩; exact ⟨(m, n), (ptC m n).symm⟩
  · rintro ⟨⟨m, n⟩, h⟩; exact ⟨m, n, eL.injective (h.symm.trans (ptC m n).symm)⟩

lemma image_latticeC : eL '' ReaderC.latticeA = OAI.AtomicTriangular.A := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; exact (mem_latticeC x).1 hx
  · intro hy; exact ⟨eL.symm y, (mem_latticeC _).2 (by simpa using hy), by simp⟩

lemma image_disk (C : Set (ℝ × ℝ)) (R : ℝ) :
    eL '' (C ∩ ReaderC.closedDisk R) = eL '' C ∩ closedBall (0 : Pl) R := by
  have : ReaderC.closedDisk R = eL ⁻¹' closedBall (0 : Pl) R := by
    ext x; simp [ReaderC.closedDisk, normR_eq]
  rw [this, Set.image_inter_preimage]

lemma locFinC_iff (C : Set (ℝ × ℝ)) :
    ReaderC.LocFin C ↔ OAI.TriangularUniversal.LocallyFinite (eL '' C) := by
  refine forall_congr' fun R => ?_
  rw [← image_disk, Set.finite_image_iff eL.injective.injOn]

lemma countC_eq (C : Set (ℝ × ℝ)) (R : ℝ) :
    ReaderC.countN C R = OAI.TriangularUniversal.diskCount (eL '' C) R := by
  rw [diskCount_eq_ncard, ← image_disk, Set.ncard_image_of_injective _ eL.injective]; rfl

lemma densC_iff (C : Set (ℝ × ℝ)) :
    ReaderC.DensityOne C ↔ OAI.TriangularUniversal.DensityOne (eL '' C) := by
  simp only [ReaderC.DensityOne, OAI.TriangularUniversal.DensityOne, countC_eq]

lemma latticeSumC_eq (g : ℝ → ℝ) :
    ReaderC.latticeSum g = OAI.AtomicTriangular.latticeEnergy g := by
  have h : ∀ p : ℝ × ℝ, p ∈ ReaderC.latticeA \ {(0, 0)} ↔
      eL p ∈ OAI.AtomicTriangular.A ∧ eL p ≠ 0 := by
    intro p
    rw [Set.mem_diff, mem_latticeC, Set.mem_singleton_iff]
    exact and_congr_right fun _ => not_congr (eL.map_eq_zero_iff (x := p)).symm
  unfold ReaderC.latticeSum OAI.AtomicTriangular.latticeEnergy
  rw [← Equiv.tsum_eq (Equiv.subtypeEquiv eL.toEquiv h)]
  refine tsum_congr fun p => ?_
  simp [norm_eL_sq]

lemma energyC_eq (g : ℝ → ℝ) (hg : ∀ t, 0 < t → 0 ≤ g t) (C : Set (ℝ × ℝ))
    (hC : ReaderC.LocFin C) (hd : ReaderC.DensityOne C) :
    ReaderC.energy g C = OAI.TriangularUniversal.energy g (eL '' C) := by
  classical
  unfold ReaderC.energy OAI.TriangularUniversal.energy OAI.TriangularUniversal.diskEnergy
  refine Filter.liminf_congr ?_
  have hev := hd.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))
  filter_upwards [hev] with R hR
  have hN : ReaderC.countN C R ≠ 0 := by
    intro h; rw [h] at hR; norm_num at hR
  rw [if_neg hN, countC_eq]
  rw [countC_eq] at hN
  set T := C ∩ ReaderC.closedDisk R
  have hT : T.Finite := hC R
  have hdp : OAI.TriangularUniversal.diskPoints (eL '' C) R = hT.toFinset.image eL := by
    rw [diskPoints_eq _ _ ((locFinC_iff C).1 hC R)]
    apply Finset.coe_injective
    rw [Finset.coe_image, Set.Finite.coe_toFinset, Set.Finite.coe_toFinset, image_disk]
  have hpair : ReaderC.pairSum g C R =
      ∑ x ∈ hT.toFinset, ∑ y ∈ hT.toFinset.erase x, g (ReaderC.normSq (x - y)) := by
    rw [sum_erase_eq_filter, ← finsum_mem_coe_finset]
    unfold ReaderC.pairSum
    congr 1
    ext q; simp [T, and_assoc]
  have hpos : ∀ x ∈ hT.toFinset, ∀ y ∈ hT.toFinset.erase x, 0 ≤ g (ReaderC.normSq (x - y)) := by
    intro x _ y hy
    apply hg
    rw [← norm_eL_sq]
    have : eL (x - y) ≠ 0 := by
      rw [Ne, eL.map_eq_zero_iff, sub_eq_zero]; exact (Finset.ne_of_mem_erase hy).symm
    positivity
  rw [hpair, ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hN),
    ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm, hdp,
    ENNReal.ofReal_sum_of_nonneg (fun x hx => Finset.sum_nonneg (hpos x hx)),
    Finset.sum_image (fun x _ y _ h => eL.injective h)]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.image_erase eL.injective, Finset.sum_image (fun x _ y _ h => eL.injective h),
    ENNReal.ofReal_sum_of_nonneg (hpos x ‹_›)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← map_sub, norm_eL_sq]

lemma A_locFinC : ReaderC.LocFin ReaderC.latticeA := by
  rw [locFinC_iff, image_latticeC]; exact A_locallyFinite

lemma A_densC : ReaderC.DensityOne ReaderC.latticeA := by
  rw [densC_iff, image_latticeC]; exact A_densityOne

theorem closure_C_universal_minimum (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderC.reading_universal_minimum := by
  intro g hg C hC hd
  rw [latticeSumC_eq, energyC_eq g hg.2.1 C hC hd]
  exact (frozen g _ hg ((locFinC_iff C).1 hC)
    ((densC_iff C).1 hd)).1

theorem closure_C_universal_lattice_energy (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) :
    type_of% @ReaderC.reading_universal_lattice_energy := by
  intro g hg
  rw [latticeSumC_eq, energyC_eq g hg.2.1 _ A_locFinC A_densC, image_latticeC]
  exact (frozen g _ hg A_locallyFinite A_densityOne).2.symm

theorem closure_C_lattice_density_one : type_of% @ReaderC.reading_lattice_density_one :=
  ⟨A_locFinC, A_densC⟩

theorem closure_C_atomic_abstract (frozen : type_of% @OAI.AtomicTriangular.universal_energy_minimum) : type_of% @ReaderC.reading_atomic_abstract := by
  refine ⟨A_locFinC, A_densC, fun g hg C hC hd => ?_⟩
  obtain ⟨h1, -⟩ := frozen g _ hg ((locFinC_iff C).1 hC)
    ((densC_iff C).1 hd)
  rw [closure_C_universal_lattice_energy frozen g hg, latticeSumC_eq, energyC_eq g hg.2.1 C hC hd]
  exact h1

/-! ## Packing paper -/

/-- The frozen explicit integral is Mathlib's `𝓕` of the complexification. -/
lemma fourier_eq_F (f : Pl → ℝ) (ξ : Pl) :
    OAI.SharpPlanar.fourier f ξ = 𝓕 (fun x => (f x : ℂ)) ξ := by
  rw [Real.fourier_eq']
  unfold OAI.SharpPlanar.fourier
  congr 1; funext x; rw [smul_eq_mul, mul_comm]

/-- Complexification of a real Schwartz function. -/
def cplx (f : SchwartzMap Pl ℝ) : SchwartzMap Pl ℂ :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

lemma cplx_apply (f : SchwartzMap Pl ℝ) (x : Pl) : cplx f x = (f x : ℂ) := rfl

lemma coe_cplx (f : SchwartzMap Pl ℝ) : (⇑(cplx f) : Pl → ℂ) = fun x => (f x : ℂ) := rfl

/-- Scaling by a positive real as a continuous linear equivalence. -/
def scL (s : ℝ) (hs : s ≠ 0) : Pl ≃L[ℝ] Pl :=
  (LinearEquiv.smulOfNeZero ℝ Pl s hs).toContinuousLinearEquiv

lemma scL_apply (s : ℝ) (hs : s ≠ 0) (x : Pl) : scL s hs x = s • x := rfl

/-- Fourier transform of a dilate. -/
lemma fourier_scale (h : Pl → ℂ) (c s : ℝ) (hs : 0 < s) (ξ : Pl) :
    𝓕 (fun x => (c : ℂ) * h (s • x)) ξ = ((c * (s ^ 2)⁻¹ : ℝ) : ℂ) * 𝓕 h (s⁻¹ • ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq']
  have key := Measure.integral_comp_smul (volume : Measure Pl)
    (fun y : Pl => Complex.exp (↑(-2 * Real.pi * inner ℝ y (s⁻¹ • ξ)) * Complex.I) • ((c : ℂ) * h y)) s
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at key
  have e1 : ∀ x : Pl, Complex.exp (↑(-2 * Real.pi * inner ℝ x ξ) * Complex.I) • ((c : ℂ) * h (s • x))
      = Complex.exp (↑(-2 * Real.pi * inner ℝ (s • x) (s⁻¹ • ξ)) * Complex.I) • ((c : ℂ) * h (s • x)) := by
    intro x
    have hi : inner ℝ (s • x) (s⁻¹ • ξ) = inner ℝ x ξ := by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
    rw [hi]
  simp_rw [e1]
  rw [key]
  simp_rw [smul_eq_mul]
  rw [Complex.real_smul, ← integral_const_mul, ← integral_const_mul]
  congr 1; funext y
  push_cast; ring

lemma sq_sqrt_b : Real.sqrt (Real.sqrt 3 / 2) ^ 2 = Real.sqrt 3 / 2 :=
  Real.sq_sqrt (by positivity)

lemma sqrt_b_pos : 0 < Real.sqrt (Real.sqrt 3 / 2) := by positivity

lemma sqrt_b_mul : Real.sqrt (Real.sqrt 3 / 2) * Real.sqrt (2 / Real.sqrt 3) = 1 := by
  rw [← Real.sqrt_mul (by positivity)]
  have : Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 := by
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
  rw [this, Real.sqrt_one]

/-- The rescaling `x ↦ (√3/2) h((√3/2)^{1/2} x)` has transform `ĥ((√3/2)^{-1/2} ξ)`. -/
lemma fourier_rescale (h : Pl → ℂ) (ξ : Pl) :
    𝓕 (fun x => ((Real.sqrt 3 / 2 : ℝ) : ℂ) * h (Real.sqrt (Real.sqrt 3 / 2) • x)) ξ =
      𝓕 h ((Real.sqrt (Real.sqrt 3 / 2))⁻¹ • ξ) := by
  rw [fourier_scale h _ _ sqrt_b_pos, sq_sqrt_b]
  have : Real.sqrt 3 / 2 * (Real.sqrt 3 / 2)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  rw [this]; simp

lemma vol_ball_half : (volume (ball (0 : Pl) (1 / 2))).toReal = Real.pi / 4 := by
  rw [EuclideanSpace.volume_ball_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma vol_closedBall_half : (volume (closedBall (0 : Pl) (1 / 2))).toReal = Real.pi / 4 := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal Real.pi_pos.le]
  ring

lemma ce_value : Real.pi / 4 * (2 / Real.sqrt 3) / 1 = Real.pi / (2 * Real.sqrt 3) := by
  have : (0 : ℝ) < Real.sqrt 3 := by positivity
  field_simp; ring

/-! Reader A, packing -/

lemma hatA_eq (f : Pl → ℝ) (ξ : Pl) : ReaderA.hat f ξ = OAI.SharpPlanar.fourier f ξ :=
  (fourier_eq_F f ξ).symm

theorem closure_A_sharp_fourier_certificate (frozen : type_of% @OAI.sharp_fourier_certificate) :
    type_of% @ReaderA.reading_sharp_fourier_certificate := by
  obtain ⟨f, hrad, h0, hf0, hpos, hneg⟩ := frozen
  refine ⟨f, hrad, ?_, hf0, fun ξ => ?_, hneg⟩
  · rw [hatA_eq]; exact h0
  · rw [ReaderA.IsNonnegReal, hatA_eq]; exact hpos ξ

theorem closure_A_packing_abstract (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderA.reading_packing_abstract := by
  obtain ⟨f, hrad, h0, hf0, hpos, hneg⟩ := frozen
  refine ⟨f, hrad, ⟨fun ξ => ?_, ?_, hneg⟩, ?_⟩
  · rw [ReaderA.IsNonnegReal, hatA_eq]; exact hpos ξ
  · rw [hatA_eq, h0]; simp
  · rw [ReaderA.ceBound, vol_ball_half, hatA_eq, h0, hf0, Complex.one_re, ce_value]

theorem closure_A_rescaled_witness_from_f (frozen : type_of% @OAI.sharp_fourier_certificate) :
    type_of% @ReaderA.reading_rescaled_witness_from_f := by
  obtain ⟨f, hrad, h0, hf0, hpos, hneg⟩ := frozen
  have hs : (Real.sqrt 3 / 2) ^ (1 / 2 : ℝ) = Real.sqrt (Real.sqrt 3 / 2) :=
    (Real.sqrt_eq_rpow _).symm
  have hs' : (2 / Real.sqrt 3) ^ (1 / 2 : ℝ) = Real.sqrt (2 / Real.sqrt 3) :=
    (Real.sqrt_eq_rpow _).symm
  have hhat : ∀ ξ, ReaderA.hat
      (fun x => Real.sqrt 3 / 2 * f (Real.sqrt (Real.sqrt 3 / 2) • x)) ξ =
      OAI.SharpPlanar.fourier f ((Real.sqrt (Real.sqrt 3 / 2))⁻¹ • ξ) := by
    intro ξ
    rw [fourier_eq_F, ← fourier_rescale]
    unfold ReaderA.hat; push_cast; rfl
  refine ⟨f, hrad, ?_, hf0, fun ξ => ?_, hneg, ?_⟩
  · rw [hatA_eq]; exact h0
  · rw [ReaderA.IsNonnegReal, hatA_eq]; exact hpos ξ
  simp only [hs, hs']
  refine ⟨⟨(Real.sqrt 3 / 2) • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
      (scL _ sqrt_b_pos.ne') f, ?_⟩, ?_, ?_, fun ξ => ?_, fun x hx => ?_⟩
  · funext x; simp [scL_apply]
  · simp only [smul_zero, hf0]
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
  · rw [hhat, smul_zero]; exact h0
  · rw [ReaderA.IsNonnegReal, hhat]; exact hpos _
  · have h1 : 1 ≤ ‖Real.sqrt (Real.sqrt 3 / 2) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg sqrt_b_pos.le, ← sqrt_b_mul]
      exact mul_le_mul_of_nonneg_left hx sqrt_b_pos.le
    have := hneg _ h1
    have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    nlinarith

theorem closure_A_rescaled_witness (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderA.reading_rescaled_witness := by
  obtain ⟨f, hrad, -, -, -, -, ⟨G, hG⟩, h0, h1, h2, h3⟩ := closure_A_rescaled_witness_from_f frozen
  refine ⟨G, ?_, by rw [hG]; exact h0, by rw [hG]; exact h1, by rw [hG]; exact h2,
    by rw [hG]; exact h3⟩
  intro x y hxy
  rw [hG]
  dsimp only
  rw [hrad (((Real.sqrt 3 / 2 : ℝ) ^ (1 / 2 : ℝ)) • x) (((Real.sqrt 3 / 2 : ℝ) ^ (1 / 2 : ℝ)) • y)
    (by simp only [norm_smul, hxy])]

/-- The membership half of `reading_packing_abstract_isLeast` (from the frozen certificate). -/
theorem partial_A_packing_abstract_isLeast_mem (frozen : type_of% @OAI.sharp_fourier_certificate) :
    ∃ f : SchwartzMap ReaderA.E2 ℝ, ReaderA.IsCEAdmissible f ∧
      ReaderA.ceBound f = Real.pi / (2 * Real.sqrt 3) := by
  obtain ⟨f, -, hf, hb⟩ := closure_A_packing_abstract frozen
  exact ⟨f, hf, hb⟩

/-- The missing bridge for `reading_packing_abstract_isLeast`, isolated: the Cohn–Elkies
inequality at the triangular lattice, `f(0) ≥ (2/√3) f̂(0)` for every real Schwartz `f` with
`f̂ ≥ 0` and `f ≤ 0` off the open unit disk (Poisson summation over the triangular lattice of
minimal distance one, covolume `√3/2`). Given it, the reading follows. -/
theorem reduction_A_packing_abstract_isLeast (frozen : type_of% @OAI.sharp_fourier_certificate)
    (hCE : ∀ f : SchwartzMap ReaderA.E2 ℝ, (∀ ξ, ReaderA.IsNonnegReal (ReaderA.hat f ξ)) →
      (∀ x : ReaderA.E2, 1 ≤ ‖x‖ → f x ≤ 0) →
      2 / Real.sqrt 3 * (ReaderA.hat f 0).re ≤ f 0) :
    type_of% @ReaderA.reading_packing_abstract_isLeast := by
  refine ⟨partial_A_packing_abstract_isLeast_mem frozen, ?_⟩
  rintro B ⟨f, ⟨hpos, hre, hneg⟩, rfl⟩
  have h := hCE f hpos hneg
  rw [ReaderA.ceBound, vol_ball_half, le_div_iff₀ hre]
  have h3 : (0 : ℝ) < Real.sqrt 3 := by positivity
  have e : Real.pi / (2 * Real.sqrt 3) * (ReaderA.hat f 0).re =
      Real.pi / 4 * (2 / Real.sqrt 3 * (ReaderA.hat f 0).re) := by
    field_simp; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! Reader B, packing (complex-valued Schwartz functions) -/

lemma realRadial_cplx (f : SchwartzMap Pl ℝ) (hrad : OAI.SharpPlanar.Radial f) :
    ReaderB.RealRadial (cplx f) :=
  ⟨fun x => by simp [cplx_apply], fun x y h => by rw [cplx_apply, cplx_apply, hrad x y h]⟩

lemma fourier_cplx (f : SchwartzMap Pl ℝ) (ξ : Pl) :
    𝓕 (⇑(cplx f) : Pl → ℂ) ξ = OAI.SharpPlanar.fourier f ξ := by
  rw [coe_cplx, fourier_eq_F]

theorem closure_B_SharpCertificate (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderB.readingSharpCertificate := by
  obtain ⟨f, hrad, h0, hf0, hpos, hneg⟩ := frozen
  refine ⟨cplx f, realRadial_cplx f hrad, by rw [fourier_cplx]; exact h0,
    by simp [cplx_apply, hf0], fun ξ => ?_, fun x hx => by simpa [cplx_apply] using hneg x hx⟩
  show _ ∧ _
  rw [fourier_cplx]; exact hpos ξ

theorem closure_B_PackingAbstract (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderB.readingPackingAbstract := by
  obtain ⟨f, hrad, h0, hf0, hpos, hneg⟩ := frozen
  refine ⟨cplx f, realRadial_cplx f hrad, fun ξ => ?_, by rw [fourier_cplx, h0]; simp,
    fun x hx => by simpa [cplx_apply] using hneg x hx, ?_⟩
  · show _ ∧ _
    rw [fourier_cplx]; exact hpos ξ
  · rw [vol_closedBall_half, fourier_cplx, h0, cplx_apply, Complex.ofReal_re, hf0,
      Complex.one_re, ce_value]

theorem closure_B_RescaledWitness : type_of% @ReaderB.readingRescaledWitness := by
  intro f hr h0 hf0 hpos hneg g
  have hg : ∀ ξ, 𝓕 g ξ = 𝓕 (⇑f) ((Real.sqrt (Real.sqrt 3 / 2))⁻¹ • ξ) := fun ξ =>
    fourier_rescale (⇑f) ξ
  have hf0' : f 0 = ((2 / Real.sqrt 3 : ℝ) : ℂ) :=
    Complex.ext (by simp [hf0]) (by simp [hr.1 0])
  refine ⟨?_, ?_, fun ξ => ?_, fun x hx => ?_⟩
  · show ((Real.sqrt 3 / 2 : ℝ) : ℂ) * f (Real.sqrt (Real.sqrt 3 / 2) • 0) = 1
    rw [smul_zero, hf0', ← Complex.ofReal_mul]
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    rw [show Real.sqrt 3 / 2 * (2 / Real.sqrt 3) = 1 by field_simp, Complex.ofReal_one]
  · rw [hg, smul_zero, h0]
  · rw [hg]; exact hpos _
  · show (((Real.sqrt 3 / 2 : ℝ) : ℂ) * f (Real.sqrt (Real.sqrt 3 / 2) • x)).re ≤ 0
    rw [Complex.re_ofReal_mul]
    have h1 : 1 ≤ ‖Real.sqrt (Real.sqrt 3 / 2) • x‖ := by
      rw [norm_smul, Real.norm_of_nonneg sqrt_b_pos.le, ← sqrt_b_mul]
      exact mul_le_mul_of_nonneg_left hx sqrt_b_pos.le
    have := hneg _ h1
    have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    nlinarith

theorem closure_B_WitnessExists (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderB.readingWitnessExists := by
  obtain ⟨f, hr, h0, hf0, hpos, hneg⟩ := closure_B_SharpCertificate frozen
  obtain ⟨g0, gF0, gpos, gneg⟩ := closure_B_RescaledWitness f hr h0 hf0 hpos hneg
  let G : SchwartzMap Pl ℂ := (Real.sqrt 3 / 2 : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (scL _ sqrt_b_pos.ne') f
  have hG : (⇑G : Pl → ℂ) = fun x =>
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) * f (Real.sqrt (Real.sqrt 3 / 2) • x) := by
    funext x; simp [G, scL_apply, Complex.real_smul]
  refine ⟨G, ⟨fun x => ?_, fun x y hxy => ?_⟩, by rw [hG]; exact g0, by rw [hG]; exact gF0,
    by rw [hG]; exact gpos, by rw [hG]; exact gneg⟩
  · rw [hG]; simp [hr.1]
  · rw [hG]; dsimp only
    rw [hr.2 (Real.sqrt (Real.sqrt 3 / 2) • x) (Real.sqrt (Real.sqrt 3 / 2) • y)
      (by simp only [norm_smul, hxy])]

/-! Reader C, packing: `ℝ × ℝ` with the explicit integral, transported by `eL`. -/

lemma eL_mp : MeasurePreserving eL volume volume := by
  have h := (PiLp.volume_preserving_toLp (Fin 2)).comp (volume_preserving_finTwoArrow ℝ).symm
  convert h using 1
  funext p; ext i; fin_cases i <;> rfl

lemma fourierT_eq (F : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ) :
    ReaderC.fourierT F ξ = 𝓕 (fun y => (F (eL.symm y) : ℂ)) (eL ξ) := by
  rw [Real.fourier_eq', ← eL_mp.integral_comp eL.toHomeomorph.measurableEmbedding]
  unfold ReaderC.fourierT
  congr 1; funext x
  simp only [ContinuousLinearEquiv.symm_apply_apply,
    inner_eL, smul_eq_mul]
  rw [mul_comm]; congr 2; push_cast; ring

def fC (f : SchwartzMap Pl ℝ) : SchwartzMap (ℝ × ℝ) ℝ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ eL f

lemma coe_fC (f : SchwartzMap Pl ℝ) : (⇑(fC f) : ℝ × ℝ → ℝ) = fun x => f (eL x) := rfl

lemma fourierT_fC (f : Pl → ℝ) (ξ : ℝ × ℝ) :
    ReaderC.fourierT (fun x => f (eL x)) ξ = OAI.SharpPlanar.fourier f (eL ξ) := by
  rw [fourierT_eq, fourier_eq_F]; simp

lemma eL_zero : eL (0, 0) = 0 := map_zero eL

lemma closedDisk_eq (R : ℝ) : ReaderC.closedDisk R = eL ⁻¹' closedBall (0 : Pl) R := by
  ext x; simp [ReaderC.closedDisk, normR_eq]

lemma isSharp_fC (f : SchwartzMap Pl ℝ) (hf : OAI.SharpPlanar.SharpCertificate f) :
    ReaderC.IsSharpCertificate (fC f) := by
  obtain ⟨hrad, h0, hf0, hpos, hneg⟩ := hf
  refine ⟨fun x y h => ?_, ?_, ?_, fun ξ => ?_, fun x hx => ?_⟩
  · rw [coe_fC]; apply hrad
    rw [← normR_eq, ← normR_eq, ReaderC.normR, ReaderC.normR, h]
  · rw [coe_fC, fourierT_fC, eL_zero, h0]
  · rw [coe_fC]; dsimp only; rw [eL_zero, hf0]
  · rw [coe_fC, fourierT_fC]; exact ⟨(hpos _).2, (hpos _).1⟩
  · rw [coe_fC]; exact hneg _ (by rwa [← normR_eq])

theorem closure_C_sharp_fourier_certificate (frozen : type_of% @OAI.sharp_fourier_certificate) :
    type_of% @ReaderC.reading_sharp_fourier_certificate := by
  obtain ⟨f, hf⟩ := frozen
  exact ⟨fC f, isSharp_fC f hf⟩

theorem closure_C_two_point_bound_attains (frozen : type_of% @OAI.sharp_fourier_certificate) :
    type_of% @ReaderC.reading_two_point_bound_attains := by
  obtain ⟨f, hf⟩ := frozen
  obtain ⟨hrad, h0, hf0, hpos, hneg⟩ := isSharp_fC f hf
  refine ⟨fC f, ⟨hrad, hpos, by rw [h0]; simp, hneg⟩, ?_⟩
  rw [ReaderC.ceBound, h0, hf0, closedDisk_eq,
    eL_mp.measure_preimage measurableSet_closedBall.nullMeasurableSet, vol_closedBall_half,
    Complex.one_re, ce_value]

lemma rescaled_fC (f : SchwartzMap Pl ℝ) (x : ℝ × ℝ) :
    ReaderC.rescaledWitness (fC f) x =
      Real.sqrt 3 / 2 * f (Real.sqrt (Real.sqrt 3 / 2) • eL x) := by
  have h : eL (Real.sqrt (Real.sqrt 3 / 2) * x.1, Real.sqrt (Real.sqrt 3 / 2) * x.2) =
      Real.sqrt (Real.sqrt 3 / 2) • eL x := by
    ext i; fin_cases i <;> simp
  rw [ReaderC.rescaledWitness, coe_fC]; dsimp only; rw [h]

lemma fourierT_rescaled_fC (f : SchwartzMap Pl ℝ) (ξ : ℝ × ℝ) :
    ReaderC.fourierT (ReaderC.rescaledWitness (fC f)) ξ =
      OAI.SharpPlanar.fourier f ((Real.sqrt (Real.sqrt 3 / 2))⁻¹ • eL ξ) := by
  rw [fourierT_eq, fourier_eq_F, ← fourier_rescale]
  refine congrArg (fun F : Pl → ℂ => 𝓕 F (eL ξ)) (funext fun y => ?_)
  rw [rescaled_fC]; simp

theorem closure_C_rescaled_witness (frozen : type_of% @OAI.sharp_fourier_certificate) : type_of% @ReaderC.reading_rescaled_witness := by
  obtain ⟨f, hf⟩ := frozen
  obtain ⟨hrad, h0, hf0, hpos, hneg⟩ := hf
  refine ⟨fC f, isSharp_fC f ⟨hrad, h0, hf0, hpos, hneg⟩, ?_, ?_, fun ξ => ?_, fun x hx => ?_⟩
  · rw [rescaled_fC, eL_zero, smul_zero, hf0]
    have : (0 : ℝ) < Real.sqrt 3 := by positivity
    field_simp
  · rw [fourierT_rescaled_fC, eL_zero, smul_zero, h0]
  · rw [fourierT_rescaled_fC]; exact ⟨(hpos _).2, (hpos _).1⟩
  · rw [rescaled_fC]
    have h1 : 1 ≤ ‖Real.sqrt (Real.sqrt 3 / 2) • eL x‖ := by
      rw [norm_smul, Real.norm_of_nonneg sqrt_b_pos.le, ← sqrt_b_mul, ← normR_eq]
      exact mul_le_mul_of_nonneg_left hx sqrt_b_pos.le
    have := hneg _ h1
    have h3 : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
    nlinarith

end
end LatticeClosure

#print axioms LatticeClosure.closure_A_universal_energy_minimum
#print axioms LatticeClosure.closure_A_lattice_energy
#print axioms LatticeClosure.closure_A_atomic_abstract
#print axioms LatticeClosure.closure_B_TriAdensityOne
#print axioms LatticeClosure.closure_B_UniversalInequality
#print axioms LatticeClosure.closure_B_UniversalEquality
#print axioms LatticeClosure.closure_B_Abstract
#print axioms LatticeClosure.closure_C_universal_minimum
#print axioms LatticeClosure.closure_C_universal_lattice_energy
#print axioms LatticeClosure.closure_C_lattice_density_one
#print axioms LatticeClosure.closure_C_atomic_abstract
#print axioms LatticeClosure.closure_A_sharp_fourier_certificate
#print axioms LatticeClosure.closure_A_packing_abstract
#print axioms LatticeClosure.closure_A_rescaled_witness_from_f
#print axioms LatticeClosure.closure_A_rescaled_witness
#print axioms LatticeClosure.partial_A_packing_abstract_isLeast_mem
#print axioms LatticeClosure.reduction_A_packing_abstract_isLeast
#print axioms LatticeClosure.closure_B_SharpCertificate
#print axioms LatticeClosure.closure_B_PackingAbstract
#print axioms LatticeClosure.closure_B_RescaledWitness
#print axioms LatticeClosure.closure_B_WitnessExists
#print axioms LatticeClosure.closure_C_sharp_fourier_certificate
#print axioms LatticeClosure.closure_C_two_point_bound_attains
#print axioms LatticeClosure.closure_C_rescaled_witness
