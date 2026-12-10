import Mathlib
import Readings.Mahler
import ComparatorChallenges.SymmetricMahlerEquality
import Closure.MahlerEq

/-! # Target O, family O20: helper lemmas for readers B and C's equality case (run 2026-12-10T1028Z).
Readers B and C work in `EuclideanSpace ℝ (Fin n)`; the frozen `symmetric_mahler_equality` in `Fin n → ℝ`.
* `euclid_eq`: a symmetric convex body `K` is carried to `toLp ⁻¹' K` (the image under the volume-preserving
  `EuclideanSpace.equiv`); the inner-product polar becomes the frozen coordinate polar, and the readers' `ℝ≥0∞`
  equation becomes the frozen real one by `TargetO.MahlerEq.eq_iff` (0 < vol < ∞).
* Reader B's Hanner polytopes (intervals `{x | ∀ i, |x i| ≤ c}`, `sumInf`/`sumOne` via `toLp ∘ Fin.append`) are,
  through `WithLp`, exactly the frozen ones (`B_to`, `B_of`); its linear equivalences of `E n` are conjugates of
  those of `Fin n → ℝ` (`B_linear`).
* Reader C's Hanner polytopes (blocks via `Fin.castAdd`/`Fin.natAdd`) are literally the frozen sets
  (`C_hanner_iff`); its `E n ≃L[ℝ] E n` images of coordinate preimages are frozen linear images (`C_linear`;
  a linear equivalence of `Fin n → ℝ` is continuous, `LinearEquiv.toContinuousLinearEquiv`). -/

open MeasureTheory

namespace TargetO.MahlerEqBC

open OAI.SymmetricMahler

/-! ## Reader B's Hanner polytopes (on `EuclideanSpace`) are the frozen ones, through `WithLp` -/

theorem B_interval (c : ℝ) :
    WithLp.toLp 2 ⁻¹' {x : ReaderB.E 1 | ∀ i, |x i| ≤ c} =
      Set.Icc (fun _ : Fin 1 => -c) (fun _ : Fin 1 => c) := by
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def, abs_le]
  exact forall_and

theorem B_prod {k l : ℕ} (H₁ : Set (ReaderB.E k)) (H₂ : Set (ReaderB.E l)) :
    WithLp.toLp 2 ⁻¹' ReaderB.sumInf H₁ H₂ =
      hannerProduct (WithLp.toLp 2 ⁻¹' H₁) (WithLp.toLp 2 ⁻¹' H₂) := by
  ext z
  simp only [Set.mem_preimage, ReaderB.sumInf, hannerProduct, Set.mem_ofPred_eq, ReaderB.append]
  constructor
  · rintro ⟨x, hx, y, hy, h⟩
    exact ⟨x.ofLp, hx, y.ofLp, hy, congrArg WithLp.ofLp h⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨WithLp.toLp 2 x, hx, WithLp.toLp 2 y, hy, rfl⟩

theorem toLp_preimage_convexHull {m : ℕ} (S : Set (ReaderB.E m)) :
    WithLp.toLp 2 ⁻¹' convexHull ℝ S = convexHull ℝ (WithLp.toLp 2 ⁻¹' S) := by
  have h : ∀ T : Set (ReaderB.E m),
      WithLp.toLp 2 ⁻¹' T = (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).toLinearMap '' T := by
    intro T
    ext y
    simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.coe_coe, WithLp.linearEquiv_apply]
    constructor
    · intro hy; exact ⟨WithLp.toLp 2 y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  rw [h, h, LinearMap.image_convexHull]

theorem B_hull {k l : ℕ} (H₁ : Set (ReaderB.E k)) (H₂ : Set (ReaderB.E l)) :
    WithLp.toLp 2 ⁻¹' ReaderB.sumOne H₁ H₂ =
      hannerJoin (WithLp.toLp 2 ⁻¹' H₁) (WithLp.toLp 2 ⁻¹' H₂) := by
  rw [ReaderB.sumOne, hannerJoin, toLp_preimage_convexHull]
  congr 1
  ext z
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, ReaderB.append,
    WithLp.ofLp_zero]
  apply or_congr
  · constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x.ofLp, hx, (congrArg WithLp.ofLp h).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  · constructor
    · rintro ⟨x, hx, h⟩
      exact ⟨x.ofLp, hx, (congrArg WithLp.ofLp h).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩

theorem B_to {n : ℕ} {H : Set (ReaderB.E n)} (h : ReaderB.IsHanner n H) :
    IsHanner (WithLp.toLp 2 ⁻¹' H) := by
  induction h with
  | interval c hc => rw [B_interval]; exact IsHanner.interval c hc
  | prod _ _ ih1 ih2 => rw [B_prod]; exact IsHanner.product ih1 ih2
  | hull _ _ ih1 ih2 => rw [B_hull]; exact IsHanner.join ih1 ih2

theorem B_of {n : ℕ} {H : Set (Fin n → ℝ)} (h : IsHanner H) :
    ReaderB.IsHanner n (WithLp.ofLp ⁻¹' H) := by
  induction h with
  | interval a ha =>
    rw [← B_interval]; exact ReaderB.IsHanner.interval a ha
  | @product k l A B _ _ ih1 ih2 =>
    have e := B_prod (WithLp.ofLp ⁻¹' A) (WithLp.ofLp ⁻¹' B)
    change _ = hannerProduct A B at e
    rw [← e]; exact ReaderB.IsHanner.prod ih1 ih2
  | @join k l A B _ _ ih1 ih2 =>
    have e := B_hull (WithLp.ofLp ⁻¹' A) (WithLp.ofLp ⁻¹' B)
    change _ = hannerJoin A B at e
    rw [← e]; exact ReaderB.IsHanner.hull ih1 ih2

theorem B_linear {n : ℕ} (K : Set (ReaderB.E n)) :
    ReaderB.IsLinearHanner n K ↔ IsLinearHanner (WithLp.toLp 2 ⁻¹' K) := by
  set e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  constructor
  · rintro ⟨H, hH, T, rfl⟩
    refine ⟨WithLp.toLp 2 ⁻¹' H, B_to hH, e.symm.trans (T.trans e), ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x.ofLp, hx, ?_⟩
      change WithLp.ofLp (T x) = y
      rw [hxy]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  · rintro ⟨H, hH, T, hK⟩
    refine ⟨WithLp.ofLp ⁻¹' H, B_of hH, e.trans (T.trans e.symm), ?_⟩
    ext x
    have hx : x ∈ K ↔ x.ofLp ∈ WithLp.toLp 2 ⁻¹' K := Iff.rfl
    rw [hx, hK]
    simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨WithLp.toLp 2 y, hy, ?_⟩
      change WithLp.toLp 2 (T y) = x
      rw [hyx]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.ofLp, hy, rfl⟩

/-! ## Reader C's Hanner polytopes (coordinate blocks via `Fin.castAdd`/`Fin.natAdd`) are the frozen ones -/

theorem C_interval (a : ℝ) :
    {x : Fin 1 → ℝ | x 0 ∈ Set.Icc (-a) a} = Set.Icc (fun _ : Fin 1 => -a) (fun _ : Fin 1 => a) := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_Icc, Pi.le_def]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> rw [Subsingleton.elim i 0] <;> assumption
  · rintro ⟨h1, h2⟩; exact ⟨h1 0, h2 0⟩

theorem C_linf {k l : ℕ} (H₁ : Set (Fin k → ℝ)) (H₂ : Set (Fin l → ℝ)) :
    {x : Fin (k + l) → ℝ | (fun i : Fin k => x (Fin.castAdd l i)) ∈ H₁ ∧
        (fun j : Fin l => x (Fin.natAdd k j)) ∈ H₂} = hannerProduct H₁ H₂ := by
  ext x
  simp only [Set.mem_ofPred_eq, hannerProduct]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, _, h2, Fin.append_castAdd_natAdd.symm⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    simp only [Fin.append_left, Fin.append_right]
    exact ⟨hu, hv⟩

theorem C_left {k l : ℕ} (H₁ : Set (Fin k → ℝ)) :
    {x : Fin (k + l) → ℝ | (∀ j : Fin l, x (Fin.natAdd k j) = 0) ∧
        (fun i : Fin k => x (Fin.castAdd l i)) ∈ H₁} =
      (fun u : Fin k → ℝ => Fin.append u (0 : Fin l → ℝ)) '' H₁ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨_, h1, ?_⟩
    conv_rhs => rw [← Fin.append_castAdd_natAdd (f := x)]
    congr 1
    funext j
    exact (h0 j).symm
  · rintro ⟨u, hu, rfl⟩
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, implies_true, true_and]
    exact hu

theorem C_right {k l : ℕ} (H₂ : Set (Fin l → ℝ)) :
    {x : Fin (k + l) → ℝ | (∀ i : Fin k, x (Fin.castAdd l i) = 0) ∧
        (fun j : Fin l => x (Fin.natAdd k j)) ∈ H₂} =
      (fun v : Fin l → ℝ => Fin.append (0 : Fin k → ℝ) v) '' H₂ := by
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  constructor
  · rintro ⟨h0, h2⟩
    refine ⟨_, h2, ?_⟩
    conv_rhs => rw [← Fin.append_castAdd_natAdd (f := x)]
    congr 1
    funext i
    exact (h0 i).symm
  · rintro ⟨v, hv, rfl⟩
    simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, implies_true, true_and]
    exact hv

theorem C_hanner_iff {n : ℕ} {H : Set (Fin n → ℝ)} : ReaderC.IsHanner n H ↔ IsHanner H := by
  constructor
  · intro h
    induction h with
    | interval ha => rw [C_interval]; exact IsHanner.interval _ ha
    | linf _ _ ih1 ih2 => rw [C_linf]; exact IsHanner.product ih1 ih2
    | l1 _ _ ih1 ih2 => rw [C_left, C_right]; exact IsHanner.join ih1 ih2
  · intro h
    induction h with
    | interval a ha => rw [← C_interval]; exact ReaderC.IsHanner.interval ha
    | product _ _ ih1 ih2 => rw [← C_linf]; exact ReaderC.IsHanner.linf ih1 ih2
    | join _ _ ih1 ih2 =>
      rw [hannerJoin, ← C_left, ← C_right]; exact ReaderC.IsHanner.l1 ih1 ih2

theorem C_linear {n : ℕ} (K : Set (ReaderC.E n)) :
    ReaderC.IsLinearHanner K ↔ IsLinearHanner (WithLp.toLp 2 ⁻¹' K) := by
  set e := WithLp.linearEquiv 2 ℝ (Fin n → ℝ)
  set L := EuclideanSpace.equiv (Fin n) ℝ
  constructor
  · rintro ⟨H, hH, T, rfl⟩
    refine ⟨H, C_hanner_iff.mp hH, e.symm.trans (T.toLinearEquiv.trans e), ?_⟩
    ext y
    simp only [Set.mem_preimage, Set.mem_image, LinearEquiv.trans_apply]
    constructor
    · rintro ⟨x, hx, hxy⟩
      refine ⟨x.ofLp, hx, ?_⟩
      change WithLp.ofLp (T x) = y
      rw [hxy]
    · rintro ⟨x, hx, rfl⟩
      exact ⟨WithLp.toLp 2 x, hx, rfl⟩
  · rintro ⟨H, hH, T, hK⟩
    refine ⟨H, C_hanner_iff.mpr hH, L.trans (T.toContinuousLinearEquiv.trans L.symm), ?_⟩
    ext x
    have hx : x ∈ K ↔ x.ofLp ∈ WithLp.toLp 2 ⁻¹' K := Iff.rfl
    rw [hx, hK]
    simp only [Set.mem_image, ContinuousLinearEquiv.trans_apply]
    constructor
    · rintro ⟨y, hy, hyx⟩
      refine ⟨WithLp.toLp 2 y, hy, ?_⟩
      change WithLp.toLp 2 (T y) = x
      rw [hyx]
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.ofLp, hy, rfl⟩

end TargetO.MahlerEqBC

namespace TargetO.MahlerEqBC

open OAI.SymmetricMahler

/-- The Euclidean transfer: for a symmetric convex body `K` of `EuclideanSpace ℝ (Fin n)`, the readers'
`ℝ≥0∞` equation `vol K · vol K° = ofReal (4ⁿ/n!)` (inner-product polar) is the frozen real equation for the
coordinate copy `toLp ⁻¹' K`, hence (frozen statement) equivalent to its being a frozen linear Hanner body. -/
theorem euclid_eq (h : type_of% @OAI.SymmetricMahler.symmetric_mahler_equality) {n : ℕ} (hn : 1 ≤ n)
    (K : Set (EuclideanSpace ℝ (Fin n))) (hc : IsCompact K) (hconv : Convex ℝ K)
    (hs : ∀ x ∈ K, -x ∈ K) (hint : (interior K).Nonempty) :
    volume K * volume {y : EuclideanSpace ℝ (Fin n) | ∀ x ∈ K, inner ℝ x y ≤ 1} =
      ENNReal.ofReal ((4 : ℝ) ^ n / (n.factorial : ℝ)) ↔ IsLinearHanner (WithLp.toLp 2 ⁻¹' K) := by
  set L := EuclideanSpace.equiv (Fin n) ℝ
  have hK' : WithLp.toLp 2 ⁻¹' K = L '' K := by
    ext y
    constructor
    · intro hy; exact ⟨WithLp.toLp 2 y, hy, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact hx
  set K' : Set (Fin n → ℝ) := WithLp.toLp 2 ⁻¹' K
  have hc' : IsCompact K' := by rw [hK']; exact hc.image L.continuous
  have hconv' : Convex ℝ K' := by rw [hK']; exact hconv.linear_image L.toLinearEquiv.toLinearMap
  have hs' : ∀ x ∈ K', -x ∈ K' := fun x hx => by
    change WithLp.toLp 2 (-x) ∈ K
    rw [WithLp.toLp_neg]
    exact hs _ hx
  have hint' : (interior K').Nonempty := by
    obtain ⟨x, hx⟩ := hint
    refine ⟨L x, ?_⟩
    rw [hK', show L '' K = L.toHomeomorph '' K from rfl, ← L.toHomeomorph.image_interior]
    exact ⟨x, hx, rfl⟩
  have hvol : ∀ S : Set (Fin n → ℝ), volume (L ⁻¹' S) = volume S := fun S =>
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage_equiv S
  have hpol : {y : EuclideanSpace ℝ (Fin n) | ∀ x ∈ K, inner ℝ x y ≤ 1} = L ⁻¹' coordinatePolar K' := by
    rw [hK']
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, coordinatePolar, Set.forall_mem_image]
    refine forall₂_congr fun x _ => ?_
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rfl
  have e1 : volume K = volume K' := hvol K'
  have h0 : volume K' ≠ 0 := (Measure.measure_pos_of_nonempty_interior volume hint').ne'
  have ht : volume K' ≠ ⊤ := hc'.measure_lt_top.ne
  have hcpos : (0 : ℝ) < (4 : ℝ) ^ n / (n.factorial : ℝ) := by
    have := Nat.factorial_pos n; positivity
  rw [hpol, hvol, e1, TargetO.MahlerEq.eq_iff h0 ht hcpos]
  exact h hn hc' hconv' hs' hint'

end TargetO.MahlerEqBC
