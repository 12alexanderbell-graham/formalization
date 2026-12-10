-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/BridgeB.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniBaseLib
import Closure.EpniOrthoLib
import Closure.EpniOutputEnergyLib

namespace EpniOrtho

open OAI.EntropyPhotonNumber Finset MvPolynomial
open scoped ComplexOrder

noncomputable section

/-! ## 1. The transpose identity `oneModeBeamCoefficient η k e a b = ReaderB.Epni.v1 η a b k e` -/

lemma expand2 {R : Type*} [CommRing R] (α β γ δ A B : R) (k e : ℕ) :
    (α * A + β * B) ^ k * (γ * A + δ * B) ^ e =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (e + 1),
        ((k.choose p * e.choose q : ℕ) : R) * (α ^ p * β ^ (k - p) * γ ^ q * δ ^ (e - q)) *
          (A ^ (p + q) * B ^ ((k - p) + (e - q))) := by
  rw [add_pow, add_pow, sum_mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  push_cast
  ring

/-- The coefficients of reader B's mixing polynomial. -/
def Tc (s u : ℝ) (k e p q : ℕ) : ℝ :=
  (k.choose p * e.choose q : ℝ) * (s ^ p * u ^ (k - p) * (-u) ^ q * s ^ (e - q))

lemma coeff_mixPoly (η : ℝ) (k e a : ℕ) :
    (ReaderB.Epni.mixPoly η k e).coeff a =
      ∑ p ∈ range (k + 1), ∑ q ∈ range (e + 1),
        if a = p + q then Tc (Real.sqrt η) (Real.sqrt (1 - η)) k e p q else 0 := by
  have h : ReaderB.Epni.mixPoly η k e =
      (Polynomial.C (Real.sqrt η) * Polynomial.X + Polynomial.C (Real.sqrt (1 - η)) * 1) ^ k *
      (Polynomial.C (-Real.sqrt (1 - η)) * Polynomial.X + Polynomial.C (Real.sqrt η) * 1) ^ e := by
    simp only [ReaderB.Epni.mixPoly, mul_one]
  rw [h, expand2, Polynomial.finset_sum_coeff]
  refine sum_congr rfl fun p _ => ?_
  rw [Polynomial.finset_sum_coeff]
  refine sum_congr rfl fun q _ => ?_
  rw [show ((k.choose p * e.choose q : ℕ) : Polynomial ℝ) *
      (Polynomial.C (Real.sqrt η) ^ p * Polynomial.C (Real.sqrt (1 - η)) ^ (k - p) *
        Polynomial.C (-Real.sqrt (1 - η)) ^ q * Polynomial.C (Real.sqrt η) ^ (e - q)) *
      (Polynomial.X ^ (p + q) * 1 ^ ((k - p) + (e - q)))
      = Polynomial.C (Tc (Real.sqrt η) (Real.sqrt (1 - η)) k e p q) * Polynomial.X ^ (p + q) by
    simp only [Tc, map_mul, map_pow, map_natCast, one_pow, mul_one, Nat.cast_mul] <;> ring]
  rw [Polynomial.coeff_C_mul_X_pow]

lemma fis_zero_left (q : R2) : fis 0 q = 0 := by simp [fis]

lemma fis_sum_left {ι : Type*} (s : Finset ι) (f : ι → R2) (q : R2) :
    fis (∑ i ∈ s, f i) q = ∑ i ∈ s, fis (f i) q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [fis_zero_left]
  · intro i s hi ih
    rw [sum_insert hi, sum_insert hi, fis_add_left, ih]

lemma X0_eq (s u : ℝ) (hsu : s ^ 2 + u ^ 2 = 1) :
    (X 0 : R2) = C s * L s (-u) + C u * L u s := by
  have : (X 0 : R2) = C (s ^ 2 + u ^ 2) * X 0 := by rw [hsu, C_1, one_mul]
  rw [this, L, L]
  simp only [map_add, map_pow, map_neg]
  ring

lemma X1_eq (s u : ℝ) (hsu : s ^ 2 + u ^ 2 = 1) :
    (X 1 : R2) = C (-u) * L s (-u) + C s * L u s := by
  have : (X 1 : R2) = C (s ^ 2 + u ^ 2) * X 1 := by rw [hsu, C_1, one_mul]
  rw [this, L, L]
  simp only [map_add, map_pow, map_neg]
  ring

lemma fis_XX_left (s u : ℝ) (N k a : ℕ) (ha : a ≤ N) :
    fis (X 0 ^ k * X 1 ^ (N - k)) (L s (-u) ^ a * L u s ^ (N - a)) =
      (k.factorial : ℝ) * (N - k).factorial * Bsu s u a (N - a) k := by
  have : (X 0 ^ k * X 1 ^ (N - k) : R2) = monomial (mk N k) 1 := by
    unfold mk; rw [monomial_two, C_1, one_mul]
  rw [this, fis_monomial, coeff_P_in s u N a k ha, wt_mk]
  ring

lemma fis_XX_right (s u : ℝ) (hsu : s ^ 2 + u ^ 2 = 1) (N k a : ℕ) (hk : k ≤ N) (ha : a ≤ N) :
    fis (X 0 ^ k * X 1 ^ (N - k)) (L s (-u) ^ a * L u s ^ (N - a)) =
      (a.factorial : ℝ) * (N - a).factorial *
        ∑ p ∈ range (k + 1), ∑ q ∈ range (N - k + 1),
          if a = p + q then Tc s u k (N - k) p q else 0 := by
  rw [X0_eq s u hsu, X1_eq s u hsu, expand2, fis_sum_left, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [fis_sum_left, mul_sum]
  refine sum_congr rfl fun q hq => ?_
  rw [mem_range] at hp hq
  have e1 : (k - p) + (N - k - q) = N - (p + q) := by omega
  rw [e1, show ((k.choose p * (N - k).choose q : ℕ) : R2) *
      (C s ^ p * C u ^ (k - p) * C (-u) ^ q * C s ^ (N - k - q)) *
      (L s (-u) ^ (p + q) * L u s ^ (N - (p + q)))
      = Tc s u k (N - k) p q • (L s (-u) ^ (p + q) * L u s ^ (N - (p + q))) by
        rw [smul_eq_C_mul]; simp only [Tc, map_mul, map_pow, map_natCast, Nat.cast_mul] <;> ring,
    fis_smul_left, pairing s u hsu N (p + q) a ha]
  by_cases h : p + q = a
  · subst h
    rw [if_pos rfl, if_pos rfl]
    ring
  · rw [if_neg h, if_neg (Ne.symm h)]
    ring

lemma sqrt_aux2 (x y c : ℝ) (hx : 0 < x) (hy : 0 < y) :
    Real.sqrt (x / y) * (y * c / x) = c * Real.sqrt y / Real.sqrt x := by
  rw [Real.sqrt_div' _ hy.le]
  have hX0 := Real.sqrt_pos.2 hx
  have hY0 := Real.sqrt_pos.2 hy
  have hx2 : x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx.le).symm
  have hy2 : y = Real.sqrt y ^ 2 := (Real.sq_sqrt hy.le).symm
  set X := Real.sqrt x
  set Y := Real.sqrt y
  rw [hx2, hy2]
  field_simp

theorem transpose_N (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (N k a : ℕ) (hk : k ≤ N) (ha : a ≤ N) :
    oneModeBeamCoefficient η k (N - k) a (N - a) = ReaderB.Epni.v1 η a (N - a) k (N - k) := by
  have hsu : Real.sqrt η ^ 2 + Real.sqrt (1 - η) ^ 2 = 1 := by
    rw [Real.sq_sqrt h0, Real.sq_sqrt (sub_nonneg.2 h1)]; ring
  have key := (fis_XX_left (Real.sqrt η) (Real.sqrt (1 - η)) N k a ha).symm.trans
    (fis_XX_right (Real.sqrt η) (Real.sqrt (1 - η)) hsu N k a hk ha)
  rw [coeff_eq η N k a hk ha]
  unfold ReaderB.Epni.v1
  rw [if_pos (by omega), coeff_mixPoly]
  have hx : (0 : ℝ) < (k.factorial : ℝ) * (N - k).factorial := by positivity
  have hy : (0 : ℝ) < (a.factorial : ℝ) * (N - a).factorial := by positivity
  set B := Bsu (Real.sqrt η) (Real.sqrt (1 - η)) a (N - a) k
  set Cc := ∑ p ∈ range (k + 1), ∑ q ∈ range (N - k + 1),
    if a = p + q then Tc (Real.sqrt η) (Real.sqrt (1 - η)) k (N - k) p q else 0
  have hB : B = ((a.factorial : ℝ) * (N - a).factorial) * Cc /
      ((k.factorial : ℝ) * (N - k).factorial) := by
    rw [eq_div_iff hx.ne', ← key]; ring
  rw [hB, sqrt_aux2 _ _ _ hx hy]

/-- **Transpose identity** (reader B's `⟨p,q|V|k,l⟩` is the frozen coefficient transposed). -/
theorem oneMode_eq_v1 (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (k e a b : ℕ) :
    oneModeBeamCoefficient η k e a b = ReaderB.Epni.v1 η a b k e := by
  by_cases h : k + e = a + b
  · have := transpose_N η h0 h1 (k + e) k a (by omega) (by omega)
    rwa [show k + e - k = e by omega, show k + e - a = b by omega] at this
  · unfold oneModeBeamCoefficient ReaderB.Epni.v1
    rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-! ## 2. Reader B's 4-tuple `tsum` is the frozen `outputBlock` -/

lemma vm_eq (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) {n : ℕ} (x1 x2 m r : NumberIndex n) :
    ReaderB.Epni.vm η x1 x2 m r = beamCoefficient η m r x1 x2 := by
  unfold ReaderB.Epni.vm beamCoefficient
  exact prod_congr rfl fun j _ => (oneMode_eq_v1 η h0 h1 _ _ _ _).symm

lemma beam_zero (η : ℝ) {n : ℕ} {m r x1 x2 : NumberIndex n} (h : x1 + x2 ≠ m + r) :
    beamCoefficient η m r x1 x2 = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, m j + r j ≠ x1 j + x2 j := by
    by_contra hc
    push_neg at hc
    exact h (funext fun j => by simp only [Pi.add_apply]; exact (hc j).symm)
  exact prod_eq_zero (mem_univ j) (by unfold oneModeBeamCoefficient; rw [if_neg hj])

lemma reader_tsum (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) {n : ℕ} (ρA ρB : State n)
    (m m' r : NumberIndex n) :
    ∑' x : NumberIndex n × NumberIndex n × NumberIndex n × NumberIndex n,
      (ReaderB.Epni.vm η x.1 x.2.1 m r : ℂ) *
        (ReaderB.Epni.ent ρA.op x.1 x.2.2.1 * ReaderB.Epni.ent ρB.op x.2.1 x.2.2.2) *
        (ReaderB.Epni.vm η x.2.2.1 x.2.2.2 m' r : ℂ)
    = outputBlock η ρA ρB m m' r := by
  classical
  simp only [vm_eq η h0 h1]
  let φ : NumberIndex n × NumberIndex n →
      NumberIndex n × NumberIndex n × NumberIndex n × NumberIndex n :=
    fun p => (p.1, m + r - p.1, p.2, m' + r - p.2)
  let T := (box (m + r) ×ˢ box (m' + r)).image φ
  have hvan : ∀ x ∉ T, (beamCoefficient η m r x.1 x.2.1 : ℂ) *
      (ReaderB.Epni.ent ρA.op x.1 x.2.2.1 * ReaderB.Epni.ent ρB.op x.2.1 x.2.2.2) *
      (beamCoefficient η m' r x.2.2.1 x.2.2.2 : ℂ) = 0 := by
    intro x hx
    by_cases h1 : x.1 + x.2.1 = m + r
    · by_cases h2 : x.2.2.1 + x.2.2.2 = m' + r
      · exfalso
        apply hx
        refine mem_image.2 ⟨(x.1, x.2.2.1), mem_product.2 ⟨mem_box.2 fun j => ?_,
          mem_box.2 fun j => ?_⟩, ?_⟩
        · have := congrFun h1 j; simp only [Pi.add_apply] at this ⊢; omega
        · have := congrFun h2 j; simp only [Pi.add_apply] at this ⊢; omega
        · refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
          · funext j; have := congrFun h1 j
            simp only [Pi.add_apply, Pi.sub_apply, φ] at this ⊢; omega
          · funext j; have := congrFun h2 j
            simp only [Pi.add_apply, Pi.sub_apply, φ] at this ⊢; omega
      · rw [beam_zero η h2]; simp
    · rw [beam_zero η h1]; simp
  have hinj : ∀ p ∈ box (m + r) ×ˢ box (m' + r), ∀ q ∈ box (m + r) ×ˢ box (m' + r),
      φ p = φ q → p = q := by
    intro p _ q _ h
    simp only [φ, Prod.mk.injEq] at h
    exact Prod.ext h.1 h.2.2.1
  rw [tsum_eq_sum hvan, sum_image hinj, sum_product, outputBlock_box]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [φ]
  change _ = (beamCoefficient η m r x (m + r - x) : ℂ) * entry ρA.op x y *
    entry ρB.op (m + r - x) (m' + r - y) * (beamCoefficient η m' r y (m' + r - y) : ℂ)
  unfold ReaderB.Epni.ent ReaderB.Epni.e entry numberKet
  ring

theorem isBSO_of_reader (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) {n : ℕ} (SA SB SC : State n)
    (hC : ReaderB.Epni.IsBSOutput η SA.op SB.op SC.op) : IsBeamSplitterOutput η SA SB SC := by
  intro k l
  convert hC k l using 1
  all_goals first
    | rfl
    | (funext r; exact (reader_tsum η h0 h1 SA SB k l r).symm)

/-! ## 3. Trace one of the output -/

lemma sub_sigma {n : ℕ} (P : Finset (NumberIndex n × NumberIndex n)) :
    P ⊆ ((P.image fun p => p.1 + p.2).sigma fun m => box m).image
      (fun q => (q.2, q.1 - q.2)) := by
  intro p hp
  refine mem_image.2 ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
  · refine mem_sigma.2 ⟨mem_image.2 ⟨p, hp, rfl⟩, mem_box.2 fun j => ?_⟩
    simp only [Pi.add_apply]
    omega
  · refine Prod.ext rfl ?_
    funext j
    simp only [Pi.sub_apply, Pi.add_apply]
    omega

lemma sigma_sub {n : ℕ} (M : Finset (NumberIndex n)) :
    (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)) ⊆
      (M.biUnion fun m => box m) ×ˢ (M.biUnion fun m => box m) := by
  intro p hp
  obtain ⟨⟨m, k⟩, hq, rfl⟩ := mem_image.1 hp
  obtain ⟨hm, hk⟩ := mem_sigma.1 hq
  refine mem_product.2 ⟨mem_biUnion.2 ⟨m, hm, hk⟩, mem_biUnion.2 ⟨m, hm, mem_box.2 fun j => ?_⟩⟩
  simp only [Pi.sub_apply]
  omega

theorem trace_one_of (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) {n : ℕ} (SA SB : State n)
    (ρC : Fock n →L[ℂ] Fock n) (hC : ∀ k l, HasSum (outputBlock η SA SB k l) (entry ρC k l)) :
    HasSum (fun k => (entry ρC k k).re) 1 := by
  let a : NumberIndex n → ℝ := fun x => (entry SA.op x x).re
  let b : NumberIndex n → ℝ := fun x => (entry SB.op x x).re
  let O : NumberIndex n → NumberIndex n → ℝ := fun k e => (outputBlock η SA SB k k e).re
  let c : NumberIndex n → ℝ := fun k => (entry ρC k k).re
  have ha0 : ∀ x, 0 ≤ a x := fun x => diag_nonneg SA x
  have hb0 : ∀ x, 0 ≤ b x := fun x => diag_nonneg SB x
  have hO0 : ∀ k e, 0 ≤ O k e := fun k e => outputBlockNonneg n η SA SB k e
  have hO : ∀ k, HasSum (fun e => O k e) (c k) := fun k => Complex.hasSum_re (hC k k)
  have hc0 : ∀ k, 0 ≤ c k := fun k => hasSum_le (fun e => hO0 k e) hasSum_zero (hO k)
  have h1A : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, a x ≤ 1 := fun X =>
    sum_le_hasSum X (fun x _ => ha0 x) SA.trace_one
  have h1B : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, b x ≤ 1 := fun X =>
    sum_le_hasSum X (fun x _ => hb0 x) SB.trace_one
  -- the sector identity over a finite set of sectors
  have hS : ∀ M : Finset (NumberIndex n),
      ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), O p.1 p.2 =
        ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), a p.1 * b p.2 := by
    intro M
    rw [← sum_sigma_box M (fun p => O p.1 p.2), ← sum_sigma_box M (fun p => a p.1 * b p.2)]
    exact sum_congr rfl fun m _ => sectorSum n η hη SA SB m
  have hprod : ∀ X : Finset (NumberIndex n),
      ∑ p ∈ X ×ˢ X, a p.1 * b p.2 = (∑ x ∈ X, a x) * ∑ y ∈ X, b y := by
    intro X; rw [sum_product, sum_mul_sum]
  -- upper bound
  have hup : ∀ F G : Finset (NumberIndex n), ∑ r ∈ G, ∑ k ∈ F, O k r ≤ 1 := by
    intro F G
    let M := (F ×ˢ G).image fun p => p.1 + p.2
    let K := M.biUnion fun m => box m
    calc ∑ r ∈ G, ∑ k ∈ F, O k r = ∑ p ∈ F ×ˢ G, O p.1 p.2 := by rw [sum_comm, sum_product]
      _ ≤ ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), O p.1 p.2 :=
          sum_le_sum_of_subset_of_nonneg (sub_sigma _) fun p _ _ => hO0 _ _
      _ = ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), a p.1 * b p.2 :=
          hS M
      _ ≤ ∑ p ∈ K ×ˢ K, a p.1 * b p.2 :=
          sum_le_sum_of_subset_of_nonneg (sigma_sub M) fun p _ _ => mul_nonneg (ha0 _) (hb0 _)
      _ = (∑ x ∈ K, a x) * ∑ y ∈ K, b y := hprod K
      _ ≤ 1 * 1 := mul_le_mul (h1A K) (h1B K) (sum_nonneg fun y _ => hb0 y) zero_le_one
      _ = 1 := one_mul 1
  have hcF : ∀ F : Finset (NumberIndex n), ∑ k ∈ F, c k ≤ 1 := by
    intro F
    exact hasSum_le_of_sum_le (hasSum_sum fun k _ => hO k) (fun G => hup F G)
  have hsumm : Summable c := summable_of_sum_le hc0 hcF
  -- lower bound
  have hlow : ∀ X : Finset (NumberIndex n), (∑ x ∈ X, a x) * ∑ y ∈ X, b y ≤ ∑' k, c k := by
    intro X
    let M := (X ×ˢ X).image fun p => p.1 + p.2
    let K := M.biUnion fun m => box m
    calc (∑ x ∈ X, a x) * ∑ y ∈ X, b y = ∑ p ∈ X ×ˢ X, a p.1 * b p.2 := (hprod X).symm
      _ ≤ ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), a p.1 * b p.2 :=
          sum_le_sum_of_subset_of_nonneg (sub_sigma _) fun p _ _ => mul_nonneg (ha0 _) (hb0 _)
      _ = ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), O p.1 p.2 :=
          (hS M).symm
      _ ≤ ∑ p ∈ K ×ˢ K, O p.1 p.2 :=
          sum_le_sum_of_subset_of_nonneg (sigma_sub M) fun p _ _ => hO0 _ _
      _ = ∑ k ∈ K, ∑ r ∈ K, O k r := sum_product _ _ _
      _ ≤ ∑ k ∈ K, c k := sum_le_sum fun k _ => sum_le_hasSum K (fun r _ => hO0 k r) (hO k)
      _ ≤ ∑' k, c k := hsumm.sum_le_tsum K (fun k _ => hc0 k)
  have hlow2 : ∀ X Y : Finset (NumberIndex n), (∑ x ∈ X, a x) * ∑ y ∈ Y, b y ≤ ∑' k, c k := by
    intro X Y
    classical
    refine le_trans (mul_le_mul (sum_le_sum_of_subset_of_nonneg subset_union_left
      fun x _ _ => ha0 x) (sum_le_sum_of_subset_of_nonneg (subset_union_right (s₁ := X))
      fun x _ _ => hb0 x) (sum_nonneg fun y _ => hb0 y)
      (sum_nonneg fun x _ => ha0 x)) (hlow (X ∪ Y))
  have hlow3 : ∀ X : Finset (NumberIndex n), (∑ x ∈ X, a x) * 1 ≤ ∑' k, c k := by
    intro X
    refine hasSum_le_of_sum_le (SB.trace_one.mul_left (∑ x ∈ X, a x)) fun Y => ?_
    rw [← mul_sum]
    exact hlow2 X Y
  have hge : 1 ≤ ∑' k, c k :=
    hasSum_le_of_sum_le SA.trace_one fun X => by simpa using hlow3 X
  have hle : ∑' k, c k ≤ 1 := hasSum_le_of_sum_le hsumm.hasSum hcF
  have := hsumm.hasSum
  rwa [le_antisymm hle hge] at this

/-! ## 4. Positivity of the output -/

lemma beam_zero_box (η : ℝ) {n : ℕ} {k r x : NumberIndex n} (hx : x ∉ box (k + r)) :
    beamCoefficient η k r x (k + r - x) = 0 := by
  apply beam_zero
  intro h
  apply hx
  refine mem_box.2 fun j => ?_
  have := congrFun h j
  simp only [Pi.add_apply, Pi.sub_apply] at this ⊢
  omega

lemma outputBlock_big (η : ℝ) {n : ℕ} (ρA ρB : State n) (k l r : NumberIndex n)
    (U : Finset (NumberIndex n)) (hk : box (k + r) ⊆ U) (hl : box (l + r) ⊆ U) :
    outputBlock η ρA ρB k l r = ∑ x ∈ U, ∑ y ∈ U,
      (beamCoefficient η k r x (k + r - x) : ℂ) * entry ρA.op x y *
        entry ρB.op (k + r - x) (l + r - y) * (beamCoefficient η l r y (l + r - y) : ℂ) := by
  rw [outputBlock_box, sum_subset hk]
  · refine sum_congr rfl fun x _ => ?_
    rw [sum_subset hl]
    intro y _ hy
    rw [beam_zero_box η hy]
    simp
  · intro x _ hx
    rw [beam_zero_box η hx]
    simp

lemma schur_quad {n : ℕ} {I : Type*} [Fintype I] (ρA ρB : State n) (f g : I → NumberIndex n)
    (w : I → ℂ) :
    0 ≤ ∑ p, ∑ q, star (w p) * w q * (entry ρA.op (f p) (f q) * entry ρB.op (g p) (g q)) := by
  classical
  have hPQ := (kernel_posSemidef ρA.op ρA.positive f).hadamard
    (kernel_posSemidef ρB.op ρB.positive g)
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hPQ).2 w
  convert h using 1
  simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, Pi.star_apply,
    mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

lemma quad_nonneg (η : ℝ) {n : ℕ} (ρA ρB : State n) (r : NumberIndex n)
    (F : Finset (NumberIndex n)) (ψ : NumberIndex n → ℂ) :
    0 ≤ ∑ k ∈ F, ∑ l ∈ F, star (ψ k) * ψ l * outputBlock η ρA ρB k l r := by
  classical
  let U := F.biUnion fun k => box (k + r)
  have hU : ∀ k ∈ F, box (k + r) ⊆ U := fun k hk => subset_biUnion_of_mem (fun k => box (k + r)) hk
  have h := schur_quad ρA ρB (I := ↥(F ×ˢ U)) (fun p => p.1.2) (fun p => p.1.1 + r - p.1.2)
    (fun p => ψ p.1.1 * (beamCoefficient η p.1.1 r p.1.2 (p.1.1 + r - p.1.2) : ℂ))
  have key : ∑ k ∈ F, ∑ l ∈ F, star (ψ k) * ψ l * outputBlock η ρA ρB k l r =
      ∑ p ∈ F ×ˢ U, ∑ q ∈ F ×ˢ U,
        star (ψ p.1 * (beamCoefficient η p.1 r p.2 (p.1 + r - p.2) : ℂ)) *
          (ψ q.1 * (beamCoefficient η q.1 r q.2 (q.1 + r - q.2) : ℂ)) *
          (entry ρA.op p.2 q.2 * entry ρB.op (p.1 + r - p.2) (q.1 + r - q.2)) := by
    rw [sum_product]
    refine sum_congr rfl fun k hk => ?_
    simp only [sum_product]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun l hl => ?_
    rw [outputBlock_big η ρA ρB k l r U (hU k hk) (hU l hl), mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  rw [key]
  have h := schur_quad ρA ρB (I := ↥(F ×ˢ U)) (fun p => p.1.2) (fun p => p.1.1 + r - p.1.2)
    (fun p => ψ p.1.1 * (beamCoefficient η p.1.1 r p.1.2 (p.1.1 + r - p.1.2) : ℂ))
  refine le_of_le_of_eq h ?_
  rw [← Finset.sum_coe_sort (F ×ˢ U)]
  refine sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_coe_sort (F ×ˢ U)]

theorem output_positive (η : ℝ) {n : ℕ} (SA SB : State n) (ρC : Fock n →L[ℂ] Fock n)
    (hC : ∀ k l, HasSum (outputBlock η SA SB k l) (entry ρC k l)) : ρC.IsPositive := by
  have hfin : ∀ (F : Finset (NumberIndex n)) (ψ : NumberIndex n → ℂ),
      0 ≤ ∑ k ∈ F, ∑ l ∈ F, star (ψ k) * ψ l * entry ρC k l := by
    intro F ψ
    have hs : HasSum (fun r => ∑ k ∈ F, ∑ l ∈ F, star (ψ k) * ψ l * outputBlock η SA SB k l r)
        (∑ k ∈ F, ∑ l ∈ F, star (ψ k) * ψ l * entry ρC k l) :=
      hasSum_sum fun k _ => hasSum_sum fun l _ => (hC k l).mul_left _
    exact hs.nonneg fun r => quad_nonneg η SA SB r F ψ
  have hvec : ∀ (F : Finset (NumberIndex n)) (x : Fock n),
      inner ℂ (∑ k ∈ F, x k • numberKet k) (ρC (∑ k ∈ F, x k • numberKet k)) =
        ∑ k ∈ F, ∑ l ∈ F, star (x k) * x l * entry ρC k l := by
    intro F x
    simp only [map_sum, map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right, entry,
      mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [Complex.star_def]
    ring
  have hall : ∀ x : Fock n, 0 ≤ inner ℂ x (ρC x) := by
    intro x
    have hx : HasSum (fun k => x k • numberKet k) x := by
      have := lp.hasSum_single (E := fun _ : NumberIndex n => ℂ) (p := 2) (by norm_num) x
      convert this using 2 with k
      unfold numberKet
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    have hx' : Filter.Tendsto (fun F : Finset (NumberIndex n) => ∑ k ∈ F, x k • numberKet k)
        Filter.atTop (nhds x) := hx
    have hcont : Continuous fun v : Fock n => inner ℂ v (ρC v) :=
      continuous_id.inner ρC.continuous
    have ht := (hcont.tendsto x).comp hx'
    exact ge_of_tendsto' ht fun F => by
      simp only [Function.comp_apply, id]
      rw [hvec]
      exact hfin F _
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  have hz : inner ℂ (ρC x) x = (starRingEnd ℂ) (inner ℂ x (ρC x)) :=
    (inner_conj_symm (ρC x) x).symm
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (hall x)
  rw [hz]
  generalize inner ℂ x (ρC x) = z at hre him ⊢
  refine ⟨Complex.ext (by simp) (by simp [← him]), by simpa using hre⟩

/-! ## 5. The bridge and the readings -/

theorem outputBridgeB : EpniClosure.OutputBridgeB := by
  intro n η h0 h1 SA SB ρC hC
  have hC' : ∀ k l, HasSum (outputBlock η SA SB k l) (entry ρC k l) := by
    intro k l
    convert hC k l using 1
    all_goals first
      | rfl
      | (funext r; exact (reader_tsum η h0 h1 SA SB k l r).symm)
  refine ⟨⟨ρC, output_positive η SA SB ρC hC', trace_one_of η ⟨h0, h1⟩ SA SB ρC hC'⟩, rfl, ?_⟩
  exact hC'

theorem closure_B_thm_epni' (hE : EpniClosure.EntropyBridgeB) :
    type_of% @ReaderB.Epni.reading_thm_epni :=
  EpniClosure.closure_B_thm_epni hE outputBridgeB

theorem closure_B_abstract_epni' (hE : EpniClosure.EntropyBridgeB) :
    type_of% @ReaderB.Epni.reading_abstract_epni :=
  EpniClosure.closure_B_abstract_epni hE outputBridgeB

end

end EpniOrtho

#print axioms EpniOrtho.oneMode_eq_v1
#print axioms EpniOrtho.outputBridgeB
#print axioms EpniOrtho.closure_B_thm_epni'
#print axioms EpniOrtho.closure_B_abstract_epni'
