import Closure.Bridge2Defs

/-! # A5 paper 2 bridges, writer V6: random lattices against reader B (rl_B, rlSupp_B, hnfInj_B)

Every finite-index sublattice of `ℤ^n` has a column Hermite normal form basis (`V6_exists`), it is unique
(`V6_unique`), and the index equals its determinant (`V6_index`, via `Submodule.natAbs_det_basis_change`). -/

open QL QL.Common QL.P02 QL.Euclid Matrix
open scoped ENNReal

namespace Bridge2

theorem V6_sum_single {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hup : ∀ i j, j < i → H i j = 0)
    (c : Fin n → ℤ) (i : Fin n) (hc : ∀ j, i < j → c j = 0) :
    ∑ j, c j * H i j = c i * H i i := by
  rw [Finset.sum_eq_single i]
  · intro j _ hji
    rcases lt_or_gt_of_ne hji with h | h
    · rw [hup i j h, mul_zero]
    · rw [hc j h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem V6_coef_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hup : ∀ i j, j < i → H i j = 0)
    (hpos : ∀ i, 0 < H i i) (c : Fin n → ℤ) (k : Fin n)
    (hx : ∀ i, k < i → ∑ j, c j * H i j = 0) : ∀ i, k < i → c i = 0 := by
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro hki
    have h1 := V6_sum_single H hup c i (fun j hij => ih j hij (hki.trans hij))
    rw [hx i hki] at h1
    rcases mul_eq_zero.1 h1.symm with h | h
    · exact h
    · exact absurd h (hpos i).ne'

theorem V6_eval {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) (i : Fin n) :
    (∑ j, c j • fun i : Fin n => H i j) i = ∑ j, c j * H i j := by
  simp [Finset.sum_apply]

theorem V6_dvd {n : ℕ} (H : Matrix (Fin n) (Fin n) ℤ) (hup : ∀ i j, j < i → H i j = 0)
    (hpos : ∀ i, 0 < H i i) {x : Fin n → ℤ}
    (hx : x ∈ Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j)) (k : Fin n)
    (hlow : ∀ i, k < i → x i = 0) : H k k ∣ x k := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hx
  have hz := V6_coef_zero H hup hpos c k (fun i hi => by rw [← V6_eval]; exact hlow i hi)
  rw [V6_eval, V6_sum_single H hup c k hz]
  exact Dvd.intro_left _ rfl

theorem V6_unique {n : ℕ} {H H' : Matrix (Fin n) (Fin n) ℤ} {L : Submodule ℤ (Fin n → ℤ)}
    (h : ReaderLat2B.IsHNF H L) (h' : ReaderLat2B.IsHNF H' L) : H = H' := by
  obtain ⟨hup, hpos, hred, hL⟩ := h
  obtain ⟨hup', hpos', hred', hL'⟩ := h'
  have colmem : ∀ j, (fun i => H i j) ∈ L := fun j => by rw [hL]; exact Submodule.subset_span ⟨j, rfl⟩
  have colmem' : ∀ j, (fun i => H' i j) ∈ L := fun j => by rw [hL']; exact Submodule.subset_span ⟨j, rfl⟩
  have tomem : ∀ x, x ∈ L → x ∈ Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j) :=
    fun x hx => by rw [← hL]; exact hx
  have tomem' : ∀ x, x ∈ L → x ∈ Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H' i j) :=
    fun x hx => by rw [← hL']; exact hx
  have hdiag : ∀ k, H k k = H' k k := by
    intro k
    have d1 : H k k ∣ H' k k := V6_dvd H hup hpos (tomem _ (colmem' k)) k (fun i hi => hup' i k hi)
    have d2 : H' k k ∣ H k k := V6_dvd H' hup' hpos' (tomem' _ (colmem k)) k (fun i hi => hup i k hi)
    exact Int.dvd_antisymm (hpos k).le (hpos' k).le d1 d2
  ext i j
  have hy : (fun i => H i j - H' i j) ∈ L := L.sub_mem (colmem j) (colmem' j)
  suffices hs : ∀ i, H i j - H' i j = 0 by linarith [hs i]
  intro i
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have hd : H i i ∣ H i j - H' i j := V6_dvd H hup hpos (tomem _ hy) i ih
    rcases lt_trichotomy i j with hij | rfl | hij
    · obtain ⟨a1, a2⟩ := hred i j hij
      obtain ⟨b1, b2⟩ := hred' i j hij
      rw [← hdiag i] at b2
      exact Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
    · rw [hdiag, sub_self]
    · rw [hup i j hij, hup' i j hij, sub_self]

theorem V6_single_mem {n : ℕ} {L : Submodule ℤ (Fin n → ℤ)} (hL : Finite ((Fin n → ℤ) ⧸ L)) (k : Fin n) :
    ∃ m : ℕ, 0 < m ∧ (Pi.single k (m : ℤ) : Fin n → ℤ) ∈ L := by
  classical
  let q : (Fin n → ℤ) ⧸ L := Submodule.Quotient.mk (Pi.single k (1:ℤ))
  refine ⟨addOrderOf q, (isOfFinAddOrder_of_finite q).addOrderOf_pos, ?_⟩
  have e : (Pi.single k ((addOrderOf q : ℕ) : ℤ) : Fin n → ℤ) = (addOrderOf q) • Pi.single k (1:ℤ) := by
    ext i; by_cases h : i = k <;> simp [Pi.single_apply, h]
  rw [e, ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_nsmul, Submodule.mkQ_apply]
  exact addOrderOf_nsmul_eq_zero q

theorem V6_piv {n : ℕ} {L : Submodule ℤ (Fin n → ℤ)} (hL : Finite ((Fin n → ℤ) ⧸ L)) (k : Fin n) :
    ∃ h : Fin n → ℤ, h ∈ L ∧ (∀ i, k < i → h i = 0) ∧ 0 < h k ∧
      ∀ x ∈ L, (∀ i, k < i → x i = 0) → h k ∣ x k := by
  classical
  have hex : ∃ m : ℕ, 0 < m ∧ ∃ x ∈ L, (∀ i, k < i → x i = 0) ∧ x k = m := by
    obtain ⟨m, hm, hmem⟩ := V6_single_mem hL k
    exact ⟨m, hm, _, hmem, fun i hi => by simp [Pi.single_apply, hi.ne'], by simp⟩
  obtain ⟨hd, h, hh, hlow, hk⟩ := Nat.find_spec hex
  refine ⟨h, hh, hlow, by rw [hk]; exact_mod_cast hd, ?_⟩
  intro x hx hxl
  rw [hk]
  have hdpos : (0:ℤ) < (Nat.find hex : ℤ) := by exact_mod_cast hd
  by_contra hnd
  have hr : x k % (Nat.find hex : ℤ) ≠ 0 := fun h0 => hnd (Int.dvd_of_emod_eq_zero h0)
  have hr0 : 0 ≤ x k % (Nat.find hex : ℤ) := Int.emod_nonneg _ hdpos.ne'
  have hr1 : x k % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ hdpos
  have hlt : (x k % (Nat.find hex : ℤ)).toNat < Nat.find hex := by
    generalize x k % (Nat.find hex : ℤ) = r at *; omega
  apply Nat.find_min hex hlt
  refine ⟨by generalize x k % (Nat.find hex : ℤ) = r at *; omega, x - (x k / (Nat.find hex : ℤ)) • h,
    L.sub_mem hx (L.smul_mem _ hh), fun i hi => by simp [hxl i hi, hlow i hi], ?_⟩
  show x k - (x k / (Nat.find hex : ℤ)) * h k = ((x k % (Nat.find hex : ℤ)).toNat : ℤ)
  rw [hk, Int.toNat_of_nonneg hr0, Int.emod_def]; ring

theorem V6_col {n : ℕ} {L : Submodule ℤ (Fin n → ℤ)} (p : Fin n → Fin n → ℤ) (hpL : ∀ k, p k ∈ L)
    (hplow : ∀ k i, k < i → p k i = 0) (hppos : ∀ k, 0 < p k k) (j : Fin n) :
    ∀ t : ℕ, ∃ v ∈ L, (∀ i, j < i → v i = 0) ∧ v j = p j j ∧
      ∀ i : Fin n, i < j → j.val ≤ i.val + t → 0 ≤ v i ∧ v i < p i i := by
  intro t
  induction t with
  | zero =>
    refine ⟨p j, hpL j, hplow j, rfl, fun i hij h => absurd h ?_⟩
    have := Fin.lt_iff_val_lt_val.1 hij; omega
  | succ t ih =>
    obtain ⟨v, hv, hvlow, hvj, hvred⟩ := ih
    by_cases ht : t + 1 ≤ j.val
    · let k : Fin n := ⟨j.val - (t + 1), by omega⟩
      have hkj : k < j := Fin.lt_iff_val_lt_val.2 (by simp [k]; omega)
      refine ⟨v - (v k / p k k) • p k, L.sub_mem hv (L.smul_mem _ (hpL k)), ?_, ?_, ?_⟩
      · intro i hi
        simp [hvlow i hi, hplow k i (hkj.trans hi)]
      · simp [hvj, hplow k j hkj]
      · intro i hij hti
        by_cases hik : i = k
        · subst hik
          show 0 ≤ v k - (v k / p k k) * p k k ∧ v k - (v k / p k k) * p k k < p k k
          have h1 : v k - (v k / p k k) * p k k = v k % p k k := by rw [Int.emod_def]; ring
          rw [h1]
          exact ⟨Int.emod_nonneg _ (hppos k).ne', Int.emod_lt_of_pos _ (hppos k)⟩
        · have hki : k < i := by
            have : k.val ≠ i.val := fun h => hik (Fin.ext h).symm
            exact Fin.lt_iff_val_lt_val.2 (by simp [k] at this ⊢; omega)
          have hpi : p k i = 0 := hplow k i hki
          have := hvred i hij (by have := Fin.lt_iff_val_lt_val.1 hki; simp [k] at this; omega)
          simpa [hpi] using this
    · refine ⟨v, hv, hvlow, hvj, fun i hij hti => hvred i hij ?_⟩
      have := Fin.lt_iff_val_lt_val.1 hij; omega

theorem V6_exists {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) (hL : Finite ((Fin n → ℤ) ⧸ L)) :
    ∃ H, ReaderLat2B.IsHNF H L := by
  choose p hpL hplow hppos hpdvd using V6_piv hL
  choose V hVL hVlow hVj hVred using fun j => V6_col p hpL hplow hppos j n
  let H : Matrix (Fin n) (Fin n) ℤ := fun i j => V j i
  have hdiag : ∀ i, H i i = p i i := fun i => hVj i
  have hup : ∀ i j, j < i → H i j = 0 := fun i j h => hVlow j i h
  refine ⟨H, hup, fun i => by rw [hdiag]; exact hppos i,
    fun i j hij => by rw [hdiag]; exact hVred j i hij (by omega), ?_⟩
  apply le_antisymm
  · have key : ∀ m : ℕ, ∀ x ∈ L, (∀ i : Fin n, m ≤ i.val → x i = 0) →
        x ∈ Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j) := by
      intro m
      induction m with
      | zero =>
        intro x _ hx
        have : x = 0 := funext fun i => hx i (Nat.zero_le _)
        rw [this]; exact Submodule.zero_mem _
      | succ m ih =>
        intro x hx hz
        by_cases hm : m < n
        · let j : Fin n := ⟨m, hm⟩
          obtain ⟨c, hc⟩ := hpdvd j x hx (fun i hi => hz i (by
            have := Fin.lt_iff_val_lt_val.1 hi; simp [j] at this; omega))
          have hcol : (fun i : Fin n => H i j) ∈
              Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j) :=
            Submodule.subset_span ⟨j, rfl⟩
          have hy := ih (x - c • fun i => H i j) (L.sub_mem hx (L.smul_mem _ (hVL j))) (by
            intro i hi
            rcases eq_or_lt_of_le hi with h | h
            · have hij : i = j := Fin.ext h.symm
              show x i - c * H i j = 0
              rw [hij, hdiag, hc]; ring
            · have hji : j < i := Fin.lt_iff_val_lt_val.2 h
              show x i - c * H i j = 0
              rw [hz i h, hup i j hji]; ring)
          have := Submodule.add_mem _ hy (Submodule.smul_mem _ c hcol)
          simpa using this
        · exact ih x hx (fun i hi => absurd i.isLt (by omega))
    intro x hx
    exact key n x hx (fun i hi => absurd i.isLt (by omega))
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact hVL j

theorem V6_det_pos {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hup : ∀ i j, j < i → H i j = 0)
    (hpos : ∀ i, 0 < H i i) : H.det = ∏ i, H i i ∧ 0 < H.det := by
  have hd : H.det = ∏ i, H i i := Matrix.det_of_isUpperTriangular (fun i j h => hup i j h)
  exact ⟨hd, hd ▸ Finset.prod_pos (fun i _ => hpos i)⟩

theorem V6_index {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} {L : Submodule ℤ (Fin n → ℤ)}
    (h : ReaderLat2B.IsHNF H L) : (Nat.card ((Fin n → ℤ) ⧸ L) : ℤ) = H.det := by
  obtain ⟨hup, hpos, -, hL⟩ := h
  obtain ⟨-, hdet⟩ := V6_det_pos hup hpos
  have hli : LinearIndependent ℤ H.col := Matrix.linearIndependent_cols_of_det_ne_zero hdet.ne'
  have hL' : Submodule.span ℤ (Set.range H.col) = L := by rw [hL]; rfl
  let bL : Module.Basis (Fin n) ℤ L := (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hL')
  have hb := Submodule.natAbs_det_basis_change (Pi.basisFun ℤ (Fin n)) L bL
  have hm : (Pi.basisFun ℤ (Fin n)).toMatrix ((↑) ∘ bL) = H := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr, Function.comp_apply]
    show ((LinearEquiv.ofEq _ _ hL') (Module.Basis.span hli j) : Fin n → ℤ) i = H i j
    rw [LinearEquiv.coe_ofEq_apply, Module.Basis.span_apply]
    rfl
  rw [Module.Basis.det_apply, hm] at hb
  rw [← hb, Int.natCast_natAbs, abs_of_pos hdet]

theorem V6_finite {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} {L : Submodule ℤ (Fin n → ℤ)}
    (h : ReaderLat2B.IsHNF H L) : Finite ((Fin n → ℤ) ⧸ L) := by
  apply Nat.finite_of_card_ne_zero
  have h1 := V6_index h
  have h2 := (V6_det_pos h.1 h.2.1).2
  omega

theorem V6_spec {n : ℕ} (L : ReaderLat2B.FiniteIdx n) : ReaderLat2B.IsHNF (ReaderLat2B.hnf L.1) L.1 :=
  Classical.epsilon_spec (V6_exists L.1 L.2)

theorem hnfInj_B {n : ℕ} : Function.Injective fun L : ReaderLat2B.FiniteIdx n => ReaderLat2B.hnf L.1 := by
  intro L1 L2 h
  have h' : ReaderLat2B.hnf L1.1 = ReaderLat2B.hnf L2.1 := h
  apply Subtype.ext
  rw [(V6_spec L1).2.2.2, (V6_spec L2).2.2.2, h']

theorem V6_supp {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hH : IsHermiteForm H) :
    ∃ L : ReaderLat2B.FiniteIdx n, ReaderLat2B.hnf L.1 = H := by
  have hh : ReaderLat2B.IsHNF H (Submodule.span ℤ (Set.range fun j : Fin n => fun i : Fin n => H i j)) :=
    ⟨hH.upper, hH.pos, hH.reduced, rfl⟩
  exact ⟨⟨_, V6_finite hh⟩, V6_unique (V6_spec ⟨_, V6_finite hh⟩) hh⟩

theorem V6_weight {n : ℕ} (L : ReaderLat2B.FiniteIdx n) :
    ReaderLat2B.wnWeight n L = latticeWeight n (ReaderLat2B.hnf L.1) := by
  have hs := V6_spec L
  have hd := V6_index hs
  have hH : IsHermiteForm (ReaderLat2B.hnf L.1) := ⟨hs.1, hs.2.1, hs.2.2.1⟩
  unfold ReaderLat2B.wnWeight latticeWeight
  rw [if_pos hH]
  have hc : ((Nat.card ((Fin n → ℤ) ⧸ L.1) : ℕ) : ℝ) = ((ReaderLat2B.hnf L.1).det : ℝ) := by
    exact_mod_cast hd
  rw [hc]
  simp [ReaderLat2B.omegaW, tent, dilation, _root_.zpow_neg, zpow_natCast, inv_pow]

theorem V6_sum {n : ℕ} :
    ∑' L : ReaderLat2B.FiniteIdx n, ReaderLat2B.wnWeight n L = ∑' H, latticeWeight n H := by
  simp_rw [V6_weight]
  refine Function.Injective.tsum_eq (f := latticeWeight n) hnfInj_B ?_
  intro H hH
  have hh : IsHermiteForm H := by
    by_contra h
    exact hH (by simp [latticeWeight, h])
  obtain ⟨L, hL⟩ := V6_supp hh
  exact ⟨L, hL⟩

theorem V6_tent_pos {τ : ℝ} (hτ : 0 < τ) (h : 0 < tent τ) : τ < 2 := by
  unfold tent at h
  rw [lt_max_iff] at h
  rcases h with h | h
  · exact absurd h (lt_irrefl 0)
  · have h1 : Real.logb 2 τ < 1 := by
      have := le_abs_self (Real.logb 2 τ); linarith
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hτ] at h1
    simpa using h1

theorem V6_bound {n : ℕ} {H : Matrix (Fin n) (Fin n) ℤ} (hw : latticeWeight n H ≠ 0) :
    ∀ i j, 0 ≤ H i j ∧ H i j < 2 * (dilation n : ℤ) ^ n := by
  have hh : IsHermiteForm H := by
    by_contra h
    exact hw (by simp [latticeWeight, h])
  obtain ⟨hd, hdpos⟩ := V6_det_pos hh.upper hh.pos
  have hdetlt : H.det < 2 * (dilation n : ℤ) ^ n := by
    unfold latticeWeight at hw
    rw [if_pos hh, Ne, ENNReal.ofReal_eq_zero, not_le] at hw
    have hdr : (0 : ℝ) < (H.det : ℝ) := by exact_mod_cast hdpos
    have hS : (0 : ℝ) < ((dilation n : ℕ) : ℝ) ^ n := by
      unfold dilation; positivity
    have ht : 0 < tent ((H.det : ℝ) / ((dilation n : ℕ) : ℝ) ^ n) := by
      by_contra hneg
      rw [not_lt] at hneg
      have : (H.det : ℝ)⁻¹ ^ n * tent ((H.det : ℝ) / ((dilation n : ℕ) : ℝ) ^ n) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      push_cast at hw this
      linarith
    have := V6_tent_pos (div_pos hdr hS) ht
    rw [div_lt_iff₀ hS] at this
    exact_mod_cast this
  have hdiag : ∀ i, H i i ≤ H.det := fun i =>
    Int.le_of_dvd hdpos (hd ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  intro i j
  rcases lt_trichotomy i j with hij | rfl | hij
  · obtain ⟨a, b⟩ := hh.reduced i j hij
    exact ⟨a, by linarith [hdiag i]⟩
  · exact ⟨(hh.pos i).le, by linarith [hdiag i]⟩
  · rw [hh.upper i j hij]; exact ⟨le_rfl, by unfold dilation; positivity⟩

theorem V6_tot_ne_top {n : ℕ} : ∑' H, latticeWeight n H ≠ ∞ := by
  classical
  let s : Finset (Matrix (Fin n) (Fin n) ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) (2 * (dilation n : ℤ) ^ n)
  rw [tsum_eq_sum (s := s)]
  · rw [ENNReal.sum_ne_top]
    intro H _
    unfold latticeWeight
    split_ifs
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  · intro H hH
    by_contra hw
    apply hH
    exact Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 fun j => Finset.mem_Ico.2 (V6_bound hw i j)

theorem V6_tot_ne_zero {n : ℕ} : ∑' H, latticeWeight n H ≠ 0 := by
  let H0 : Matrix (Fin n) (Fin n) ℤ := Matrix.diagonal fun _ => ((dilation n : ℕ) : ℤ)
  have hS : (0 : ℤ) < ((dilation n : ℕ) : ℤ) := by unfold dilation; positivity
  have hSn : 0 < dilation n := by unfold dilation; positivity
  have hH0 : IsHermiteForm H0 :=
    ⟨fun i j h => Matrix.diagonal_apply_ne _ (ne_of_gt h),
     fun i => by simp [H0, hSn],
     fun i j h => by simp [H0, Matrix.diagonal_apply_ne _ (ne_of_lt h), hSn]⟩
  have hdet : H0.det = ((dilation n : ℕ) : ℤ) ^ n := by
    simp [H0, Matrix.det_diagonal]
  have hpos : 0 < latticeWeight n H0 := by
    unfold latticeWeight
    rw [if_pos hH0, ENNReal.ofReal_pos, hdet]
    have hSr : (0 : ℝ) < ((dilation n : ℕ) : ℝ) := by exact_mod_cast hS
    push_cast
    rw [div_self (by positivity)]
    simp [tent]
    positivity
  exact (lt_of_lt_of_le hpos (ENNReal.le_tsum H0)).ne'

theorem V6_weighted_apply {α : Type*} (w : α → ℝ≥0∞) (d : α) (h0 : ∑' a, w a ≠ 0) (ht : ∑' a, w a ≠ ∞)
    (a : α) : PMF.weighted w d a = w a / ∑' a, w a := by
  unfold PMF.weighted
  rw [dif_pos ⟨h0, ht⟩, PMF.normalize_apply, div_eq_mul_inv]

theorem rl_B {n : ℕ} (L : ReaderLat2B.FiniteIdx n) :
    randomLattice n (ReaderLat2B.hnfQ (ReaderLat2B.hnf L.1)) =
      ReaderLat2B.wnWeight n L / ∑' L' : ReaderLat2B.FiniteIdx n, ReaderLat2B.wnWeight n L' := by
  rw [V6_sum, V6_weight]
  unfold randomLattice ReaderLat2B.hnfQ
  rw [PMF.map_apply, tsum_eq_single (ReaderLat2B.hnf L.1)]
  · rw [if_pos rfl, V6_weighted_apply _ _ V6_tot_ne_zero V6_tot_ne_top]
  · intro H hH
    rw [if_neg]
    intro heq
    exact hH (Matrix.map_injective Int.cast_injective heq.symm)

theorem rlSupp_B {n : ℕ} (B : RatMatrix n n) (hB : randomLattice n B ≠ 0) :
    ∃ L : ReaderLat2B.FiniteIdx n, B = ReaderLat2B.hnfQ (ReaderLat2B.hnf L.1) := by
  have hmem : B ∈ (randomLattice n).support := (PMF.mem_support_iff _ _).2 hB
  unfold randomLattice at hmem
  obtain ⟨H, hH, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hmem
  rw [PMF.mem_support_iff, V6_weighted_apply _ _ V6_tot_ne_zero V6_tot_ne_top] at hH
  have hw : latticeWeight n H ≠ 0 := fun h => hH (by rw [h, ENNReal.zero_div])
  have hh : IsHermiteForm H := by
    by_contra h
    exact hw (by simp [latticeWeight, h])
  obtain ⟨L, hL⟩ := V6_supp hh
  exact ⟨L, by rw [hL]; rfl⟩

end Bridge2

#print axioms Bridge2.rl_B
#print axioms Bridge2.rlSupp_B
#print axioms Bridge2.hnfInj_B
