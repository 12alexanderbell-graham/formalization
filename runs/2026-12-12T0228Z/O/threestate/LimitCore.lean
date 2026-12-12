import Closure.ThreeStateTC

/-!
# Information degradation for reader B's model (O152 `threestate`, run 2026-12-12T0228Z)

For every offspring weight `π ≥ 0` with `∑ ofReal (π n) = 1` and every admissible `λ`, reader B's
`advE π λ` is antitone (`advE_antitone`). Proof: `σ_ρ → O_ℓ → O_{ℓ+1}` is a Markov chain. The kernel
`Ext π λ ℓ : Obs ℓ → Obs (ℓ+1) → ℝ≥0∞` (by recursion on `ℓ`, matching `Obs (ℓ+1) = List (Obs ℓ)`:
each depth-`ℓ` leaf gets an offspring count and child spins through `K`) has mass one
(`ext_mass`) and `ofReal (lik (ℓ+1) o' s) = ∑' o, ofReal (lik ℓ o s) * Ext o o'` (`lik_ext`). Each
atom's term `marg · tv (post, Unif)` is `(1/3) · ∑ s, (L s - mean L)` with truncated subtraction in
`ℝ≥0∞` (`term_eq`), and this functional is subadditive and positively homogeneous, so the depth-`ℓ+1`
sum is at most the depth-`ℓ` sum (`advE_succ_le`).
-/

open scoped ENNReal
open Filter Topology

namespace ThreeStateLimit

open ReaderB

/- `Obs (ℓ+1)` is `List (Obs ℓ)` and `Obs 0` is `Spin` by definition; making `Obs` locally reducible lets
`rw`/`simp` see these identifications (no effect outside this file). -/
set_option allowUnsafeReducibility true
attribute [local reducible] ReaderB.Obs

/-! ## Sums over lists zipped against a fixed list -/

theorem tsum_zip {α β : Type*} (F : α → β → ℝ≥0∞) :
    ∀ l' : List β, ∑' l : List α,
      (if l.length = l'.length then (List.zipWith F l l').prod else 0) =
        (l'.map fun b => ∑' a, F a b).prod
  | [] => by
      rw [tsum_eq_single []]
      · simp
      · intro l hl
        have : l.length ≠ 0 := fun h => hl (List.length_eq_zero_iff.mp h)
        simp [this]
  | b :: l' => by
      have hsupp : Function.support (fun l : List α =>
          if l.length = (b :: l').length then (List.zipWith F l (b :: l')).prod else 0) ⊆
          Set.range (fun p : α × List α => p.1 :: p.2) := by
        intro l hl
        cases l with
        | nil => exact absurd (by simp) hl
        | cons a l => exact ⟨(a, l), rfl⟩
      have hinj : Function.Injective (fun p : α × List α => p.1 :: p.2) := by
        intro p q h
        simp only [List.cons.injEq] at h
        exact Prod.ext h.1 h.2
      rw [← hinj.tsum_eq hsupp]
      have e : ∀ p : α × List α,
          (if (p.1 :: p.2).length = (b :: l').length then
            (List.zipWith F (p.1 :: p.2) (b :: l')).prod else 0) =
          F p.1 b * (if p.2.length = l'.length then (List.zipWith F p.2 l').prod else 0) := by
        intro p
        simp only [List.length_cons, add_left_inj, List.zipWith_cons_cons, List.prod_cons]
        split_ifs <;> simp
      rw [tsum_congr e, ENNReal.tsum_prod']
      simp_rw [ENNReal.tsum_mul_left, tsum_zip F l', ENNReal.tsum_mul_right]
      simp

theorem tsum_zip_right {α β : Type*} (F : α → β → ℝ≥0∞) (l : List α) :
    ∑' l' : List β,
      (if l.length = l'.length then (List.zipWith F l l').prod else 0) =
        (l.map fun a => ∑' b, F a b).prod := by
  rw [← tsum_zip (fun b a => F a b) l]
  refine tsum_congr fun l' => ?_
  rw [List.zipWith_comm]
  simp only [eq_comm]

theorem zip_prod_mul {α β : Type*} (g : α → ℝ≥0∞) (F : α → β → ℝ≥0∞) :
    ∀ (l : List α) (l' : List β), l.length = l'.length →
      (l.map g).prod * (List.zipWith F l l').prod =
        (List.zipWith (fun a b => g a * F a b) l l').prod
  | [], _, _ => by simp
  | _ :: _, [], h => by simp at h
  | a :: l, b :: l', h => by
      simp only [List.map_cons, List.prod_cons, List.zipWith_cons_cons]
      rw [← zip_prod_mul g F l l' (by simpa using h)]
      ring

/-! ## The extension kernel -/

/-- `Ext π λ ℓ o o'`: the probability that the depth-`ℓ` observation `o` extends to the
depth-`(ℓ+1)` observation `o'` (each depth-`ℓ` leaf of spin `s` gets an offspring count of law `π`
and children spins through `K λ s ·`). -/
noncomputable def Ext (π : ℕ → ℝ) (lam : ℝ) : (ℓ : ℕ) → Obs ℓ → List (Obs ℓ) → ℝ≥0∞
  | 0, s, l => ENNReal.ofReal (π l.length) * (l.map fun c => ENNReal.ofReal (K lam s c)).prod
  | ℓ + 1, o, l =>
      if List.length (α := Obs ℓ) o = l.length then
        (List.zipWith (Ext π lam ℓ) o l).prod
      else 0

theorem Ext_zero (π : ℕ → ℝ) (lam : ℝ) (s : Obs 0) (l : List (Obs 0)) :
    Ext π lam 0 s l = ENNReal.ofReal (π l.length) *
      (l.map fun c => ENNReal.ofReal (K lam s c)).prod := rfl

theorem Ext_succ (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : List (Obs ℓ)) (l : List (List (Obs ℓ))) :
    Ext π lam (ℓ + 1) o l =
      if o.length = l.length then (List.zipWith (Ext π lam ℓ) o l).prod else 0 := rfl

section Model

variable (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) (hπ1 : ∑' n, ENNReal.ofReal (π n) = 1)
  (lam : ℝ) (hl : Admissible lam)

include hπ1 hl in
theorem ext_mass : ∀ (ℓ : ℕ) (o : Obs ℓ), ∑' l : List (Obs ℓ), Ext π lam ℓ o l = 1
  | 0, s => by
      simp_rw [Ext_zero]
      rw [ThreeStateClosure.tsum_list_len (fun c => ENNReal.ofReal (K lam s c))
        (fun n => ENNReal.ofReal (π n))]
      have hK : ∑' c : Obs 0, ENNReal.ofReal (K lam s c) = 1 := by
        rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg (fun c _ => K_nonneg hl _ c)]
        exact (congrArg ENNReal.ofReal (K_row_sum lam s)).trans ENNReal.ofReal_one
      rw [hK]
      simpa using hπ1
  | ℓ + 1, o => by
      change ∑' l : List (List (Obs ℓ)), Ext π lam (ℓ + 1) (show List (Obs ℓ) from o) l = 1
      simp_rw [Ext_succ]
      rw [tsum_zip_right]
      have : ((show List (Obs ℓ) from o).map fun a => ∑' b, Ext π lam ℓ a b) =
          (show List (Obs ℓ) from o).map fun _ => 1 :=
        List.map_congr_left fun a _ => ext_mass ℓ a
      rw [this]
      simp

include hπ hl in
theorem ofReal_Ksum (ℓ : ℕ) (s : Spin) (c : Obs ℓ) :
    ENNReal.ofReal (∑ t, K lam s t * lik π lam ℓ c t) =
      ∑ t, ENNReal.ofReal (K lam s t) * ENNReal.ofReal (lik π lam ℓ c t) := by
  rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    mul_nonneg (K_nonneg hl s t) (ThreeStateClosure.likB_nonneg π hπ lam hl ℓ c t))]
  exact Finset.sum_congr rfl fun t _ => ENNReal.ofReal_mul (K_nonneg hl s t)

include hπ hl in
theorem lik_ext : ∀ (ℓ : ℕ) (o' : List (Obs ℓ)) (s : Spin),
    ENNReal.ofReal (lik π lam (ℓ + 1) o' s) =
      ∑' o : Obs ℓ, ENNReal.ofReal (lik π lam ℓ o s) * Ext π lam ℓ o o'
  | 0, o', s => by
      change _ = ∑' o : Spin, ENNReal.ofReal (if o = s then 1 else 0) * Ext π lam 0 o o'
      rw [tsum_eq_single s (fun o ho => by simp [ho])]
      simp only [↓reduceIte, ENNReal.ofReal_one, one_mul]
      rw [ThreeStateClosure.likB_succ, Ext_zero, ENNReal.ofReal_mul (hπ _),
        ThreeStateClosure.ofReal_list_prod _ _ (fun c _ => Finset.sum_nonneg fun t _ =>
          mul_nonneg (K_nonneg hl s t) (ThreeStateClosure.likB_nonneg π hπ lam hl 0 c t))]
      congr 2
      refine List.map_congr_left fun c _ => ?_
      congr 1
      change ∑ t, K lam s t * (if (c : Spin) = t then 1 else 0) = K lam s c
      simp
  | ℓ + 1, o', s => by
      change _ = ∑' o : List (Obs ℓ), ENNReal.ofReal (lik π lam (ℓ + 1) o s) *
        Ext π lam (ℓ + 1) o o'
      set g : Obs ℓ → ℝ≥0∞ := fun c => ENNReal.ofReal (∑ t, K lam s t * lik π lam ℓ c t) with hg
      have hgnn : ∀ (k : ℕ) (c : Obs k), 0 ≤ ∑ t, K lam s t * lik π lam k c t := fun k c =>
        Finset.sum_nonneg fun t _ =>
          mul_nonneg (K_nonneg hl s t) (ThreeStateClosure.likB_nonneg π hπ lam hl k c t)
      -- left side
      rw [ThreeStateClosure.likB_succ, ENNReal.ofReal_mul (hπ _),
        ThreeStateClosure.ofReal_list_prod _ _ (fun c _ => hgnn _ c)]
      have hL : ∀ c' : List (Obs ℓ),
          ENNReal.ofReal (∑ t, K lam s t * lik π lam (ℓ + 1) c' t) =
            ∑' c : Obs ℓ, g c * Ext π lam ℓ c c' := by
        intro c'
        rw [ofReal_Ksum π hπ lam hl]
        simp_rw [lik_ext ℓ c', ← ENNReal.tsum_mul_left]
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        refine tsum_congr fun c => ?_
        rw [hg]
        simp only
        rw [ofReal_Ksum π hπ lam hl, Finset.sum_mul]
        exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm
      rw [List.map_congr_left fun c' _ => hL c']
      -- right side
      have hR : ∀ o : List (Obs ℓ),
          ENNReal.ofReal (lik π lam (ℓ + 1) o s) * Ext π lam (ℓ + 1) o o' =
            ENNReal.ofReal (π o'.length) *
              (if o.length = o'.length then
                (List.zipWith (fun a b => g a * Ext π lam ℓ a b) o o').prod else 0) := by
        intro o
        rw [ThreeStateClosure.likB_succ, ENNReal.ofReal_mul (hπ _),
          ThreeStateClosure.ofReal_list_prod _ _ (fun c _ => hgnn _ c), Ext_succ]
        split_ifs with h
        · rw [h, mul_assoc, zip_prod_mul _ _ _ _ h]
        · simp
      rw [tsum_congr hR, ENNReal.tsum_mul_left, tsum_zip]

end Model

/-! ## The advantage as a sum of truncated deviations -/

/-- Mean likelihood, `(1/3) ∑ t, L t`, in `ℝ≥0∞`. -/
noncomputable def Mn (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ) : ℝ≥0∞ :=
  ∑ t, ENNReal.ofReal (1 / 3) * ENNReal.ofReal (lik π lam ℓ o t)

/-- Positive part of the deviation from the mean, summed over spins. -/
noncomputable def Gn (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ) : ℝ≥0∞ :=
  ∑ s, (ENNReal.ofReal (lik π lam ℓ o s) - Mn π lam ℓ o)

theorem abs_eq_max (y : ℝ) : |y| = 2 * max y 0 - y := by
  rcases le_total y 0 with h | h
  · rw [abs_of_nonpos h, max_eq_right h]; ring
  · rw [abs_of_nonneg h, max_eq_left h]; ring

theorem real_core (x : Fin 3 → ℝ) (hx : ∀ s, 0 ≤ x s) :
    (∑ s, 1 / 3 * x s) * ((1 / 2) * ∑ s, |(if ∑ t, 1 / 3 * x t = 0 then 1 / 3 else
        1 / 3 * x s / ∑ t, 1 / 3 * x t) - 1 / 3|) =
      1 / 3 * ∑ s, max (x s - ∑ t, 1 / 3 * x t) 0 := by
  set m := ∑ t, 1 / 3 * x t with hmdef
  by_cases hm : m = 0
  · have h0 : ∀ s, x s = 0 := by
      intro s
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => mul_nonneg (by norm_num) (hx t))).mp
        hm s (Finset.mem_univ _)
      simpa using this
    simp [hm, h0]
  · have hpos : 0 < m := lt_of_le_of_ne
      (Finset.sum_nonneg fun t _ => mul_nonneg (by norm_num) (hx t)) (Ne.symm hm)
    have key : ∀ y : ℝ, m * |1 / 3 * y / m - 1 / 3| = (2 * max (y - m) 0 - (y - m)) / 3 := by
      intro y
      rw [← abs_eq_max, ← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos,
        show m * (1 / 3 * y / m - 1 / 3) = (y - m) / 3 by field_simp, abs_div]
      norm_num
    simp only [hm, ↓reduceIte]
    have k0 := key (x 0)
    have k1 := key (x 1)
    have k2 := key (x 2)
    simp only [Fin.sum_univ_three] at hmdef ⊢
    linear_combination (1 / 2) * k0 + (1 / 2) * k1 + (1 / 2) * k2 + (1 / 2) * hmdef

theorem ofReal_max (y : ℝ) : ENNReal.ofReal (max y 0) = ENNReal.ofReal y := by
  rcases le_total y 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

theorem term_eq (π : ℕ → ℝ) (lam : ℝ) (ℓ : ℕ) (o : Obs ℓ)
    (hnn : ∀ s, 0 ≤ lik π lam ℓ o s) :
    ENNReal.ofReal (marg π lam ℓ o * tv (post π lam ℓ o) (fun _ => 1 / 3)) =
      ENNReal.ofReal (1 / 3) * Gn π lam ℓ o := by
  have h := real_core (fun s => lik π lam ℓ o s) hnn
  have e : marg π lam ℓ o * tv (post π lam ℓ o) (fun _ => 1 / 3) =
      1 / 3 * ∑ s, max (lik π lam ℓ o s - ∑ t, 1 / 3 * lik π lam ℓ o t) 0 := by
    rw [← h]; rfl
  have hm0 : 0 ≤ ∑ t, 1 / 3 * lik π lam ℓ o t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (by norm_num) (hnn t)
  rw [e, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_sum_of_nonneg (fun s _ => le_max_right _ _)]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ofReal_max, ENNReal.ofReal_sub _ hm0, Mn,
    ENNReal.ofReal_sum_of_nonneg (fun t _ => mul_nonneg (by norm_num) (hnn t))]
  congr 1
  exact Finset.sum_congr rfl fun t _ => ENNReal.ofReal_mul (by norm_num)

section Model2

variable (π : ℕ → ℝ) (hπ : ∀ n, 0 ≤ π n) (hπ1 : ∑' n, ENNReal.ofReal (π n) = 1)
  (lam : ℝ) (hl : Admissible lam)

include hπ hl in
theorem advE_eq (ℓ : ℕ) : advE π lam ℓ = ENNReal.ofReal (1 / 3) * ∑' o, Gn π lam ℓ o := by
  unfold advE
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun o => term_eq π lam ℓ o (ThreeStateClosure.likB_nonneg π hπ lam hl ℓ o)

include hπ hl in
theorem Mn_ext (ℓ : ℕ) (o' : List (Obs ℓ)) :
    Mn π lam (ℓ + 1) o' = ∑' o, Mn π lam ℓ o * Ext π lam ℓ o o' := by
  unfold Mn
  simp_rw [lik_ext π hπ lam hl ℓ o', ← ENNReal.tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine tsum_congr fun o => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => (mul_assoc _ _ _).symm

theorem tsum_sub_le {ι : Type*} (a b : ι → ℝ≥0∞) :
    ∑' i, a i - ∑' i, b i ≤ ∑' i, (a i - b i) := by
  rw [tsub_le_iff_right, ← ENNReal.tsum_add]
  exact ENNReal.tsum_le_tsum fun i => le_tsub_add

include hπ hl in
theorem Gn_succ_le (ℓ : ℕ) (o' : List (Obs ℓ)) :
    Gn π lam (ℓ + 1) o' ≤ ∑' o, Gn π lam ℓ o * Ext π lam ℓ o o' := by
  unfold Gn
  rw [Mn_ext π hπ lam hl]
  simp_rw [lik_ext π hπ lam hl ℓ o']
  calc ∑ s, (∑' o, ENNReal.ofReal (lik π lam ℓ o s) * Ext π lam ℓ o o' -
          ∑' o, Mn π lam ℓ o * Ext π lam ℓ o o')
      ≤ ∑ s, ∑' o, (ENNReal.ofReal (lik π lam ℓ o s) - Mn π lam ℓ o) * Ext π lam ℓ o o' := by
        refine Finset.sum_le_sum fun s _ => (tsum_sub_le _ _).trans
          (ENNReal.tsum_le_tsum fun o => ?_)
        rw [tsub_le_iff_right, ← add_mul]
        gcongr
        exact le_tsub_add
    _ = ∑' o, (∑ s, (ENNReal.ofReal (lik π lam ℓ o s) - Mn π lam ℓ o)) * Ext π lam ℓ o o' := by
        rw [← Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
        exact tsum_congr fun o => (Finset.sum_mul _ _ _).symm

include hπ hπ1 hl in
theorem advE_succ_le (ℓ : ℕ) : advE π lam (ℓ + 1) ≤ advE π lam ℓ := by
  rw [advE_eq π hπ lam hl, advE_eq π hπ lam hl]
  refine mul_le_mul_of_nonneg_left ?_ (by simp)
  calc ∑' o', Gn π lam (ℓ + 1) o'
      ≤ ∑' o', ∑' o, Gn π lam ℓ o * Ext π lam ℓ o o' :=
        ENNReal.tsum_le_tsum fun o' => Gn_succ_le π hπ lam hl ℓ o'
    _ = ∑' o, Gn π lam ℓ o * ∑' o', Ext π lam ℓ o o' := by
        rw [ENNReal.tsum_comm]
        exact tsum_congr fun o => ENNReal.tsum_mul_left
    _ = ∑' o, Gn π lam ℓ o :=
        tsum_congr fun o => by
          rw [show (∑' o' : Obs (ℓ + 1), Ext π lam ℓ o o') = 1 from ext_mass π hπ1 lam hl ℓ o,
            mul_one]

include hπ hπ1 hl in
/-- Information degradation (Proposition fnd:limit) for reader B's model, any offspring law. -/
theorem advE_antitone : Antitone (advE π lam) :=
  antitone_nat_of_succ_le (advE_succ_le π hπ hπ1 lam hl)

include hπ hπ1 hl in
theorem advE_ne_top (ℓ : ℕ) : advE π lam ℓ ≠ ⊤ :=
  ne_top_of_le_ne_top (by simp) (ThreeStateClosure.advE_le_three π hπ hπ1 lam hl ℓ)

include hπ hπ1 hl in
/-- Reader B's `LimitExists`, any offspring law with total mass one. -/
theorem limitExists_general : (∀ ℓ, advE π lam ℓ ≠ ⊤) ∧ LimitExists (adv π lam) := by
  have hanti : Antitone (adv π lam) := fun m n hmn =>
    ENNReal.toReal_mono (advE_ne_top π hπ hπ1 lam hl m) (advE_antitone π hπ hπ1 lam hl hmn)
  exact ⟨advE_ne_top π hπ hπ1 lam hl, hanti,
    ThreeStateClosure.limit_of_antitone_nonneg hanti fun _ => ENNReal.toReal_nonneg⟩

end Model2

end ThreeStateLimit
