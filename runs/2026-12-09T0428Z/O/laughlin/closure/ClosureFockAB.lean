import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinFock
import Closure.LaughlinFock
import Closure.LaughlinPairSpin

/-! # Target O, Laughlin family: readers B and A against the frozen `OAI.LaughlinFock.thm_fock`
(run 2026-12-09T0428Z).

Frozen statement taken with `type_of%`, never retyped. Main results:
* `B_fock : (type_of% @OAI.LaughlinFock.thm_fock) ↔ (type_of% @ReaderLB.reading_thm_fock)`;
* `B_iff_A : (type_of% @ReaderLB.reading_thm_fock) ↔ (type_of% @ReaderLA.reading_thm_fock)`;
* `A_fock : (type_of% @OAI.LaughlinFock.thm_fock) ↔ (type_of% @ReaderLA.reading_thm_fock)`.

Route. `Closure.LaughlinFock.ham_eq`/`ineq_iff`: the frozen Fock matrix is reader C's `sphereH Q`. Reader B states
`thm:fock` blockwise on antisymmetric tensors with its spin-defined `Hsph Q N` (sum over pairs of the Casimir
eigenspace projector). The dictionary is `psiOf φ a = eps a * φ̃ (image a)` (copied from `ClosureGap.lean`):
every antisymmetric tensor is `psiOf` of its occupation coefficients (`antisymm_eq_psiOf`).
* `ip_psiOf_Hsph`: `⟨psiOf χ, Hsph (psiOf φ)⟩ = N! ⟨χ̃, sphereH φ̃⟩`, by polarization (`polar`) of the
  quadratic-form identity `B_ip_Hsph` + `energy_psiOf` (copied from `ClosureGapAB.lean`/`ClosureGap.lean`,
  which rest on `Closure.LaughlinPairSpin`: B's projector is `∑_p |c_p⟩⟨c_p|`).
* `sphereH_cons`: `sphereH` conserves particle number (annihilators lower the size by one).
* `Hsph_antisymm`: `Hsph` preserves antisymmetry (`Hsph_perm`: permutations of the sites reindex the pairs;
  `pairLift_swap_sites`: `c_p` is antisymmetric, `pc_swap`).
* `Hsph_psiOf` (operator identity): `Hsph Q N (psiOf φ) = psiOf ((sphereH Q φ̃)|_N)`.
* `B_val`: B's block expression on `psiOf φ` is `N!` times the frozen quadratic form on `φ̃`;
  `quad_blocks`: the frozen quadratic form is the sum of its particle-number blocks; hence `B_block_iff`.
* Reader A: `A_HNQ_eq` (A's `HNQ` is B's `Hsph`, from `A_pairProj_eq`), `A_forms` (A's `HFock` forms are sums
  over the blocks of real numbers), `A_block_iff`.
Thresholds: frozen `Qγ : ℤ, 1 ≤ Qγ`; B's `Qγ : ℕ` (B has no `1 ≤ Q`, so the threshold is raised to `≥ 1`);
A's `Qγ : ℕ` with the extra hypothesis `1 ≤ Q`. All three statements are equivalent.

The frozen `LaughlinGap` module cannot be imported together with `LaughlinFock` (both define
`OAI.Laughlin.pairCoefficient`); its `State`, `Antisymmetric`, `pairAmplitude`, `energy` are restated below
character for character (only as internal vocabulary; no frozen statement depends on them), and the lemmas of
`ClosureGap.lean`/`ClosureGapAB.lean` that are needed are copied with those names.
-/

open scoped Matrix ComplexOrder ComplexConjugate Kronecker
open Finset

set_option linter.unusedSimpArgs false

namespace TargetO.LaughlinFockAB

/-! ## Local copies of the frozen `LaughlinGap` vocabulary (that module cannot be imported here) -/

abbrev State (N Q : ℕ) := (Fin N → Fin (Q + 1)) → ℂ

def Antisymmetric {N Q : ℕ} (ψ : State N Q) : Prop :=
  ∀ (i j : Fin N), i ≠ j → ∀ a, ψ (a ∘ Equiv.swap i j) = -ψ a

noncomputable def pairAmplitude {N Q : ℕ} (ψ : State N Q)
    (i j : Fin N) (p : ℕ) (a : Fin N → Fin (Q + 1)) : ℂ :=
  ∑ x : Fin (Q+1), ∑ y : Fin (Q+1),
    (OAI.Laughlin.pairCoefficient Q p x y : ℂ) * ψ (Function.update (Function.update a i x) j y)

noncomputable def energy {N Q : ℕ} (ψ : State N Q) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then
    ∑ p ∈ Finset.range (2*Q-1), ∑ a : Fin N → Fin (Q + 1),
      if a i = 0 ∧ a j = 0 then ‖pairAmplitude ψ i j p a‖ ^ 2 else 0
  else 0

/-! ## Signs of products over ordered pairs -/

theorem prod_pairs_eq_finPairsLT {R : Type*} [CommMonoid R] {n : ℕ} (h : Fin n → Fin n → R) :
    (∏ k : Fin n, ∏ l : Fin n, if k < l then h k l else 1) =
      ∏ x ∈ Equiv.Perm.finPairsLT n, h x.2 x.1 := by
  rw [Finset.prod_comm]
  have : Equiv.Perm.finPairsLT n =
      (univ : Finset (Fin n)).sigma (fun a => univ.filter (· < a)) := by
    ext ⟨a, b⟩; simp [Equiv.Perm.mem_finPairsLT]
  rw [this, Finset.prod_sigma]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Finset.prod_filter]

theorem prod_pairs_perm {R : Type*} [CommRing R] {n : ℕ} (g : Fin n → Fin n → R)
    (hg : ∀ k l, k ≠ l → g l k = -g k l) (σ : Equiv.Perm (Fin n)) :
    (∏ k : Fin n, ∏ l : Fin n, if k < l then g (σ k) (σ l) else 1) =
      ((Equiv.Perm.signAux σ : ℤ) : R) * ∏ k : Fin n, ∏ l : Fin n, if k < l then g k l else 1 := by
  rw [prod_pairs_eq_finPairsLT, prod_pairs_eq_finPairsLT (fun k l => g k l)]
  have hs : ((Equiv.Perm.signAux σ : ℤ) : R) =
      ∏ x ∈ Equiv.Perm.finPairsLT n, (if σ x.1 ≤ σ x.2 then (-1 : R) else 1) := by
    rw [Equiv.Perm.signAux, Units.coe_prod, Int.cast_prod]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have h1 : ∀ x ∈ Equiv.Perm.finPairsLT n, g (σ x.2) (σ x.1) =
      (if σ x.1 ≤ σ x.2 then (-1 : R) else 1) *
        g (Equiv.Perm.signBijAux σ x).2 (Equiv.Perm.signBijAux σ x).1 := by
    rintro ⟨a, b⟩ hab
    rw [Equiv.Perm.mem_finPairsLT] at hab
    have hne : σ a ≠ σ b := fun h => hab.ne (σ.injective h).symm
    unfold Equiv.Perm.signBijAux
    rcases lt_or_gt_of_ne hne with h | h
    · rw [dite_eq_right (not_lt.mpr h.le), ite_eq_left h.le]
      dsimp only
      rw [hg _ _ hne]; ring
    · rw [dite_eq_left h, ite_eq_right (not_le.mpr h)]
      dsimp only
      ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, hs]
  congr 1
  exact Finset.prod_nbij (Equiv.Perm.signBijAux σ) Equiv.Perm.signBijAux_mem
    Equiv.Perm.signBijAux_injOn Equiv.Perm.signBijAux_surj (fun _ _ => rfl)

/-- `±1` comparison sign. -/
def fsgn {M : ℕ} (x y : Fin M) : ℂ := if x < y then 1 else -1

/-- The sign of a configuration: `∏_{k<l} sgn(a l - a k)` (with value `-1` on ties). -/
noncomputable def eps {N M : ℕ} (a : Fin N → Fin M) : ℂ :=
  ∏ k : Fin N, ∏ l : Fin N, if k < l then fsgn (a k) (a l) else 1

theorem fsgn_swap {M : ℕ} {x y : Fin M} (h : x ≠ y) : fsgn y x = -fsgn x y := by
  unfold fsgn
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [ite_eq_right (not_lt.mpr h'.le), ite_eq_left h']
  · rw [ite_eq_left h', ite_eq_right (not_lt.mpr h'.le)]; ring

theorem eps_comp_perm {N M : ℕ} (a : Fin N → Fin M) (ha : Function.Injective a)
    (σ : Equiv.Perm (Fin N)) : eps (a ∘ σ) = ((Equiv.Perm.signAux σ : ℤ) : ℂ) * eps a := by
  unfold eps
  exact prod_pairs_perm (fun k l => fsgn (a k) (a l))
    (fun k l hkl => fsgn_swap (ha.ne hkl)) σ

theorem norm_eps {N M : ℕ} (a : Fin N → Fin M) : ‖eps a‖ = 1 := by
  unfold eps
  rw [norm_prod]
  refine Finset.prod_eq_one fun k _ => ?_
  rw [norm_prod]
  refine Finset.prod_eq_one fun l _ => ?_
  unfold fsgn
  split_ifs <;> simp

theorem eps_sorted {N M : ℕ} (S : Finset (Fin M)) (h : S.card = N) :
    eps (S.orderEmbOfFin h) = 1 := by
  unfold eps
  refine Finset.prod_eq_one fun k _ => Finset.prod_eq_one fun l _ => ?_
  split_ifs with hkl
  · unfold fsgn; rw [ite_eq_left ((S.orderEmbOfFin h).strictMono hkl)]
  · rfl

theorem eps_cons {n M : ℕ} (x : Fin M) (w : Fin n → Fin M) :
    eps (Fin.cons x w : Fin (n + 1) → Fin M) = (∏ l, fsgn x (w l)) * eps w := by
  unfold eps
  simp [Fin.prod_univ_succ, Fin.succ_lt_succ_iff, Fin.succ_pos]

theorem image_cons {n M : ℕ} (x : Fin M) (w : Fin n → Fin M) :
    univ.image (Fin.cons x w : Fin (n + 1) → Fin M) = insert x (univ.image w) := by
  ext t; simp [Fin.exists_fin_succ, eq_comm]

theorem image_comp_perm {N M : ℕ} (a : Fin N → Fin M) (σ : Equiv.Perm (Fin N)) :
    univ.image (a ∘ σ) = univ.image a := by
  ext t; simp only [mem_image, mem_univ, true_and, Function.comp]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨σ i, rfl⟩
  · rintro ⟨i, rfl⟩; exact ⟨σ.symm i, by simp⟩

theorem injective_of_card_image {N M : ℕ} (a : Fin N → Fin M) (h : (univ.image a).card = N) :
    Function.Injective a := by
  have : (univ.image a).card = (univ : Finset (Fin N)).card := by simpa using h
  have h2 := Finset.card_image_iff.mp this
  intro i j hij
  exact h2 (by simp) (by simp) hij

theorem exists_perm_of_inj {N M : ℕ} (a : Fin N → Fin M) (ha : Function.Injective a)
    (hS : (univ.image a).card = N) :
    ∃ σ : Equiv.Perm (Fin N), a = (univ.image a).orderEmbOfFin hS ∘ σ := by
  let f : Fin N → Fin N := fun i =>
    ((univ.image a).orderIsoOfFin hS).symm ⟨a i, mem_image_of_mem a (mem_univ i)⟩
  have hfa : ∀ i, ((univ.image a).orderEmbOfFin hS) (f i) = a i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have hf : Function.Injective f := by
    intro i j h
    have := congrArg ((univ.image a).orderEmbOfFin hS) h
    rw [hfa, hfa] at this
    exact ha this
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  funext i
  simp only [Function.comp, Equiv.ofBijective_apply, hfa]

/-- Extension by zero of a vector on the `N`-particle block to all occupation sets. -/
noncomputable def extF {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) (T : Finset (Fin M)) : ℂ :=
  if h : T.card = N then φ ⟨T, h⟩ else 0

theorem extF_val {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) (S) : extF φ S.1 = φ S := by
  unfold extF; rw [dite_eq_left S.2]

theorem card_of_extF_ne {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) {T}
    (h : extF φ T ≠ 0) : T.card = N := by
  unfold extF at h; split_ifs at h with h'; exacts [h', absurd rfl h]

/-- The antisymmetric tensor of a Fock vector. -/
noncomputable def psiOf {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    State N Q :=
  fun a => eps a * extF φ (univ.image a)

theorem psiOf_perm {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ)
    (a : Fin N → Fin (Q + 1)) (σ : Equiv.Perm (Fin N)) :
    psiOf φ (a ∘ σ) = ((Equiv.Perm.signAux σ : ℤ) : ℂ) * psiOf φ a := by
  unfold psiOf
  rw [image_comp_perm]
  by_cases h : extF φ (univ.image a) = 0
  · rw [h]; ring
  · rw [eps_comp_perm a (injective_of_card_image a (card_of_extF_ne φ h))]; ring

theorem signAux_swap_cast {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    ((Equiv.Perm.signAux (Equiv.swap i j) : ℤ) : ℂ) = -1 := by
  rw [Equiv.Perm.signAux_swap h]; simp

theorem psiOf_antisymm {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    Antisymmetric (psiOf φ) := by
  intro i j hij a
  rw [psiOf_perm, signAux_swap_cast hij]; ring

/-- Every antisymmetric tensor is `psiOf` of its values on sorted configurations. -/
theorem antisymm_perm {N Q : ℕ} (ψ : State N Q) (hψ : Antisymmetric ψ)
    (σ : Equiv.Perm (Fin N)) :
    ∀ a, ψ (a ∘ σ) = ((Equiv.Perm.signAux σ : ℤ) : ℂ) * ψ a := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro a; simp
  | swap_mul f x y hxy ih =>
    intro a
    rw [Equiv.Perm.signAux_mul, Units.val_mul, Int.cast_mul, signAux_swap_cast hxy]
    have : a ∘ ⇑(Equiv.swap x y * f) = (a ∘ ⇑(Equiv.swap x y)) ∘ ⇑f := by
      rw [Equiv.Perm.coe_mul]; rfl
    rw [this, ih, hψ x y hxy]; ring

theorem antisymm_eq_psiOf {N Q : ℕ} (ψ : State N Q)
    (hψ : Antisymmetric ψ) :
    ψ = psiOf (fun S => ψ (S.1.orderEmbOfFin S.2)) := by
  funext a
  unfold psiOf extF
  split_ifs with h
  · obtain ⟨σ, hσ⟩ := exists_perm_of_inj a (injective_of_card_image a h) h
    have e1 : ψ a = ψ (((univ.image a).orderEmbOfFin h) ∘ σ) := congrArg ψ hσ
    have e2 : eps a = eps (((univ.image a).orderEmbOfFin h) ∘ σ) := congrArg eps hσ
    rw [e1, e2, antisymm_perm ψ hψ, eps_comp_perm _ ((univ.image a).orderEmbOfFin h).injective, eps_sorted,
      mul_one]
  · have hni : ¬ Function.Injective a := by
      intro hi; apply h
      rw [Finset.card_image_of_injective _ hi]; simp
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, a i = a j ∧ i ≠ j := by
      by_contra hc; push Not at hc
      exact hni hc
    have hsw : a ∘ ⇑(Equiv.swap i j) = a := by
      funext k
      simp only [Function.comp]
      rcases eq_or_ne k i with rfl | hki
      · simp [hij]
      rcases eq_or_ne k j with rfl | hkj
      · simp [hij]
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
    have := hψ i j hne a
    rw [hsw] at this
    rw [mul_zero]
    linear_combination this / 2


/-! ## Fock side -/

theorem fsign_insert_of_lt {M : ℕ} {x y : Fin M} (h : x < y) (T : Finset (Fin M)) :
    ReaderLC.fsign x (insert y T) = ReaderLC.fsign x T := by
  unfold ReaderLC.fsign; rw [Finset.filter_insert, ite_eq_right (not_lt.mpr h.le)]

theorem cAnn_mulVec {M : ℕ} (x : Fin M) (w : Finset (Fin M) → ℂ) (U : Finset (Fin M)) :
    (ReaderLC.cAnn x *ᵥ w) U = if x ∉ U then ReaderLC.fsign x U * w (insert x U) else 0 := by
  simp only [Matrix.mulVec, dotProduct, ReaderLC.cAnn]
  by_cases hx : x ∉ U
  · rw [ite_eq_left hx]
    rw [Finset.sum_eq_single (insert x U)]
    · rw [ite_eq_left ⟨mem_insert_self _ _, (erase_insert hx).symm⟩, erase_insert hx]
    · intro S _ hS
      rw [ite_eq_right, zero_mul]
      rintro ⟨hxS, rfl⟩; exact hS (insert_erase hxS).symm
    · simp
  · rw [ite_eq_right hx]
    refine Finset.sum_eq_zero fun S _ => ?_
    rw [ite_eq_right, zero_mul]
    rintro ⟨hxS, rfl⟩; exact hx (Finset.notMem_erase x S)

theorem Bop_mulVec {M : ℕ} (v : Fin M → Fin M → ℂ) (w : Finset (Fin M) → ℂ)
    (T : Finset (Fin M)) :
    (ReaderLC.Bop v *ᵥ w) T = ∑ x, ∑ y, if x < y ∧ x ∉ T ∧ y ∉ T then
      star (v x y) * (ReaderLC.fsign x T * ReaderLC.fsign y T * w (insert x (insert y T)))
      else 0 := by
  unfold ReaderLC.Bop
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : x < y
  · rw [ite_eq_left hxy, Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec,
      cAnn_mulVec, cAnn_mulVec, smul_eq_mul]
    by_cases hy : y ∈ T
    · simp [hy]
    · by_cases hx : x ∈ T
      · simp [hx, hy]
      · rw [ite_eq_left hy, ite_eq_left (by simp [hx, hxy.ne]), ite_eq_left ⟨hxy, hx, hy⟩,
          fsign_insert_of_lt hxy]
        ring
  · simp [hxy]

theorem sum_ext {M N : ℕ} {β : Type*} [AddCommMonoid β] (g : Finset (Fin M) → β)
    (hg : ∀ T, T.card ≠ N → g T = 0) :
    ∑ T, g T = ∑ S : {S : Finset (Fin M) // S.card = N}, g S.1 := by
  rw [← Finset.sum_subtype (univ.filter (fun T : Finset (Fin M) => T.card = N)) (by simp) g]
  rw [Finset.sum_filter_of_ne]
  intro T _ h; by_contra h'; exact h (hg T h')

theorem star_dot_self {ι : Type*} [Fintype ι] (w : ι → ℂ) :
    star w ⬝ᵥ w = ((∑ i, Complex.normSq (w i) : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self]
  rfl


/-! ## Counting -/

theorem card_fiber {n M : ℕ} (T : Finset (Fin M)) (hT : T.card = n) :
    (univ.filter (fun b : Fin n → Fin M => univ.image b = T)).card = n.factorial := by
  rw [← Fintype.card_subtype]
  let e : {b : Fin n → Fin M // univ.image b = T} ≃ (Fin n ≃ T) :=
    { toFun := fun b => Equiv.ofBijective
        (fun k => ⟨b.1 k, (Finset.ext_iff.mp b.2 (b.1 k)).mp (mem_image_of_mem b.1 (mem_univ k))⟩) (by
          have hinj : Function.Injective b.1 := injective_of_card_image b.1 (by rw [b.2, hT])
          rw [Fintype.bijective_iff_injective_and_card]
          exact ⟨fun i j h => hinj (congrArg Subtype.val h), by simp [hT]⟩)
      invFun := fun e => ⟨fun k => (e k : Fin M), by
        ext t; simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩; exact (e k).2
        · intro ht; exact ⟨e.symm ⟨t, ht⟩, by simp⟩⟩
      left_inv := fun b => Subtype.ext (funext fun k => rfl)
      right_inv := fun e => Equiv.ext fun k => Subtype.ext rfl }
  rw [Fintype.card_congr e, Fintype.card_equiv (Fintype.equivFinOfCardEq (by simp [hT])).symm]
  simp

theorem sum_image_count {n M : ℕ} (G : Finset (Fin M) → ℝ) (hG : ∀ T, T.card ≠ n → G T = 0) :
    ∑ b : Fin n → Fin M, G (univ.image b) = n.factorial * ∑ T, G T := by
  rw [Finset.sum_comp, Finset.mul_sum]
  rw [Finset.sum_subset (subset_univ _)]
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T.card = n
    · rw [card_fiber T hT, nsmul_eq_mul]
    · rw [hG T hT]; simp
  · intro T _ hT
    rw [Finset.card_eq_zero.mpr, zero_smul]
    exact Finset.filter_eq_empty_iff.mpr (fun b _ hb => hT (mem_image.mpr ⟨b, mem_univ _, hb⟩))

theorem pair_count (m : ℕ) :
    (∑ i : Fin m, ∑ j : Fin m, if i < j then (1 : ℝ) else 0) * 2 = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Fin.sum_univ_succ, Fin.succ_lt_succ_iff, ite_false, Fin.succ_pos,
      ite_true, Fin.not_lt_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    push_cast
    linear_combination ih

/-! ## The pair energy -/

noncomputable abbrev Bv (Q p : ℕ) : Matrix (Finset (Fin (Q + 1))) (Finset (Fin (Q + 1))) ℂ :=
  ReaderLC.Bop (fun i j : Fin (Q + 1) => ((ReaderLC.sphereCoef Q p i.1 j.1 : ℝ) : ℂ))

theorem coef_rel (Q p : ℕ) (x y : Fin (Q + 1)) :
    (OAI.Laughlin.pairCoefficient Q p x y : ℂ) * fsgn x y =
      (((ReaderLC.sphereCoef Q p x.1 y.1 + ReaderLC.sphereCoef Q p y.1 x.1) / Real.sqrt 2 : ℝ) : ℂ) := by
  have hA : ((Q.descFactorial y.val : ℝ) * (Q.descFactorial x.val : ℝ) * (p.factorial : ℝ)) /
        ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) * (y.val.factorial : ℝ) *
          (x.val.factorial : ℝ)) =
      ((Q.descFactorial x.val : ℝ) * (Q.descFactorial y.val : ℝ) * (p.factorial : ℝ)) /
        ((Q : ℝ) * ((2 * Q - 2).descFactorial p : ℝ) * (x.val.factorial : ℝ) *
          (y.val.factorial : ℝ)) := by ring
  unfold fsgn
  rcases lt_trichotomy x y with h | h | h
  · have h' : (x : ℕ) < y := h
    rw [ite_eq_left h]
    unfold OAI.Laughlin.pairCoefficient ReaderLC.sphereCoef
    split_ifs <;> first | (exfalso; omega) | (push_cast; ring)
  · subst h
    unfold OAI.Laughlin.pairCoefficient ReaderLC.sphereCoef
    simp
  · have h' : (y : ℕ) < x := h
    rw [ite_eq_right (not_lt.mpr h.le)]
    unfold OAI.Laughlin.pairCoefficient ReaderLC.sphereCoef
    split_ifs <;> first | (exfalso; omega) | (rw [hA]; push_cast; ring) | (push_cast; ring)

noncomputable def Fz {n M : ℕ} (b : Fin n → Fin M) (z : Fin M) : ℂ := ∏ l, fsgn z (b l)

theorem Fz_eq {n M : ℕ} (b : Fin n → Fin M) (hb : Function.Injective b) {z : Fin M}
    (hz : z ∉ univ.image b) : Fz b z = ReaderLC.fsign z (univ.image b) := by
  unfold Fz
  rw [← Finset.prod_image (f := fun t => fsgn z t) (fun i _ j _ h => hb h)]
  have : ∀ t ∈ univ.image b, fsgn z t = if t < z then -1 else 1 := by
    intro t ht
    have hne : t ≠ z := fun h => hz (h ▸ ht)
    unfold fsgn
    rcases lt_or_gt_of_ne hne with h | h
    · rw [ite_eq_right (not_lt.mpr h.le), ite_eq_left h]
    · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h.le)]
  rw [Finset.prod_congr rfl this, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  rfl

theorem card_insert_insert {M n : ℕ} (φ : {S : Finset (Fin M) // S.card = n + 2} → ℂ)
    {T : Finset (Fin M)} (hT : T.card ≤ n) {x y : Fin M} (h : extF φ (insert x (insert y T)) ≠ 0) :
    x ∉ T ∧ y ∉ T ∧ x ≠ y ∧ T.card = n := by
  have hc := card_of_extF_ne φ h
  have hx : x ∉ insert y T := by
    intro hx; rw [Finset.insert_eq_of_mem hx] at hc
    have := Finset.card_insert_le y T; omega
  have hy : y ∉ T := by
    intro hy
    rw [Finset.insert_eq_of_mem hy] at hc
    have := Finset.card_insert_le x T; omega
  rw [Finset.card_insert_of_notMem hx, Finset.card_insert_of_notMem hy] at hc
  rw [Finset.mem_insert, not_or] at hx
  exact ⟨hx.2, hy, hx.1, by omega⟩

theorem Bop_ext_zero {M n : ℕ} (v : Fin M → Fin M → ℂ)
    (φ : {S : Finset (Fin M) // S.card = n + 2} → ℂ)
    {T : Finset (Fin M)} (hT : T.card ≠ n) : (ReaderLC.Bop v *ᵥ extF φ) T = 0 := by
  rw [Bop_mulVec]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · have : extF φ (insert x (insert y T)) = 0 := by
      by_contra hne
      have hc := card_of_extF_ne φ hne
      rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.1.ne]),
        Finset.card_insert_of_notMem h.2.2] at hc
      omega
    rw [this]; ring
  · rfl

theorem amp_normSq {n Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) (p : ℕ)
    (b : Fin n → Fin (Q + 1)) :
    ‖∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1))‖ ^ 2 =
      2 * Complex.normSq ((Bv Q p *ᵥ extF φ) (univ.image b)) := by
  have hTle : (univ.image b).card ≤ n := by
    calc (univ.image b).card ≤ (univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hpsi : ∀ x y, psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) =
      eps b * (fsgn x y * (Fz b x * Fz b y * extF φ (insert x (insert y (univ.image b))))) := by
    intro x y
    unfold psiOf Fz
    rw [image_cons, image_cons, eps_cons, eps_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  by_cases hb : Function.Injective b
  · set T := univ.image b with hTdef
    set S0 : ℂ := ∑ x, ∑ y, ((ReaderLC.sphereCoef Q p x.1 y.1 : ℝ) : ℂ) *
      (Fz b x * Fz b y * extF φ (insert x (insert y T))) with hS0
    have hHs : ∀ x y : Fin (Q + 1), Fz b y * Fz b x * extF φ (insert y (insert x T)) =
        Fz b x * Fz b y * extF φ (insert x (insert y T)) := by
      intro x y; rw [Finset.insert_comm]; ring
    have e1 : ∑ x, ∑ y, ((ReaderLC.sphereCoef Q p y.1 x.1 : ℝ) : ℂ) *
        (Fz b x * Fz b y * extF φ (insert x (insert y T))) = S0 := by
      rw [Finset.sum_comm, hS0]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hHs]
    have hamp : ∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) =
        eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (S0 + S0)) := by
      simp_rw [hpsi]
      have : ∀ x y : Fin (Q + 1), (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
          (eps b * (fsgn x y * (Fz b x * Fz b y * extF φ (insert x (insert y T))))) =
          eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((ReaderLC.sphereCoef Q p x.1 y.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * extF φ (insert x (insert y T))) +
            ((ReaderLC.sphereCoef Q p y.1 x.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * extF φ (insert x (insert y T))))) := by
        intro x y
        have hc := coef_rel Q p x y
        push_cast at hc ⊢
        linear_combination (eps b * (Fz b x * Fz b y * extF φ (insert x (insert y T)))) * hc
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [e1]
    have hS0B : S0 = (Bv Q p *ᵥ extF φ) T := by
      rw [Bop_mulVec, hS0]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hc
      · rw [Complex.star_def, Complex.conj_ofReal, Fz_eq b hb hc.2.1, Fz_eq b hb hc.2.2]
      · by_cases hxy : x < y
        · have : extF φ (insert x (insert y T)) = 0 := by
            by_contra hne
            obtain ⟨h1, h2, -, -⟩ := card_insert_insert φ hTle hne
            exact hc ⟨hxy, h1, h2⟩
          rw [this]; ring
        · have : ReaderLC.sphereCoef Q p x.1 y.1 = 0 := by
            unfold ReaderLC.sphereCoef; rw [ite_eq_right]; exact fun h => hxy h.1
          rw [this]; simp
    have h2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * (S0 + S0) = ((Real.sqrt 2 : ℝ) : ℂ) * S0 := by
      have : (1 / Real.sqrt 2 : ℝ) * 2 = Real.sqrt 2 := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity),
          Real.mul_self_sqrt (by norm_num)]
      calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (S0 + S0) = ((1 / Real.sqrt 2 * 2 : ℝ) : ℂ) * S0 := by
            push_cast; ring
        _ = ((Real.sqrt 2 : ℝ) : ℂ) * S0 := by rw [this]
    have heps : Complex.normSq (eps b) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_eps]; norm_num
    rw [hamp, h2, ← hS0B, Complex.sq_norm, Complex.normSq_mul, Complex.normSq_mul, heps,
      Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    ring
  · have h0 : ∀ x y, psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) = 0 := by
      intro x y
      unfold psiOf
      have : extF φ (univ.image (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1))) = 0 := by
        by_contra hne
        have := injective_of_card_image _ (card_of_extF_ne φ hne)
        rw [Fin.cons_injective_iff, Fin.cons_injective_iff] at this
        exact hb this.2.2
      rw [this, mul_zero]
    have hB : (Bv Q p *ᵥ extF φ) (univ.image b) = 0 :=
      Bop_ext_zero _ φ (fun h => hb (injective_of_card_image b h))
    simp [h0, hB]

/-! ## Reduction of each pair `(i, j)` to the pair `(0, 1)` -/

theorem exists_perm_pair {n : ℕ} {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∃ π : Equiv.Perm (Fin (n + 2)), π 0 = i ∧ π (Fin.succ 0) = j := by
  have hj' : Equiv.swap 0 i j ≠ 0 := by
    intro h; rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left] at h; exact hij h.symm
  refine ⟨Equiv.swap 0 i * Equiv.swap (Fin.succ 0) (Equiv.swap 0 i j), ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero 0).symm hj'.symm, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]

theorem norm_signAux_cast {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ‖((Equiv.Perm.signAux σ : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.signAux σ) with h | h <;> simp [h]

theorem pair_term {n Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) (p : ℕ)
    {i j : Fin (n + 2)} (hij : i ≠ j) :
    ∑ a : Fin (n + 2) → Fin (Q + 1), (if a i = 0 ∧ a j = 0 then
        ‖pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0) =
      ∑ b : Fin n → Fin (Q + 1), ‖∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1))‖ ^ 2 := by
  obtain ⟨π, hπ0, hπ1⟩ := exists_perm_pair hij
  have hπ1' : π 1 = j := by rw [← Fin.succ_zero_eq_one]; exact hπ1
  have hcomp : ∀ (a : Fin (n + 2) → Fin (Q + 1)) (x y : Fin (Q + 1)),
      Function.update (Function.update a i x) j y ∘ ⇑π =
        Fin.cons x (Fin.cons y (fun k : Fin n => a (π k.succ.succ))) := by
    intro a x y
    funext m
    refine Fin.cases ?_ (fun m => Fin.cases ?_ (fun k => ?_) m) m
    · simp [hπ0, Function.update_of_ne hij]
    · simp [hπ1']
    · have h1 : π k.succ.succ ≠ i := by
        rw [← hπ0]; exact fun h => Fin.succ_ne_zero _ (π.injective h)
      have h2 : π k.succ.succ ≠ j := by
        rw [← hπ1]
        exact fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ (π.injective h))
      simp [Function.update_of_ne h1, Function.update_of_ne h2]
  have hamp : ∀ a, pairAmplitude (psiOf φ) i j p a =
      ((Equiv.Perm.signAux π⁻¹ : ℤ) : ℂ) * ∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y (fun k : Fin n => a (π k.succ.succ))) :
          Fin (n + 2) → Fin (Q + 1)) := by
    intro a
    unfold pairAmplitude
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have : Function.update (Function.update a i x) j y =
        (Function.update (Function.update a i x) j y ∘ ⇑π) ∘ ⇑π⁻¹ := by
      funext m; simp
    rw [this, psiOf_perm, hcomp]; ring
  simp_rw [hamp, norm_mul, norm_signAux_cast, one_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun a k => a (π k.succ.succ))
    (fun b => (Fin.cons 0 (Fin.cons 0 b) : Fin (n + 2) → Fin (Q + 1)) ∘ ⇑π.symm)
    ?_ ?_ ?_ ?_ ?_
  · intros; exact mem_univ _
  · intro b _
    simp only [mem_filter, mem_univ, true_and, Function.comp]
    constructor
    · rw [← hπ0]; simp
    · rw [← hπ1]; simp
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    have key : ∀ m' : Fin (n + 2), (Fin.cons 0 (Fin.cons 0 (fun k : Fin n => a (π k.succ.succ))) :
        Fin (n + 2) → Fin (Q + 1)) m' = a (π m') := by
      intro m'
      refine Fin.cases ?_ (fun m' => Fin.cases ?_ (fun k => ?_) m') m'
      · simp [hπ0, ha.1]
      · simp [hπ1', ha.2]
      · simp
    funext m
    simp only [Function.comp]
    rw [key]; simp
  · intro b _
    funext k
    simp
  · intros; rfl

theorem energy_psiOf {n Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) :
    energy (psiOf φ) = ((n + 2).factorial : ℝ) *
      ∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ extF φ) T) := by
  set X := ∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ extF φ) T) with hX
  have hpair : ∀ i j : Fin (n + 2), i < j →
      (∑ p ∈ range (2 * Q - 1), ∑ a : Fin (n + 2) → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0) =
      2 * (n.factorial : ℝ) * X := by
    intro i j hij
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pair_term φ p hij.ne]
    simp_rw [amp_normSq]
    rw [← Finset.mul_sum, sum_image_count (fun T => Complex.normSq ((Bv Q p *ᵥ extF φ) T))]
    · ring
    · intro T hT; rw [Bop_ext_zero _ φ hT]; simp
  have hite : ∀ i j : Fin (n + 2), (if i < j then (∑ p ∈ range (2 * Q - 1),
      ∑ a : Fin (n + 2) → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0)
        else 0) = 2 * (n.factorial : ℝ) * X * (if i < j then 1 else 0) := by
    intro i j
    split_ifs with h
    · rw [hpair i j h, mul_one]
    · rw [mul_zero]
  unfold energy
  simp_rw [hite, ← Finset.mul_sum]
  have hc := pair_count (n + 2)
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast at hc ⊢
  linear_combination ((n.factorial : ℝ) * X) * hc

/-! ## The distance to the Laughlin line -/

theorem sphereH_herm (Q : ℕ) : (ReaderLC.sphereH Q).IsHermitian := by
  unfold ReaderLC.sphereH Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]


section CopiedAB

open Matrix

/-! ## Reader B's pair projector is OpenAI's `∑_p |c_p⟩⟨c_p|` -/

theorem B_JmPair_conjTranspose (Q : ℕ) :
    (ReaderLB.JmPair Q)ᴴ = TargetO.LaughlinPairSpin.Tp Q := by
  unfold ReaderLB.JmPair TargetO.LaughlinPairSpin.Tp TargetO.LaughlinPairSpin.Jplus
  rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]
  rfl

theorem B_casimirPair_eq (Q : ℕ) : ReaderLB.casimirPair Q = TargetO.LaughlinPairSpin.C2 Q := by
  unfold ReaderLB.casimirPair TargetO.LaughlinPairSpin.C2
  rw [B_JmPair_conjTranspose]
  rfl

theorem B_pairSpace_eq (Q : ℕ) :
    ReaderLB.pairSpace Q = TargetO.LaughlinPairSpin.pairSpinSub Q := by
  unfold ReaderLB.pairSpace TargetO.LaughlinPairSpin.pairSpinSub
  rw [B_casimirPair_eq]

theorem B_pairMat_eq (Q : ℕ) (hQ : 1 ≤ Q) (a b : ReaderLB.Orb Q × ReaderLB.Orb Q) :
    ReaderLB.pairMat Q a b = ∑ p : Fin (2 * Q - 1),
      (OAI.Laughlin.pairCoefficient Q p a.1 a.2 : ℂ) *
        (OAI.Laughlin.pairCoefficient Q p b.1 b.2 : ℂ) := by
  unfold ReaderLB.pairMat ReaderLB.pairProj
  simp only [B_pairSpace_eq]
  rw [TargetO.LaughlinPairSpin.starProjection_pairSpinSub Q hQ, inner_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [inner_smul_right, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right]
  simp only [TargetO.LaughlinPairSpin.pairVecE, TargetO.LaughlinPairSpin.pairVec, map_one, one_mul,
    Complex.conj_ofReal]
  rw [mul_comm]
  rfl


/-! ## Splitting a configuration sum at two sites -/

theorem sum_split_pair {N M : ℕ} {β : Type*} [AddCommMonoid β] {i j : Fin N} (hij : i ≠ j)
    (z : Fin M) (f : (Fin N → Fin M) → β) :
    ∑ x, f x = ∑ a, if a i = z ∧ a j = z then
      ∑ u, ∑ v, f (Function.update (Function.update a i u) j v) else 0 := by
  rw [← Finset.sum_filter]
  simp_rw [← Fintype.sum_prod_type']
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun t => Function.update (Function.update t.1 i t.2.1) j t.2.2)
    (fun x => (Function.update (Function.update x i z) j z, (x i, x j))) ?_ ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro x _
    simp [Function.update_of_ne hij, Function.update_self]
  · rintro ⟨a, u, v⟩ h
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true] at h
    simp only [Function.update_of_ne hij, Function.update_self]
    refine Prod.ext ?_ rfl
    funext k
    simp only [Function.update_apply]
    split_ifs with h1 h2 <;> simp_all
  · intro x _
    funext k
    simp only [Function.update_apply]
    split_ifs with h1 h2 <;> simp_all
  · intro _ _; rfl

/-- `A_p(a)` depends on `a` only away from the sites `i, j`. -/
theorem pairAmplitude_update {N Q : ℕ} (ψ : State N Q) (i j : Fin N) (p : ℕ) (a : Fin N → Fin (Q + 1)) (u v : Fin (Q + 1)) :
    pairAmplitude ψ i j p (Function.update (Function.update a i u) j v) =
      pairAmplitude ψ i j p a := by
  unfold pairAmplitude
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 2
  funext k
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem B_pairLift_eq (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) (i j : Fin N)
    (x : Fin N → Fin (Q + 1)) :
    ReaderLB.pairLift Q N i j ψ x = ∑ p ∈ range (2 * Q - 1),
      (OAI.Laughlin.pairCoefficient Q p (x i) (x j) : ℂ) * pairAmplitude ψ i j p x := by
  unfold ReaderLB.pairLift pairAmplitude
  simp_rw [B_pairMat_eq Q hQ, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem B_ip_pairLift (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    ReaderLB.ip ψ (ReaderLB.pairLift Q N i j ψ) =
      ((∑ p ∈ range (2 * Q - 1), ∑ a : Fin N → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖pairAmplitude ψ i j p a‖ ^ 2 else 0 : ℝ) : ℂ) := by
  unfold ReaderLB.ip
  simp_rw [B_pairLift_eq Q N hQ ψ i j, Finset.mul_sum]
  rw [Finset.sum_comm]
  push_cast
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_split_pair hij 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · simp only [pairAmplitude_update ψ i j]
    rw [Complex.ofReal_pow, ← Complex.conj_mul']
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold pairAmplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Function.update_of_ne hij, Function.update_self]
    ring
  · rfl

theorem B_ip_Hsph_eq_sum (Q N : ℕ) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ReaderLB.ip ψ (ReaderLB.pairLift Q N i j ψ) := by
  unfold ReaderLB.ip ReaderLB.Hsph
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem B_ip_Hsph (Q N : ℕ) (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ) = (energy ψ : ℂ) := by
  rw [B_ip_Hsph_eq_sum]
  unfold energy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [B_ip_pairLift Q N hQ ψ (ne_of_lt (Finset.mem_Ioi.mp hj))]


/-! ## Reader B's Laughlin vector is OpenAI's -/

theorem B_antisymm_iff {N Q : ℕ} (ψ : State N Q) :
    ReaderLB.IsAntisymm ψ ↔ Antisymmetric ψ := by
  constructor
  · intro h i j hij a
    rw [h, Equiv.Perm.sign_swap hij]; simp
  · intro hψ σ
    induction σ using Equiv.Perm.swap_induction_on with
    | one => intro a; simp
    | swap_mul f x y hxy ih =>
      intro a
      rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
      have : a ∘ ⇑(Equiv.swap x y * f) = (a ∘ ⇑(Equiv.swap x y)) ∘ ⇑f := by
        rw [Equiv.Perm.coe_mul]; rfl
      rw [this, ih, hψ x y hxy]; push_cast; ring

section ReaderA

variable {Q N : ℕ}

/-- The two-site slice of an `N`-particle tensor at sites `i, j`, the other sites frozen as in `x`. -/
def sl (i j : Fin N) (x : Fin N → Fin (Q + 1)) (v : (Fin N → Fin (Q + 1)) → ℂ) :
    TargetO.LaughlinPairSpin.Idx Q → ℂ :=
  fun uw => v (Function.update (Function.update x i uw.1) j uw.2)

theorem site_mulVec (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) (i : Fin N)
    (v : (Fin N → Fin (Q + 1)) → ℂ) (x : Fin N → Fin (Q + 1)) :
    (ReaderLA.site A i *ᵥ v) x = ∑ t, A (x i) t * v (Function.update x i t) := by
  have h : ∀ t, A (x i) t * v (Function.update x i t) =
      ∑ y, if y = Function.update x i t then A (x i) (y i) * v y else 0 := by
    intro t; rw [Finset.sum_ite_eq']; simp
  simp_rw [h]
  rw [Finset.sum_comm]
  simp only [mulVec, dotProduct, ReaderLA.site]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with hy
  · rw [Finset.sum_eq_single (y i)]
    · split_ifs with h'
      · rfl
      · refine absurd ?_ h'
        funext k
        by_cases hk : k = i
        · subst hk; simp
        · simp [Function.update_of_ne hk, hy k hk]
    · intro t _ ht
      split_ifs with h
      · exact absurd (by rw [h]; simp) ht
      · rfl
    · simp
  · rw [zero_mul]
    refine (Finset.sum_eq_zero fun t _ => ?_).symm
    split_ifs with h
    · subst h
      exact absurd (fun k hk => by simp [Function.update_of_ne hk]) hy
    · rfl

/-- `M` (on `N` sites) acts on every `(i,j)`-slice as `M'` (on two sites). -/
def Intw (i j : Fin N) (M : Matrix (Fin N → Fin (Q + 1)) (Fin N → Fin (Q + 1)) ℂ)
    (M' : Matrix (TargetO.LaughlinPairSpin.Idx Q) (TargetO.LaughlinPairSpin.Idx Q) ℂ) : Prop :=
  ∀ x v, sl i j x (M *ᵥ v) = M' *ᵥ sl i j x v

theorem Intw.add {i j : Fin N} {M K M' K'} (h1 : Intw (Q := Q) i j M M') (h2 : Intw i j K K') :
    Intw i j (M + K) (M' + K') := by
  intro x v
  rw [add_mulVec, add_mulVec, ← h1, ← h2]; rfl

theorem Intw.mul {i j : Fin N} {M K M' K'} (h1 : Intw (Q := Q) i j M M') (h2 : Intw i j K K') :
    Intw i j (M * K) (M' * K') := by
  intro x v
  rw [← mulVec_mulVec, ← mulVec_mulVec, h1, h2]

theorem Intw.smul {i j : Fin N} {M M'} (c : ℂ) (h1 : Intw (Q := Q) i j M M') :
    Intw i j (c • M) (c • M') := by
  intro x v
  rw [smul_mulVec, smul_mulVec, ← h1]; rfl

theorem Intw.site_i {i j : Fin N} (hij : i ≠ j) (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) :
    Intw i j (ReaderLA.site A i) (A ⊗ₖ (1 : Matrix _ _ ℂ)) := by
  intro x v
  funext ⟨u, w⟩
  rw [TargetO.LaughlinPairSpin.kron_one_mulVec]
  show (ReaderLA.site A i *ᵥ v) (Function.update (Function.update x i u) j w) = _
  rw [site_mulVec]
  simp only [sl, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_of_ne hij, Function.update_self, Function.update_comm hij,
    Function.update_idem, Function.update_comm hij]

theorem Intw.site_j {i j : Fin N} (A : Matrix (Fin (Q + 1)) (Fin (Q + 1)) ℂ) :
    Intw i j (ReaderLA.site A j) ((1 : Matrix _ _ ℂ) ⊗ₖ A) := by
  intro x v
  funext ⟨u, w⟩
  rw [TargetO.LaughlinPairSpin.one_kron_mulVec]
  show (ReaderLA.site A j *ᵥ v) (Function.update (Function.update x i u) j w) = _
  rw [site_mulVec]
  simp only [sl, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Function.update_self, Function.update_idem]

theorem pairCasimir_intw {i j : Fin N} (hij : i ≠ j) :
    Intw i j (ReaderLA.pairCasimir (Q := Q) i j) (TargetO.LaughlinPairSpin.C2 Q) := by
  have hz := (Intw.site_i hij (ReaderLA.Jz Q)).add (Intw.site_j (i := i) (ReaderLA.Jz Q))
  have hp := (Intw.site_i hij (ReaderLA.Jplus Q)).add (Intw.site_j (i := i) (ReaderLA.Jplus Q))
  have hm := (Intw.site_i hij (ReaderLA.Jminus Q)).add (Intw.site_j (i := i) (ReaderLA.Jminus Q))
  exact (hz.mul hz).add (((hp.mul hm).add (hm.mul hp)).smul (1 / 2 : ℂ))

theorem mem_pairSpinSubA {i j : Fin N} (hij : i ≠ j) (v : ReaderLA.TensorSp Q N) :
    v ∈ ReaderLA.pairSpinSub (Q := Q) i j ↔
      ∀ x, TargetO.LaughlinPairSpin.C2 Q *ᵥ sl i j x (WithLp.ofLp v) =
        (((Q : ℂ) - 1) * Q) • sl i j x (WithLp.ofLp v) := by
  rw [ReaderLA.pairSpinSub, Module.End.mem_eigenspace_iff]
  have e : ∀ w : ReaderLA.TensorSp Q N, WithLp.ofLp (Matrix.toEuclideanLin
      (ReaderLA.pairCasimir (Q := Q) i j) w) = ReaderLA.pairCasimir (Q := Q) i j *ᵥ WithLp.ofLp w := by
    intro w; rw [Matrix.ofLp_toLpLin]; rfl
  constructor
  · intro h x
    rw [← pairCasimir_intw hij]
    have := congrArg WithLp.ofLp h
    rw [e, WithLp.ofLp_smul] at this
    rw [this]; rfl
  · intro h
    apply WithLp.ofLp_injective 2
    rw [e, WithLp.ofLp_smul]
    funext y
    have hy := congrFun (h y) (y i, y j)
    rw [← pairCasimir_intw hij] at hy
    simpa [sl] using hy

/-- An eigenvector of the two-site Casimir (eigenvalue `(Q-1)Q`) is `∑_p ⟨c_p, s⟩ c_p`. -/
theorem slice_expand (hQ : 1 ≤ Q) (s : TargetO.LaughlinPairSpin.Idx Q → ℂ)
    (hs : TargetO.LaughlinPairSpin.C2 Q *ᵥ s = (((Q : ℂ) - 1) * Q) • s) (u w : Fin (Q + 1)) :
    s (u, w) = ∑ p : Fin (2 * Q - 1),
      (∑ u' : Fin (Q + 1), ∑ w' : Fin (Q + 1),
        (OAI.Laughlin.pairCoefficient Q p u' w' : ℂ) * s (u', w')) *
        (OAI.Laughlin.pairCoefficient Q p u w : ℂ) := by
  have hmem : WithLp.toLp 2 s ∈ TargetO.LaughlinPairSpin.pairSpinSub Q := by
    rw [TargetO.LaughlinPairSpin.pairSpinSub, Module.End.mem_eigenspace_iff]
    show Matrix.toLpLin 2 2 (TargetO.LaughlinPairSpin.C2 Q) (WithLp.toLp 2 s) = _
    rw [Matrix.toLpLin_toLp, Matrix.toLin'_apply, hs, WithLp.toLp_smul]
  have h := TargetO.LaughlinPairSpin.starProjection_pairSpinSub Q hQ (WithLp.toLp 2 s)
  rw [Submodule.starProjection_eq_self_iff.mpr hmem] at h
  have h2 := congrArg (fun z : EuclideanSpace ℂ (TargetO.LaughlinPairSpin.Idx Q) => z (u, w)) h
  simp only at h2
  rw [h2, WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  · rw [PiLp.inner_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun w' _ => ?_
    simp [TargetO.LaughlinPairSpin.pairVecE, TargetO.LaughlinPairSpin.pairVec]
    rw [mul_comm]
    rfl

theorem B_ip_pairLift_bilin (hQ : 1 ≤ Q) (φ χ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    ReaderLB.ip φ (ReaderLB.pairLift Q N i j χ) =
      ∑ p ∈ range (2 * Q - 1), ∑ a : Fin N → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then
          conj (pairAmplitude φ i j p a) * pairAmplitude χ i j p a
        else 0 := by
  unfold ReaderLB.ip
  simp_rw [B_pairLift_eq Q N hQ χ i j, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [sum_split_pair hij 0]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with ha
  · simp only [pairAmplitude_update χ i j]
    simp only [← mul_assoc, ← Finset.sum_mul]
    congr 1
    unfold pairAmplitude
    simp only [map_sum, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    simp only [Function.update_of_ne hij, Function.update_self]
    ring
  · rfl

theorem B_pairLift_symm (hQ : 1 ≤ Q) (φ χ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j) :
    conj (ReaderLB.ip φ (ReaderLB.pairLift Q N i j χ)) = ReaderLB.ip χ (ReaderLB.pairLift Q N i j φ) := by
  rw [B_ip_pairLift_bilin hQ _ _ hij, B_ip_pairLift_bilin hQ _ _ hij, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [map_mul, Complex.conj_conj, mul_comm]
  · simp

theorem inner_eq_ip (a b : ReaderLA.TensorSp Q N) :
    inner ℂ a b = ReaderLB.ip (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [PiLp.inner_apply]
  unfold ReaderLB.ip
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [mul_comm]

theorem ip_conj (a b : ReaderLB.Tens Q N) : ReaderLB.ip a b = conj (ReaderLB.ip b a) := by
  unfold ReaderLB.ip
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [map_mul, Complex.conj_conj, mul_comm]

/-- Vectors of pair spin `Q - 1` at sites `i, j` are fixed by B's explicit pair operator. -/
theorem pairLift_fix (hQ : 1 ≤ Q) {i j : Fin N} (hij : i ≠ j) (v : ReaderLA.TensorSp Q N)
    (hv : v ∈ ReaderLA.pairSpinSub (Q := Q) i j) :
    ReaderLB.pairLift Q N i j (WithLp.ofLp v) = WithLp.ofLp v := by
  rw [mem_pairSpinSubA hij] at hv
  funext y
  rw [B_pairLift_eq Q N hQ, ← Fin.sum_univ_eq_sum_range
    (fun p => (OAI.Laughlin.pairCoefficient Q p (y i) (y j) : ℂ) *
      pairAmplitude (WithLp.ofLp v) i j p y)]
  have h := slice_expand hQ _ (hv y) (y i) (y j)
  simp only [sl, Function.update_eq_self] at h
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_comm]
  rfl

theorem A_pairProj_eq (hQ : 1 ≤ Q) {i j : Fin N} (hij : i ≠ j) (ψ : ReaderLA.TensorSp Q N) :
    ReaderLA.pairProj (Q := Q) i j ψ =
      WithLp.toLp 2 (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)) := by
  unfold ReaderLA.pairProj
  rw [ContinuousLinearMap.coe_coe]
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [mem_pairSpinSubA hij]
    intro x
    have hs : sl i j x (WithLp.ofLp (WithLp.toLp 2 (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)))) =
        ∑ p ∈ range (2 * Q - 1), pairAmplitude (WithLp.ofLp ψ) i j p x •
          TargetO.LaughlinPairSpin.pairVec Q p := by
      funext ⟨u, w⟩
      simp only [sl, B_pairLift_eq Q N hQ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        pairAmplitude_update, Function.update_of_ne hij, Function.update_self]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_comm]
      rfl
    rw [hs, mulVec_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [mulVec_smul, TargetO.LaughlinPairSpin.C2_mulVec_pairVec, smul_comm]
  · intro w hw
    rw [inner_sub_left, inner_eq_ip, inner_eq_ip]
    have e1 : ReaderLB.ip (WithLp.ofLp ψ) (WithLp.ofLp w) =
        ReaderLB.ip (WithLp.ofLp ψ) (ReaderLB.pairLift Q N i j (WithLp.ofLp w)) := by
      rw [pairLift_fix hQ hij w hw]
    rw [e1, ip_conj (ReaderLB.pairLift Q N i j (WithLp.ofLp ψ)), ← B_pairLift_symm hQ _ _ hij,
      sub_self]

theorem A_ip_HNQ (hQ : 1 ≤ Q) (ψ : ReaderLA.TensorSp Q N) :
    inner ℂ ψ (ReaderLA.HNQ Q N ψ) = (energy (WithLp.ofLp ψ) : ℂ) := by
  rw [← B_ip_Hsph Q N hQ, B_ip_Hsph_eq_sum, ReaderLA.HNQ, LinearMap.sum_apply, inner_sum]
  have h1 : ∀ p ∈ ReaderLA.pairs N, inner ℂ ψ (ReaderLA.pairProj (Q := Q) p.1 p.2 ψ) =
      ReaderLB.ip (WithLp.ofLp ψ) (ReaderLB.pairLift Q N p.1 p.2 (WithLp.ofLp ψ)) := by
    intro p hp
    have hp' : p.1 < p.2 := by simpa [ReaderLA.pairs] using hp
    rw [A_pairProj_eq hQ (ne_of_lt hp'), inner_eq_ip]
  rw [Finset.sum_congr rfl h1, ReaderLA.pairs, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf]


end ReaderA

end CopiedAB

/-! ## New: linearity, polarization, the operator identity -/

section New

open Matrix

theorem sum_image_countC {n M : ℕ} (G : Finset (Fin M) → ℂ) (hG : ∀ T, T.card ≠ n → G T = 0) :
    ∑ b : Fin n → Fin M, G (univ.image b) = n.factorial * ∑ T, G T := by
  rw [Finset.sum_comp, Finset.mul_sum]
  rw [Finset.sum_subset (subset_univ _)]
  · refine Finset.sum_congr rfl fun T _ => ?_
    by_cases hT : T.card = n
    · rw [card_fiber T hT, nsmul_eq_mul]
    · rw [hG T hT]; simp
  · intro T _ hT
    rw [Finset.card_eq_zero.mpr, zero_smul]
    exact Finset.filter_eq_empty_iff.mpr (fun b _ hb => hT (mem_image.mpr ⟨b, mem_univ _, hb⟩))

theorem extF_add {M N : ℕ} (φ χ : {S : Finset (Fin M) // S.card = N} → ℂ) :
    extF (φ + χ) = extF φ + extF χ := by
  funext T; simp only [extF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem extF_sub {M N : ℕ} (φ χ : {S : Finset (Fin M) // S.card = N} → ℂ) :
    extF (φ - χ) = extF φ - extF χ := by
  funext T; simp only [extF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem extF_smul {M N : ℕ} (c : ℂ) (φ : {S : Finset (Fin M) // S.card = N} → ℂ) :
    extF (c • φ) = c • extF φ := by
  funext T; simp only [extF, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp

variable {Q : ℕ}

theorem psiOf_add {N : ℕ} (φ χ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    psiOf (φ + χ) = psiOf φ + psiOf χ := by
  funext a; simp only [psiOf, extF_add, Pi.add_apply]; ring

theorem psiOf_sub {N : ℕ} (φ χ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    psiOf (φ - χ) = psiOf φ - psiOf χ := by
  funext a; simp only [psiOf, extF_sub, Pi.sub_apply]; ring

theorem psiOf_smul {N : ℕ} (c : ℂ) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    psiOf (c • φ) = c • psiOf φ := by
  funext a; simp only [psiOf, extF_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem pairLift_add (N : ℕ) (i j : Fin N) (ψ χ : ReaderLB.Tens Q N) :
    ReaderLB.pairLift Q N i j (ψ + χ) = ReaderLB.pairLift Q N i j ψ + ReaderLB.pairLift Q N i j χ := by
  funext x; simp only [ReaderLB.pairLift, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairLift_smul (N : ℕ) (i j : Fin N) (c : ℂ) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.pairLift Q N i j (c • ψ) = c • ReaderLB.pairLift Q N i j ψ := by
  funext x; simp only [ReaderLB.pairLift, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => by ring

theorem Hsph_add (N : ℕ) (ψ χ : ReaderLB.Tens Q N) :
    ReaderLB.Hsph Q N (ψ + χ) = ReaderLB.Hsph Q N ψ + ReaderLB.Hsph Q N χ := by
  funext x; simp only [ReaderLB.Hsph, pairLift_add, Pi.add_apply, Finset.sum_add_distrib]

theorem Hsph_smul (N : ℕ) (c : ℂ) (ψ : ReaderLB.Tens Q N) :
    ReaderLB.Hsph Q N (c • ψ) = c • ReaderLB.Hsph Q N ψ := by
  funext x; simp only [ReaderLB.Hsph, pairLift_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem ip_add_left {N : ℕ} (a b c : ReaderLB.Tens Q N) :
    ReaderLB.ip (a + b) c = ReaderLB.ip a c + ReaderLB.ip b c := by
  unfold ReaderLB.ip; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [add_mul]

theorem ip_add_right {N : ℕ} (a b c : ReaderLB.Tens Q N) :
    ReaderLB.ip a (b + c) = ReaderLB.ip a b + ReaderLB.ip a c := by
  unfold ReaderLB.ip; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_add]

theorem ip_sub_left {N : ℕ} (a b c : ReaderLB.Tens Q N) :
    ReaderLB.ip (a - b) c = ReaderLB.ip a c - ReaderLB.ip b c := by
  unfold ReaderLB.ip; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [sub_mul]

theorem ip_sub_right {N : ℕ} (a b c : ReaderLB.Tens Q N) :
    ReaderLB.ip a (b - c) = ReaderLB.ip a b - ReaderLB.ip a c := by
  unfold ReaderLB.ip; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_sub]

theorem ip_smul_left {N : ℕ} (c : ℂ) (a b : ReaderLB.Tens Q N) :
    ReaderLB.ip (c • a) b = conj c * ReaderLB.ip a b := by
  unfold ReaderLB.ip; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

theorem ip_smul_right {N : ℕ} (c : ℂ) (a b : ReaderLB.Tens Q N) :
    ReaderLB.ip a (c • b) = c * ReaderLB.ip a b := by
  unfold ReaderLB.ip; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem ip_self {N : ℕ} (e : ReaderLB.Tens Q N) :
    ReaderLB.ip e e = ((∑ x, Complex.normSq (e x) : ℝ) : ℂ) := by
  unfold ReaderLB.ip; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.normSq_eq_conj_mul_self]

theorem ip_self_eq_zero {N : ℕ} (e : ReaderLB.Tens Q N) (h : ReaderLB.ip e e = 0) : e = 0 := by
  rw [ip_self, Complex.ofReal_eq_zero] at h
  funext x
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (e x))).1 h x (mem_univ _)
  exact Complex.normSq_eq_zero.1 this

/-- Polarization: a sesquilinear form vanishing on the diagonal vanishes. -/
theorem polar {V : Type*} [AddCommGroup V] [Module ℂ V] (D : V → V → ℂ)
    (hl : ∀ x y z, D (x + y) z = D x z + D y z) (hr : ∀ x y z, D x (y + z) = D x y + D x z)
    (hsl : ∀ (c : ℂ) x y, D (c • x) y = conj c * D x y) (hsr : ∀ (c : ℂ) x y, D x (c • y) = c * D x y)
    (h0 : ∀ x, D x x = 0) (x y : V) : D x y = 0 := by
  have h1 := h0 (x + y)
  have h2 := h0 (x + Complex.I • y)
  simp only [hl, hr, hsl, hsr, h0, Complex.conj_I] at h1 h2
  linear_combination (h1 - Complex.I * h2) / 2 + ((D x y - D y x) / 2) * Complex.I_sq

theorem quad_sphereH (v : Finset (Fin (Q + 1)) → ℂ) :
    star v ⬝ᵥ (ReaderLC.sphereH Q *ᵥ v) =
      ((∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T) : ℝ) : ℂ) := by
  rw [← Fin.sum_univ_eq_sum_range (fun p => ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T))]
  unfold ReaderLC.sphereH
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dot_self]

theorem ip_psiOf_psiOf {N : ℕ} (χ φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    ReaderLB.ip (psiOf χ) (psiOf φ) = (N.factorial : ℂ) * (star (extF χ) ⬝ᵥ extF φ) := by
  unfold ReaderLB.ip psiOf
  have h1 : ∀ a : Fin N → Fin (Q + 1), conj (eps a * extF χ (univ.image a)) *
      (eps a * extF φ (univ.image a)) = conj (extF χ (univ.image a)) * extF φ (univ.image a) := by
    intro a
    have he : conj (eps a) * eps a = 1 := by rw [Complex.conj_mul', norm_eps]; norm_num
    rw [map_mul]; linear_combination (conj (extF χ (univ.image a)) * extF φ (univ.image a)) * he
  simp_rw [h1]
  rw [sum_image_countC (fun T => conj (extF χ T) * extF φ T)]
  · simp [dotProduct]
  · intro T hT; simp [extF, hT]

/-- The bilinear form of B's `Hsph` on antisymmetric tensors is `N!` times reader C's (= the frozen)
Fock matrix, by polarization of `B_ip_Hsph` and `energy_psiOf`. -/
theorem ip_psiOf_Hsph (hQ : 1 ≤ Q) {n : ℕ} (χ φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) :
    ReaderLB.ip (psiOf χ) (ReaderLB.Hsph Q (n + 2) (psiOf φ)) =
      ((n + 2).factorial : ℂ) * (star (extF χ) ⬝ᵥ (ReaderLC.sphereH Q *ᵥ extF φ)) := by
  have := polar (V := {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ)
    (fun χ φ => ReaderLB.ip (psiOf χ) (ReaderLB.Hsph Q (n + 2) (psiOf φ)) -
      ((n + 2).factorial : ℂ) * (star (extF χ) ⬝ᵥ (ReaderLC.sphereH Q *ᵥ extF φ))) ?_ ?_ ?_ ?_ ?_ χ φ
  · exact sub_eq_zero.mp this
  · intro x y z
    simp only [psiOf_add, extF_add, ip_add_left, star_add, add_dotProduct]; ring
  · intro x y z
    simp only [psiOf_add, Hsph_add, extF_add, ip_add_right, mulVec_add, dotProduct_add]; ring
  · intro c x y
    simp only [psiOf_smul, extF_smul, ip_smul_left, star_smul, smul_dotProduct, smul_eq_mul,
      Complex.star_def]; ring
  · intro c x y
    simp only [psiOf_smul, Hsph_smul, extF_smul, ip_smul_right, mulVec_smul, dotProduct_smul,
      smul_eq_mul]; ring
  · intro x
    rw [B_ip_Hsph Q _ hQ, energy_psiOf, quad_sphereH]; push_cast; ring

end New

/-! ## Particle-number conservation of reader C's (= the frozen) Fock matrix -/

section Cons

open Matrix

/-- `A` only connects occupation sets of equal size. -/
def Cons {M : ℕ} (A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ) : Prop :=
  ∀ S T, A S T ≠ 0 → S.card = T.card

theorem cAnn_card {M : ℕ} (j : Fin M) {U V : Finset (Fin M)} (h : ReaderLC.cAnn j U V ≠ 0) :
    U.card + 1 = V.card := by
  unfold ReaderLC.cAnn at h
  split_ifs at h with h'
  · obtain ⟨hj, rfl⟩ := h'; exact Finset.card_erase_add_one hj
  · exact absurd rfl h

theorem Bop_card {M : ℕ} (v : Fin M → Fin M → ℂ) (U V : Finset (Fin M)) (h : ReaderLC.Bop v U V ≠ 0) :
    U.card + 2 = V.card := by
  unfold ReaderLC.Bop at h
  rw [Matrix.sum_apply] at h
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.sum_apply] at hi
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  split_ifs at hj
  · rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply] at hj
    obtain ⟨W, -, hW⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hj)
    have h1 := cAnn_card j (left_ne_zero_of_mul hW)
    have h2 := cAnn_card i (right_ne_zero_of_mul hW)
    omega
  · exact absurd (Matrix.zero_apply U V) hj

theorem sphereH_cons (Q : ℕ) : Cons (ReaderLC.sphereH Q) := by
  intro S T h
  unfold ReaderLC.sphereH at h
  rw [Matrix.sum_apply] at h
  obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Matrix.mul_apply] at hp
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero hp
  rw [Matrix.conjTranspose_apply] at hU
  have h1 := Bop_card _ U S (star_ne_zero.1 (left_ne_zero_of_mul hU))
  have h2 := Bop_card _ U T (right_ne_zero_of_mul hU)
  omega

theorem Cons.mul {M : ℕ} {A B : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} (hA : Cons A) (hB : Cons B) :
    Cons (A * B) := by
  intro S T h
  rw [Matrix.mul_apply] at h
  obtain ⟨U, -, hU⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hA S U (left_ne_zero_of_mul hU)).trans (hB U T (right_ne_zero_of_mul hU))

theorem Cons.sub {M : ℕ} {A B : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} (hA : Cons A) (hB : Cons B) :
    Cons (A - B) := by
  intro S T h
  by_cases hA0 : A S T = 0
  · rw [Matrix.sub_apply, hA0, zero_sub, neg_ne_zero] at h; exact hB S T h
  · exact hA S T hA0

theorem Cons.smul {M : ℕ} {A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} (hA : Cons A) (c : ℂ) :
    Cons (c • A) := by
  intro S T h
  rw [Matrix.smul_apply, smul_eq_mul] at h
  exact hA S T (right_ne_zero_of_mul h)

theorem extF_of_card {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) {T : Finset (Fin M)}
    (h : T.card = N) : extF φ T = φ ⟨T, h⟩ := by
  unfold extF; simp [h]

theorem extF_of_not {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) {T : Finset (Fin M)}
    (h : T.card ≠ N) : extF φ T = 0 := by
  unfold extF; simp [h]

/-- A number-conserving matrix maps the `N`-particle block into itself. -/
theorem mulVec_supp {M N : ℕ} {A : Matrix (Finset (Fin M)) (Finset (Fin M)) ℂ} (hA : Cons A)
    (φ : {S : Finset (Fin M) // S.card = N} → ℂ) :
    extF (fun S : {S : Finset (Fin M) // S.card = N} => (A *ᵥ extF φ) S.1) = A *ᵥ extF φ := by
  funext T
  by_cases h : T.card = N
  · rw [extF_of_card _ h]
  · rw [extF_of_not _ h]
    symm
    simp only [mulVec, dotProduct]
    refine Finset.sum_eq_zero fun U _ => ?_
    by_cases hU : U.card = N
    · have : A T U = 0 := by
        by_contra h'; exact h ((hA T U h').trans hU)
      rw [this, zero_mul]
    · rw [extF_of_not _ hU, mul_zero]

/-- The `N`-th block of a Fock vector. -/
def blk {M : ℕ} (N : ℕ) (v : Finset (Fin M) → ℂ) : Finset (Fin M) → ℂ :=
  fun T => if T.card = N then v T else 0

theorem blk_eq {M N : ℕ} (v : Finset (Fin M) → ℂ) :
    blk N v = extF (fun S : {S : Finset (Fin M) // S.card = N} => v S.1) := by
  funext T; unfold blk extF; split_ifs <;> rfl

theorem quad_blocks {Q : ℕ} (A : Matrix (Finset (Fin (Q + 1))) (Finset (Fin (Q + 1))) ℂ) (hA : Cons A)
    (v : Finset (Fin (Q + 1)) → ℂ) :
    star v ⬝ᵥ (A *ᵥ v) = ∑ N ∈ range (Q + 2), star (blk N v) ⬝ᵥ (A *ᵥ blk N v) := by
  simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  by_cases h : A S T = 0
  · simp [h]
  · have hc := hA S T h
    rw [Finset.sum_eq_single S.card]
    · simp [blk, hc]
    · intro N _ hN; simp [blk, Ne.symm hN]
    · intro hm; exfalso; apply hm
      rw [mem_range]
      have := Finset.card_le_univ S
      simp only [Fintype.card_fin] at this
      omega

end Cons

/-! ## B's `Hsph` preserves antisymmetry -/

section Antisymm

open Matrix

variable {Q N : ℕ}

theorem pc_swap (Q p : ℕ) (x y : Fin (Q + 1)) :
    OAI.Laughlin.pairCoefficient Q p y x = -OAI.Laughlin.pairCoefficient Q p x y := by
  unfold OAI.Laughlin.pairCoefficient
  rw [add_comm (y : ℕ) (x : ℕ)]
  split_ifs
  · rw [show ((Q.descFactorial y.val : ℝ) * (Q.descFactorial x.val : ℝ) * (p.factorial : ℝ)) /
        ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ) * (y.val.factorial : ℝ) * (x.val.factorial : ℝ)) =
        ((Q.descFactorial x.val : ℝ) * (Q.descFactorial y.val : ℝ) * (p.factorial : ℝ)) /
        ((Q : ℝ) * ((2*Q-2).descFactorial p : ℝ) * (x.val.factorial : ℝ) * (y.val.factorial : ℝ))
        by ring]
    ring
  · simp

theorem pairAmplitude_swap (ψ : State N Q) {i j : Fin N} (hij : i ≠ j) (p : ℕ) (a : Fin N → Fin (Q + 1)) :
    pairAmplitude ψ j i p a = -pairAmplitude ψ i j p a := by
  unfold pairAmplitude
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pc_swap Q p u w, Function.update_comm (Ne.symm hij)]
  push_cast; ring

theorem pairLift_swap_sites (hQ : 1 ≤ Q) (ψ : ReaderLB.Tens Q N) {i j : Fin N} (hij : i ≠ j)
    (x : Fin N → Fin (Q + 1)) :
    ReaderLB.pairLift Q N j i ψ x = ReaderLB.pairLift Q N i j ψ x := by
  rw [B_pairLift_eq Q N hQ, B_pairLift_eq Q N hQ]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pc_swap Q p (x i) (x j), pairAmplitude_swap ψ hij]
  push_cast; ring

theorem update_update_comp (σ : Equiv.Perm (Fin N)) (x : Fin N → Fin (Q + 1)) (i j : Fin N)
    (a b : Fin (Q + 1)) :
    Function.update (Function.update (x ∘ σ) i a) j b =
      Function.update (Function.update x (σ i) a) (σ j) b ∘ σ := by
  funext m
  simp only [Function.comp_apply, Function.update_apply, σ.injective.eq_iff]

theorem pairLift_perm (σ : Equiv.Perm (Fin N)) (s : ℂ) (ψ : ReaderLB.Tens Q N)
    (hψ : ∀ z, ψ (z ∘ σ) = s * ψ z) (i j : Fin N) (x : Fin N → Fin (Q + 1)) :
    ReaderLB.pairLift Q N i j ψ (x ∘ σ) = s * ReaderLB.pairLift Q N (σ i) (σ j) ψ x := by
  unfold ReaderLB.pairLift
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [update_update_comp, hψ]
  simp only [Function.comp_apply]
  ring

theorem pair_sum_perm (F : Fin N → Fin N → ℂ) (hF : ∀ i j, i ≠ j → F i j = F j i)
    (σ : Equiv.Perm (Fin N)) :
    ∑ i, ∑ j ∈ Ioi i, F (σ i) (σ j) = ∑ i, ∑ j ∈ Ioi i, F i j := by
  have key : ∀ G : Fin N → Fin N → ℂ, (∀ i j, i ≠ j → G i j = G j i) →
      2 * ∑ i, ∑ j ∈ Ioi i, G i j = ∑ i, ∑ j, if i ≠ j then G i j else 0 := by
    intro G hG
    have e1 : ∀ i, ∑ j ∈ Ioi i, G i j = ∑ j, if i < j then G i j else 0 := by
      intro i; rw [← Finset.sum_filter]; congr 1; ext; simp
    have e2 : (∑ i, ∑ j, if i ≠ j then G i j else 0) =
        (∑ i, ∑ j, if i < j then G i j else 0) + ∑ i, ∑ j, if j < i then G i j else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    have e3 : (∑ i, ∑ j, if j < i then G i j else 0) = ∑ i, ∑ j, if i < j then G i j else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs with h
      · exact hG j i h.ne'
      · rfl
    simp_rw [e1]; rw [e2, e3]; ring
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [key (fun i j => F (σ i) (σ j)) (fun i j h => hF _ _ (σ.injective.ne h)), key F hF]
  have : ∀ i, (∑ j, if i ≠ j then F (σ i) (σ j) else 0) = ∑ j, if σ i ≠ j then F (σ i) j else 0 := by
    intro i
    rw [← Equiv.sum_comp σ (fun j => if σ i ≠ j then F (σ i) j else 0)]
    simp only [σ.injective.ne_iff]
  simp_rw [this]
  exact Equiv.sum_comp σ (fun i => ∑ j, if i ≠ j then F i j else 0)

theorem Hsph_perm (hQ : 1 ≤ Q) (σ : Equiv.Perm (Fin N)) (s : ℂ) (ψ : ReaderLB.Tens Q N)
    (hψ : ∀ z, ψ (z ∘ σ) = s * ψ z) (x : Fin N → Fin (Q + 1)) :
    ReaderLB.Hsph Q N ψ (x ∘ σ) = s * ReaderLB.Hsph Q N ψ x := by
  show ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLift Q N i j ψ (x ∘ σ) =
    s * ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLift Q N i j ψ x
  have e : ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLift Q N i j ψ (x ∘ σ) =
      s * ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLift Q N (σ i) (σ j) ψ x := by
    simp only [pairLift_perm σ s ψ hψ, Finset.mul_sum]
  rw [e]
  exact congrArg (s * ·) (pair_sum_perm (fun i j => ReaderLB.pairLift Q N i j ψ x)
    (fun i j hij => (pairLift_swap_sites hQ ψ hij x).symm) σ)

theorem Hsph_antisymm (hQ : 1 ≤ Q) {ψ : State N Q} (hψ : Antisymmetric ψ) :
    Antisymmetric (ReaderLB.Hsph Q N ψ) := by
  intro k l hkl x
  rw [Hsph_perm hQ (Equiv.swap k l) (-1) ψ (fun z => by rw [hψ k l hkl z]; ring)]
  ring

/-- **Operator identity.** On an antisymmetric tensor `psiOf φ` (occupation coefficients `φ` on the
`N`-particle block), B's `H_{N,Q}` acts as reader C's Fock matrix `sphereH Q` (= the frozen
`hamiltonian Q`, `TargetO.LaughlinFock.ham_eq`). -/
theorem Hsph_psiOf (hQ : 1 ≤ Q) {n : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) :
    ReaderLB.Hsph Q (n + 2) (psiOf φ) =
      psiOf (fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1) := by
  have hw : extF (fun S : {S : Finset (Fin (Q + 1)) // S.card = n + 2} =>
      (ReaderLC.sphereH Q *ᵥ extF φ) S.1) = ReaderLC.sphereH Q *ᵥ extF φ :=
    mulVec_supp (sphereH_cons Q) φ
  have hanti : Antisymmetric (ReaderLB.Hsph Q (n + 2) (psiOf φ)) :=
    Hsph_antisymm hQ (psiOf_antisymm φ)
  obtain ⟨χ', hh⟩ : ∃ χ', ReaderLB.Hsph Q (n + 2) (psiOf φ) = psiOf χ' :=
    ⟨_, antisymm_eq_psiOf _ hanti⟩
  have key : ∀ d : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ,
      ReaderLB.ip (psiOf d) (ReaderLB.Hsph Q (n + 2) (psiOf φ)) =
        ReaderLB.ip (psiOf d) (psiOf (fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1)) := by
    intro d; rw [ip_psiOf_Hsph hQ, ip_psiOf_psiOf, hw]
  have e0 : ReaderLB.ip (ReaderLB.Hsph Q (n + 2) (psiOf φ) - psiOf (fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1))
      (ReaderLB.Hsph Q (n + 2) (psiOf φ) - psiOf (fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1)) = 0 := by
    have e1 : ReaderLB.Hsph Q (n + 2) (psiOf φ) - psiOf (fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1) =
        psiOf (χ' - fun S => (ReaderLC.sphereH Q *ᵥ extF φ) S.1) := by rw [psiOf_sub, ← hh]
    conv_lhs => arg 1; rw [e1]
    rw [ip_sub_right, key, sub_self]
  exact sub_eq_zero.mp (ip_self_eq_zero _ e0)

end Antisymm

/-! ## Reader B, blockwise -/

section ReaderBBlock

open Matrix

variable {Q : ℕ}

theorem Hsph_small {N : ℕ} (hN : N ≤ 1) (ψ : ReaderLB.Tens Q N) : ReaderLB.Hsph Q N ψ = 0 := by
  funext x
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj => ?_
  exfalso
  have h1 : i < j := Finset.mem_Ioi.mp hj
  have h1' : (i : ℕ) < j := h1
  have := j.2
  omega

theorem Bv_small {N : ℕ} (hN : N ≤ 1) (p : ℕ) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    Bv Q p *ᵥ extF φ = 0 := by
  funext T
  rw [Pi.zero_apply, Bop_mulVec]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · have : extF φ (insert x (insert y T)) = 0 := by
      apply extF_of_not
      rw [card_insert_of_notMem (by simp [h.2.1, h.1.ne]), card_insert_of_notMem h.2.2]
      omega
    rw [this]; ring
  · rfl

theorem sphereH_small {N : ℕ} (hN : N ≤ 1) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    ReaderLC.sphereH Q *ᵥ extF φ = 0 := by
  unfold ReaderLC.sphereH
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [← Matrix.mulVec_mulVec]
  have := Bv_small (Q := Q) hN p.1 φ
  simp only [Bv] at this
  rw [this, mulVec_zero]

/-- The frozen quadratic form `⟨v, (H² - γH) v⟩` is the real number `‖Hv‖² - γ ∑_p ‖B_p v‖²`. -/
theorem quad_M (γ : ℝ) (v : Finset (Fin (Q + 1)) → ℂ) :
    star v ⬝ᵥ ((ReaderLC.sphereH Q * ReaderLC.sphereH Q - (γ : ℂ) • ReaderLC.sphereH Q) *ᵥ v) =
      ((∑ T, Complex.normSq ((ReaderLC.sphereH Q *ᵥ v) T) -
        γ * ∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T) : ℝ) : ℂ) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    quad_sphereH, Matrix.dotProduct_mulVec]
  have e : star v ᵥ* ReaderLC.sphereH Q = star (ReaderLC.sphereH Q *ᵥ v) := by
    rw [Matrix.star_mulVec, (sphereH_herm Q).eq]
  rw [e, star_dot_self, smul_eq_mul]
  push_cast; ring

/-- B's block expression on `psiOf φ` is `N!` times the frozen quadratic form on `extF φ`. -/
theorem B_val (hQ : 1 ≤ Q) {n : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) (γ : ℝ) :
    ReaderLB.ip (psiOf φ) (ReaderLB.Hsph Q (n + 2) (ReaderLB.Hsph Q (n + 2) (psiOf φ))) -
        (γ : ℂ) * ReaderLB.ip (psiOf φ) (ReaderLB.Hsph Q (n + 2) (psiOf φ)) =
      ((n + 2).factorial : ℂ) * (star (extF φ) ⬝ᵥ
        ((ReaderLC.sphereH Q * ReaderLC.sphereH Q - (γ : ℂ) • ReaderLC.sphereH Q) *ᵥ extF φ)) := by
  rw [Hsph_psiOf hQ φ, ip_psiOf_Hsph hQ, ip_psiOf_psiOf, mulVec_supp (sphereH_cons Q),
    Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  ring

theorem B_block_iff (hQ : 1 ≤ Q) (γ : ℝ) :
    ((ReaderLC.sphereH Q) * (ReaderLC.sphereH Q) - (γ : ℂ) • ReaderLC.sphereH Q).PosSemidef ↔
      ∀ N : ℕ, N ≤ Q + 1 → ∀ ψ : ReaderLB.Tens Q N, ReaderLB.IsAntisymm ψ →
        0 ≤ (ReaderLB.ip ψ (ReaderLB.Hsph Q N (ReaderLB.Hsph Q N ψ)) -
          (γ : ℂ) * ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ)).re := by
  constructor
  · intro hpsd N _ ψ hψ
    by_cases hN : N ≤ 1
    · rw [Hsph_small hN, Hsph_small hN]; simp [ReaderLB.ip]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    have hψ' : ψ = psiOf (fun S => ψ (S.1.orderEmbOfFin S.2)) :=
      antisymm_eq_psiOf ψ ((B_antisymm_iff ψ).1 hψ)
    rw [hψ', B_val hQ]
    have h0 := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hpsd).2
      (extF (fun S : {S : Finset (Fin (Q + 1)) // S.card = n + 2} => ψ (S.1.orderEmbOfFin S.2)))
    rw [quad_M] at h0 ⊢
    rw [Complex.zero_le_real] at h0
    rw [show (((n + 2).factorial : ℕ) : ℂ) = (((n + 2).factorial : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    positivity
  · intro hB
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · have h := (sphereH_herm Q).eq
      unfold Matrix.IsHermitian
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_smul, h, Complex.star_def,
        Complex.conj_ofReal]
    rw [quad_blocks _ ((sphereH_cons Q).mul (sphereH_cons Q) |>.sub ((sphereH_cons Q).smul _)) v]
    refine Finset.sum_nonneg fun N hN => ?_
    rw [mem_range] at hN
    rw [blk_eq, quad_M, Complex.zero_le_real]
    by_cases hN1 : N ≤ 1
    · simp [sphereH_small hN1, Bv_small hN1]
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    set φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ := fun S => v S.1
    have h := hB (n + 2) (by omega) (psiOf φ) ((B_antisymm_iff _).2 (psiOf_antisymm φ))
    rw [B_val hQ, quad_M,
      show (((n + 2).factorial : ℕ) : ℂ) = (((n + 2).factorial : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_mul, Complex.ofReal_re] at h
    have hf : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    exact (mul_nonneg_iff_of_pos_left hf).1 h

end ReaderBBlock

/-! ## Main theorem, reader B -/

theorem gammaStarB_eq : ReaderLB.gammaStar = OAI.LaughlinFock.gammaStar := by
  unfold ReaderLB.gammaStar OAI.LaughlinFock.gammaStar; rfl

theorem B_fock_mp : (type_of% @OAI.LaughlinFock.thm_fock) → (type_of% @ReaderLB.reading_thm_fock) := by
  intro h γ h0 h1
  obtain ⟨Qγ, hQ1, hQ⟩ := h γ h0 (gammaStarB_eq ▸ h1)
  refine ⟨Qγ.toNat, fun Q hQ' => ?_⟩
  have := hQ (Q : ℤ) (by omega)
  rw [Int.toNat_natCast, ← TargetO.LaughlinFock.ineq_iff] at this
  exact (B_block_iff (by omega) γ).1 this

theorem B_fock_mpr : (type_of% @ReaderLB.reading_thm_fock) → (type_of% @OAI.LaughlinFock.thm_fock) := by
  intro h γ h0 h1
  obtain ⟨Qγ, hQ⟩ := h γ h0 (gammaStarB_eq.symm ▸ h1)
  refine ⟨max (Qγ : ℤ) 1, le_max_right _ _, fun Q hQ' => ?_⟩
  have h1 := le_max_left (Qγ : ℤ) 1
  have h2 := le_max_right (Qγ : ℤ) 1
  rw [← TargetO.LaughlinFock.ineq_iff]
  exact (B_block_iff (by omega) γ).2 (hQ Q.toNat (by omega))

theorem B_fock : (type_of% @OAI.LaughlinFock.thm_fock) ↔ (type_of% @ReaderLB.reading_thm_fock) :=
  ⟨B_fock_mp, B_fock_mpr⟩

/-! ## Reader A -/

section ReaderABlock

open Matrix

variable {Q : ℕ}

theorem ip_Hsph_sum {N : ℕ} (a b : ReaderLB.Tens Q N) :
    ReaderLB.ip a (ReaderLB.Hsph Q N b) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ReaderLB.ip a (ReaderLB.pairLift Q N i j b) := by
  unfold ReaderLB.ip ReaderLB.Hsph
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem ip_Hsph_sum_left {N : ℕ} (a b : ReaderLB.Tens Q N) :
    ReaderLB.ip (ReaderLB.Hsph Q N a) b =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ReaderLB.ip (ReaderLB.pairLift Q N i j a) b := by
  unfold ReaderLB.ip ReaderLB.Hsph
  simp_rw [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem Hsph_symm (hQ : 1 ≤ Q) {N : ℕ} (a b : ReaderLB.Tens Q N) :
    ReaderLB.ip a (ReaderLB.Hsph Q N b) = ReaderLB.ip (ReaderLB.Hsph Q N a) b := by
  rw [ip_Hsph_sum, ip_Hsph_sum_left]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  rw [ip_conj (ReaderLB.pairLift Q N i j a) b, B_pairLift_symm hQ b a hij]

theorem B_term (hQ : 1 ≤ Q) {N : ℕ} (ψ : ReaderLB.Tens Q N) (γ : ℝ) :
    (ReaderLB.ip ψ (ReaderLB.Hsph Q N (ReaderLB.Hsph Q N ψ)) -
      (γ : ℂ) * ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ)).re =
        ∑ x, Complex.normSq (ReaderLB.Hsph Q N ψ x) - γ * energy ψ := by
  rw [Hsph_symm hQ ψ (ReaderLB.Hsph Q N ψ), ip_self, B_ip_Hsph Q N hQ, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub, Complex.ofReal_re]

theorem A_HNQ_eq (hQ : 1 ≤ Q) {N : ℕ} (ψ : ReaderLA.TensorSp Q N) :
    ReaderLA.HNQ Q N ψ = WithLp.toLp 2 (ReaderLB.Hsph Q N (WithLp.ofLp ψ)) := by
  apply WithLp.ofLp_injective 2
  rw [ReaderLA.HNQ, LinearMap.sum_apply, WithLp.ofLp_sum, WithLp.ofLp_toLp]
  funext x
  rw [Finset.sum_apply]
  have h1 : ∀ p ∈ ReaderLA.pairs N, WithLp.ofLp (ReaderLA.pairProj (Q := Q) p.1 p.2 ψ) x =
      ReaderLB.pairLift Q N p.1 p.2 (WithLp.ofLp ψ) x := by
    intro p hp
    have hp' : p.1 < p.2 := by simpa [ReaderLA.pairs] using hp
    rw [A_pairProj_eq hQ (ne_of_lt hp'), WithLp.ofLp_toLp]
  rw [Finset.sum_congr rfl h1, ReaderLA.pairs, Finset.sum_filter, Fintype.sum_prod_type]
  unfold ReaderLB.Hsph
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf]

theorem HFock_apply (Ψ : ReaderLA.FockAmb Q) (N : Fin (Q + 2)) :
    ReaderLA.HFock Q Ψ N = ReaderLA.HNQ Q N (Ψ N) := rfl

theorem A_forms (hQ : 1 ≤ Q) (γ : ℝ) (Ψ : ReaderLA.FockAmb Q) :
    inner ℂ Ψ (((γ : ℂ) • ReaderLA.HFock Q) Ψ) =
        ((γ * ∑ N : Fin (Q + 2), energy (WithLp.ofLp (Ψ N)) : ℝ) : ℂ) ∧
      inner ℂ Ψ ((ReaderLA.HFock Q ∘ₗ ReaderLA.HFock Q) Ψ) =
        ((∑ N : Fin (Q + 2), ∑ x, Complex.normSq (ReaderLB.Hsph Q N (WithLp.ofLp (Ψ N)) x) : ℝ) : ℂ) := by
  constructor
  · rw [LinearMap.smul_apply, inner_smul_right, PiLp.inner_apply]
    simp only [HFock_apply, A_ip_HNQ hQ]
    push_cast; rfl
  · rw [LinearMap.comp_apply, PiLp.inner_apply]
    simp only [HFock_apply]
    push_cast
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [A_HNQ_eq hQ, A_HNQ_eq hQ, inner_eq_ip, WithLp.ofLp_toLp, WithLp.ofLp_toLp, Hsph_symm hQ, ip_self]
    push_cast; rfl

theorem A_block_iff (hQ : 1 ≤ Q) (γ : ℝ) :
    ReaderLA.OpLE (ReaderLA.Fock Q) ((γ : ℂ) • ReaderLA.HFock Q) (ReaderLA.HFock Q ∘ₗ ReaderLA.HFock Q) ↔
      ∀ N : ℕ, N ≤ Q + 1 → ∀ ψ : ReaderLB.Tens Q N, ReaderLB.IsAntisymm ψ →
        0 ≤ (ReaderLB.ip ψ (ReaderLB.Hsph Q N (ReaderLB.Hsph Q N ψ)) -
          (γ : ℂ) * ReaderLB.ip ψ (ReaderLB.Hsph Q N ψ)).re := by
  constructor
  · intro hA N hN ψ hψ
    rw [B_term hQ]
    let i : Fin (Q + 2) := ⟨N, by omega⟩
    let Ψ : ReaderLA.FockAmb Q := WithLp.toLp 2
      (Pi.single (M := fun M : Fin (Q + 2) => ReaderLA.TensorSp Q M) i (WithLp.toLp 2 ψ))
    have hΨ : ∀ M, Ψ M = Pi.single (M := fun M : Fin (Q + 2) => ReaderLA.TensorSp Q M) i
        (WithLp.toLp 2 ψ) M := fun M => rfl
    have hmem : Ψ ∈ ReaderLA.Fock Q := by
      intro M
      by_cases hM : M = i
      · subst hM; rw [hΨ, Pi.single_eq_same]; exact hψ
      · rw [hΨ, Pi.single_eq_of_ne hM]; exact (ReaderLA.Alt Q M).zero_mem
    have h := hA Ψ hmem
    rw [(A_forms hQ γ Ψ).1, (A_forms hQ γ Ψ).2, Complex.real_le_real,
      Finset.sum_eq_single i, Finset.sum_eq_single i] at h
    · rw [hΨ, Pi.single_eq_same] at h
      simp only [WithLp.ofLp_toLp] at h
      linarith
    · intro M _ hM
      rw [hΨ, Pi.single_eq_of_ne hM, WithLp.ofLp_zero]
      have : ReaderLB.Hsph Q M (0 : ReaderLB.Tens Q M) = 0 := by
        simpa using Hsph_smul (Q := Q) M 0 (0 : ReaderLB.Tens Q M)
      simp [this]
    · simp
    · intro M _ hM
      rw [hΨ, Pi.single_eq_of_ne hM, WithLp.ofLp_zero]
      simp [energy, pairAmplitude]
    · simp
  · intro hB Ψ hΨ
    rw [(A_forms hQ γ Ψ).1, (A_forms hQ γ Ψ).2, Complex.real_le_real, Finset.mul_sum]
    refine Finset.sum_le_sum fun N _ => ?_
    have := hB N (by have := N.isLt; omega) (WithLp.ofLp (Ψ N)) (hΨ N)
    rw [B_term hQ] at this
    linarith

end ReaderABlock

theorem gammaStarA_eq : ReaderLA.γstar = ReaderLB.gammaStar := by
  unfold ReaderLA.γstar ReaderLB.gammaStar; rfl

theorem B_iff_A : (type_of% @ReaderLB.reading_thm_fock) ↔ (type_of% @ReaderLA.reading_thm_fock) := by
  constructor
  · intro h γ h0 h1
    obtain ⟨Qγ, hQ⟩ := h γ h0 (gammaStarA_eq ▸ h1)
    exact ⟨Qγ, fun Q hQ1 hQ' => (A_block_iff hQ1 γ).2 (hQ Q hQ')⟩
  · intro h γ h0 h1
    obtain ⟨Qγ, hQ⟩ := h γ h0 (gammaStarA_eq.symm ▸ h1)
    refine ⟨max Qγ 1, fun Q hQ' => ?_⟩
    have h1 := le_max_left Qγ 1
    have h2 := le_max_right Qγ 1
    exact (A_block_iff (by omega) γ).1 (hQ Q (by omega) (by omega))

theorem A_fock : (type_of% @OAI.LaughlinFock.thm_fock) ↔ (type_of% @ReaderLA.reading_thm_fock) :=
  B_fock.trans B_iff_A

end TargetO.LaughlinFockAB

#print axioms TargetO.LaughlinFockAB.Hsph_psiOf
#print axioms TargetO.LaughlinFockAB.B_fock
#print axioms TargetO.LaughlinFockAB.B_iff_A
#print axioms TargetO.LaughlinFockAB.A_fock
