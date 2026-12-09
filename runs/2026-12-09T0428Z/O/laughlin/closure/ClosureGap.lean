import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinGap

/-! # Target O, Laughlin family: reader C's `thm:main` against the frozen `OAI.LaughlinGap.thm_main`
(run 2026-12-09T0428Z).

The frozen statement is taken with `type_of%`, never retyped. Main result:
`C_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLC.reading_main)`.

Route. Reader C works in the occupation (wedge) basis `{S // S.card = N}`; the frozen statement works with
antisymmetric tensors `ψ : (Fin N → Fin (Q+1)) → ℂ`. The dictionary is `psiOf φ a = eps a * φ̃ (image a)`,
where `eps a = ∏_{k<l} sgn (a l - a k)` and `φ̃` extends `φ` by zero; every antisymmetric tensor is of this form
(`antisymm_eq_psiOf`, with `φ S = ψ (sorted S)`). Then, for `N = n + 2`:
* `energy_psiOf`: frozen `energy (psiOf φ) = N! · ∑_p ‖B_p φ̃‖²`, i.e. `N!` times reader C's quadratic form of
  `sphereRes` (`quad_sphereRes`). Each pair `(i, j)` is moved to `(0, 1)` by a permutation (`pair_term`); the
  pair amplitude equals `± √2 · (B_p φ̃)(image b)` (`amp_normSq`: the frozen coefficient is reader C's divided
  by `√2`, extended antisymmetrically to all ordered pairs); the number of configurations with a given image of
  size `n` is `n!` (`card_fiber`); there are `N(N-1)/2` pairs (`pair_count`).
* `laughlin_eq_psiOf`: the frozen `laughlinVector` is `psiOf (laughVec)` (same polynomial after renaming the
  variables `Fin 2 ≃ Bool`; antisymmetry from `prod_pairs_perm`, a signed reindexing of products over pairs).
* `dist_ge`/`dist_le`: `distanceToLaughlinSq (psiOf φ) = N! · (‖φ‖² - |⟨Ψ, φ⟩|² / ‖Ψ‖²)`, which is `N!` times
  reader C's form of `1 - laughProj`. When `Ψ = 0` both sides read `N! ‖φ‖²` (reader C's `laughProj` is then
  `0⁻¹ • 0 = 0`), so no nonvanishing of the Laughlin vector is needed.
Both thresholds are naturals `≥ 2` quantified the same way, so the `N!` cancels and the statements are
equivalent. -/

open scoped Matrix ComplexOrder
open Finset

namespace TargetO.LaughlinGap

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
noncomputable def ext {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) (T : Finset (Fin M)) : ℂ :=
  if h : T.card = N then φ ⟨T, h⟩ else 0

theorem ext_val {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) (S) : ext φ S.1 = φ S := by
  unfold ext; rw [dite_eq_left S.2]

theorem card_of_ext_ne {M N : ℕ} (φ : {S : Finset (Fin M) // S.card = N} → ℂ) {T}
    (h : ext φ T ≠ 0) : T.card = N := by
  unfold ext at h; split_ifs at h with h'; exacts [h', absurd rfl h]

/-- The antisymmetric tensor of a Fock vector. -/
noncomputable def psiOf {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    OAI.Laughlin.State N Q :=
  fun a => eps a * ext φ (univ.image a)

theorem psiOf_perm {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ)
    (a : Fin N → Fin (Q + 1)) (σ : Equiv.Perm (Fin N)) :
    psiOf φ (a ∘ σ) = ((Equiv.Perm.signAux σ : ℤ) : ℂ) * psiOf φ a := by
  unfold psiOf
  rw [image_comp_perm]
  by_cases h : ext φ (univ.image a) = 0
  · rw [h]; ring
  · rw [eps_comp_perm a (injective_of_card_image a (card_of_ext_ne φ h))]; ring

theorem signAux_swap_cast {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    ((Equiv.Perm.signAux (Equiv.swap i j) : ℤ) : ℂ) = -1 := by
  rw [Equiv.Perm.signAux_swap h]; simp

theorem psiOf_antisymm {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    OAI.Laughlin.Antisymmetric (psiOf φ) := by
  intro i j hij a
  rw [psiOf_perm, signAux_swap_cast hij]; ring

/-- Every antisymmetric tensor is `psiOf` of its values on sorted configurations. -/
theorem antisymm_perm {N Q : ℕ} (ψ : OAI.Laughlin.State N Q) (hψ : OAI.Laughlin.Antisymmetric ψ)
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

theorem antisymm_eq_psiOf {N Q : ℕ} (ψ : OAI.Laughlin.State N Q)
    (hψ : OAI.Laughlin.Antisymmetric ψ) :
    ψ = psiOf (fun S => ψ (S.1.orderEmbOfFin S.2)) := by
  funext a
  unfold psiOf ext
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

/-! ## The Laughlin vector -/

open MvPolynomial in
theorem rename_laughlinPolynomial {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    rename (Equiv.prodCongr σ (Equiv.refl Bool)) (OAI.Laughlin.laughlinPolynomial N) =
      C ((Equiv.Perm.signAux σ : ℤ) : ℂ) * OAI.Laughlin.laughlinPolynomial N := by
  have hb : ∀ i j : Fin N, rename (Equiv.prodCongr σ (Equiv.refl Bool)) (OAI.Laughlin.bracket i j) =
      OAI.Laughlin.bracket (σ i) (σ j) := by
    intro i j; simp [OAI.Laughlin.bracket, rename_X]
  have hi : ∀ i j : Fin N, rename (Equiv.prodCongr σ (Equiv.refl Bool))
      (if i < j then OAI.Laughlin.bracket i j ^ 3 else 1) =
      if i < j then OAI.Laughlin.bracket (σ i) (σ j) ^ 3 else 1 := by
    intro i j; split_ifs <;> simp only [map_pow, map_one, hb]
  unfold OAI.Laughlin.laughlinPolynomial
  simp only [map_prod, hi]
  rw [map_intCast]
  exact prod_pairs_perm (fun k l => OAI.Laughlin.bracket k l ^ 3)
    (fun k l _ => by
      have : OAI.Laughlin.bracket l k = -OAI.Laughlin.bracket k l := by
        unfold OAI.Laughlin.bracket; ring
      rw [this]; ring) σ

theorem laughlin_perm {N Q : ℕ} (a : Fin N → Fin (Q + 1)) (σ : Equiv.Perm (Fin N)) :
    OAI.Laughlin.laughlinVector N Q (a ∘ σ) =
      ((Equiv.Perm.signAux σ : ℤ) : ℂ) * OAI.Laughlin.laughlinVector N Q a := by
  unfold OAI.Laughlin.laughlinVector
  have hd : (∏ i : Fin N, Real.sqrt (Nat.choose Q ((a ∘ σ) i).val : ℝ)) =
      ∏ i : Fin N, Real.sqrt (Nat.choose Q (a i).val : ℝ) :=
    Equiv.prod_comp σ (fun i => Real.sqrt (Nat.choose Q (a i).val : ℝ))
  have hm : Finsupp.mapDomain (Equiv.prodCongr σ (Equiv.refl Bool))
      (OAI.Laughlin.monomialExponent (a ∘ σ)) = OAI.Laughlin.monomialExponent a := by
    ext ⟨j, b⟩
    rw [Finsupp.mapDomain_equiv_apply]
    simp [OAI.Laughlin.monomialExponent]
  have hc := MvPolynomial.coeff_rename_mapDomain (Equiv.prodCongr σ (Equiv.refl Bool))
    (Equiv.injective _) (OAI.Laughlin.laughlinPolynomial N) (OAI.Laughlin.monomialExponent (a ∘ σ))
  rw [hm, rename_laughlinPolynomial, MvPolynomial.coeff_C_mul] at hc
  rw [hd, ← hc, mul_div_assoc]

theorem laughlin_antisymm (N Q : ℕ) :
    OAI.Laughlin.Antisymmetric (OAI.Laughlin.laughlinVector N Q) := by
  intro i j hij a
  rw [laughlin_perm, signAux_swap_cast hij]; ring

open MvPolynomial in
theorem laughVec_eq (Q N : ℕ) (S : {S : Finset (Fin (Q + 1)) // S.card = N}) :
    ReaderLC.laughVec Q N S = OAI.Laughlin.laughlinVector N Q (S.1.orderEmbOfFin S.2) := by
  let r : Fin N × Fin 2 ≃ Fin N × Bool := Equiv.prodCongr (Equiv.refl _) finTwoEquiv
  have hP : rename r (ReaderLC.laughPoly N) = OAI.Laughlin.laughlinPolynomial N := by
    unfold ReaderLC.laughPoly OAI.Laughlin.laughlinPolynomial
    rw [map_prod, Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    split_ifs
    · simp [OAI.Laughlin.bracket, rename_X, r, show finTwoEquiv 0 = false from rfl,
        show finTwoEquiv 1 = true from rfl]
    · rfl
  unfold ReaderLC.laughVec OAI.Laughlin.laughlinVector
  dsimp only
  rw [← hP, ← MvPolynomial.coeff_rename_mapDomain r r.injective]
  congr 1
  · congr 1
    ext ⟨i, b⟩
    rw [Finsupp.mapDomain_equiv_apply]
    cases b <;> simp [OAI.Laughlin.monomialExponent, r, show finTwoEquiv.symm false = 0 from rfl,
      show finTwoEquiv.symm true = 1 from rfl]
  · push_cast; rfl

theorem laughlin_eq_psiOf (Q N : ℕ) :
    OAI.Laughlin.laughlinVector N Q = psiOf (ReaderLC.laughVec Q N) := by
  rw [antisymm_eq_psiOf _ (laughlin_antisymm N Q)]
  congr 1
  funext S
  rw [laughVec_eq]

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

theorem quad_sphereRes (Q N : ℕ) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    star φ ⬝ᵥ (ReaderLC.sphereRes Q N *ᵥ φ) =
      ((∑ p : Fin (2 * Q - 1), ∑ T, Complex.normSq
        ((ReaderLC.Bop (fun i j : Fin (Q + 1) => ((ReaderLC.sphereCoef Q p.1 i.1 j.1 : ℝ) : ℂ)) *ᵥ
          ext φ) T) : ℝ) : ℂ) := by
  have inner : ∀ U, (ReaderLC.sphereH Q *ᵥ ext φ) U =
      ∑ S' : {S : Finset (Fin (Q + 1)) // S.card = N}, ReaderLC.sphereH Q U S'.1 * φ S' := by
    intro U
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_ext (N := N)]
    · simp only [ext_val]
    · intro T hT; simp [ext, hT]
  have h1 : star φ ⬝ᵥ (ReaderLC.sphereRes Q N *ᵥ φ) =
      star (ext φ) ⬝ᵥ (ReaderLC.sphereH Q *ᵥ ext φ) := by
    conv_rhs => simp only [dotProduct]
    rw [sum_ext (N := N)]
    · simp only [Pi.star_apply, ext_val, inner]
      rfl
    · intro T hT; simp [ext, hT]
  rw [h1]
  unfold ReaderLC.sphereH
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dot_self]

theorem quad_laughProj (Q N : ℕ) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    star φ ⬝ᵥ (ReaderLC.laughProj Q N *ᵥ φ) =
      (((∑ S, Complex.normSq (ReaderLC.laughVec Q N S))⁻¹ *
        Complex.normSq (∑ S, star (ReaderLC.laughVec Q N S) * φ S) : ℝ) : ℂ) := by
  unfold ReaderLC.laughProj
  set Ψ := ReaderLC.laughVec Q N
  have hv : Matrix.vecMulVec Ψ (star Ψ) *ᵥ φ = fun S => Ψ S * ∑ S', star (Ψ S') * φ S' := by
    funext S
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_assoc]
  rw [Matrix.smul_mulVec, hv, dotProduct_smul, smul_eq_mul]
  push_cast
  rw [Complex.normSq_eq_conj_mul_self]
  congr 1
  simp only [dotProduct, Pi.star_apply, map_sum, map_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp; ring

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
    {T : Finset (Fin M)} (hT : T.card ≤ n) {x y : Fin M} (h : ext φ (insert x (insert y T)) ≠ 0) :
    x ∉ T ∧ y ∉ T ∧ x ≠ y ∧ T.card = n := by
  have hc := card_of_ext_ne φ h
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
    {T : Finset (Fin M)} (hT : T.card ≠ n) : (ReaderLC.Bop v *ᵥ ext φ) T = 0 := by
  rw [Bop_mulVec]
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  split_ifs with h
  · have : ext φ (insert x (insert y T)) = 0 := by
      by_contra hne
      have hc := card_of_ext_ne φ hne
      rw [Finset.card_insert_of_notMem (by simp [h.2.1, h.1.ne]),
        Finset.card_insert_of_notMem h.2.2] at hc
      omega
    rw [this]; ring
  · rfl

theorem amp_normSq {n Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) (p : ℕ)
    (b : Fin n → Fin (Q + 1)) :
    ‖∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1))‖ ^ 2 =
      2 * Complex.normSq ((Bv Q p *ᵥ ext φ) (univ.image b)) := by
  have hTle : (univ.image b).card ≤ n := by
    calc (univ.image b).card ≤ (univ : Finset (Fin n)).card := Finset.card_image_le
      _ = n := by simp
  have hpsi : ∀ x y, psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) =
      eps b * (fsgn x y * (Fz b x * Fz b y * ext φ (insert x (insert y (univ.image b))))) := by
    intro x y
    unfold psiOf Fz
    rw [image_cons, image_cons, eps_cons, eps_cons, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    ring
  by_cases hb : Function.Injective b
  · set T := univ.image b with hTdef
    set S0 : ℂ := ∑ x, ∑ y, ((ReaderLC.sphereCoef Q p x.1 y.1 : ℝ) : ℂ) *
      (Fz b x * Fz b y * ext φ (insert x (insert y T))) with hS0
    have hHs : ∀ x y : Fin (Q + 1), Fz b y * Fz b x * ext φ (insert y (insert x T)) =
        Fz b x * Fz b y * ext φ (insert x (insert y T)) := by
      intro x y; rw [Finset.insert_comm]; ring
    have e1 : ∑ x, ∑ y, ((ReaderLC.sphereCoef Q p y.1 x.1 : ℝ) : ℂ) *
        (Fz b x * Fz b y * ext φ (insert x (insert y T))) = S0 := by
      rw [Finset.sum_comm, hS0]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hHs]
    have hamp : ∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) =
        eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (S0 + S0)) := by
      simp_rw [hpsi]
      have : ∀ x y : Fin (Q + 1), (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
          (eps b * (fsgn x y * (Fz b x * Fz b y * ext φ (insert x (insert y T))))) =
          eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((ReaderLC.sphereCoef Q p x.1 y.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * ext φ (insert x (insert y T))) +
            ((ReaderLC.sphereCoef Q p y.1 x.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * ext φ (insert x (insert y T))))) := by
        intro x y
        have hc := coef_rel Q p x y
        push_cast at hc ⊢
        linear_combination (eps b * (Fz b x * Fz b y * ext φ (insert x (insert y T)))) * hc
      simp_rw [this, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [e1]
    have hS0B : S0 = (Bv Q p *ᵥ ext φ) T := by
      rw [Bop_mulVec, hS0]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hc
      · rw [Complex.star_def, Complex.conj_ofReal, Fz_eq b hb hc.2.1, Fz_eq b hb hc.2.2]
      · by_cases hxy : x < y
        · have : ext φ (insert x (insert y T)) = 0 := by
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
      have : ext φ (univ.image (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1))) = 0 := by
        by_contra hne
        have := injective_of_card_image _ (card_of_ext_ne φ hne)
        rw [Fin.cons_injective_iff, Fin.cons_injective_iff] at this
        exact hb this.2.2
      rw [this, mul_zero]
    have hB : (Bv Q p *ᵥ ext φ) (univ.image b) = 0 :=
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
        ‖OAI.Laughlin.pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0) =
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
  have hamp : ∀ a, OAI.Laughlin.pairAmplitude (psiOf φ) i j p a =
      ((Equiv.Perm.signAux π⁻¹ : ℤ) : ℂ) * ∑ x, ∑ y, (OAI.Laughlin.pairCoefficient Q p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y (fun k : Fin n => a (π k.succ.succ))) :
          Fin (n + 2) → Fin (Q + 1)) := by
    intro a
    unfold OAI.Laughlin.pairAmplitude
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
    OAI.Laughlin.energy (psiOf φ) = ((n + 2).factorial : ℝ) *
      ∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ ext φ) T) := by
  set X := ∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ ext φ) T) with hX
  have hpair : ∀ i j : Fin (n + 2), i < j →
      (∑ p ∈ range (2 * Q - 1), ∑ a : Fin (n + 2) → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖OAI.Laughlin.pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0) =
      2 * (n.factorial : ℝ) * X := by
    intro i j hij
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pair_term φ p hij.ne]
    simp_rw [amp_normSq]
    rw [← Finset.mul_sum, sum_image_count (fun T => Complex.normSq ((Bv Q p *ᵥ ext φ) T))]
    · ring
    · intro T hT; rw [Bop_ext_zero _ φ hT]; simp
  have hite : ∀ i j : Fin (n + 2), (if i < j then (∑ p ∈ range (2 * Q - 1),
      ∑ a : Fin (n + 2) → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖OAI.Laughlin.pairAmplitude (psiOf φ) i j p a‖ ^ 2 else 0)
        else 0) = 2 * (n.factorial : ℝ) * X * (if i < j then 1 else 0) := by
    intro i j
    split_ifs with h
    · rw [hpair i j h, mul_one]
    · rw [mul_zero]
  unfold OAI.Laughlin.energy
  simp_rw [hite, ← Finset.mul_sum]
  have hc := pair_count (n + 2)
  rw [Nat.factorial_succ, Nat.factorial_succ]
  push_cast at hc ⊢
  linear_combination ((n.factorial : ℝ) * X) * hc

/-! ## The distance to the Laughlin line -/

theorem dist_sum {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) (c : ℂ) :
    ∑ a : Fin N → Fin (Q + 1), ‖psiOf φ a - c * OAI.Laughlin.laughlinVector N Q a‖ ^ 2 =
      (N.factorial : ℝ) * ∑ S, Complex.normSq (φ S - c * ReaderLC.laughVec Q N S) := by
  rw [laughlin_eq_psiOf]
  have h1 : ∀ a : Fin N → Fin (Q + 1), ‖psiOf φ a - c * psiOf (ReaderLC.laughVec Q N) a‖ ^ 2 =
      Complex.normSq (ext φ (univ.image a) - c * ext (ReaderLC.laughVec Q N) (univ.image a)) := by
    intro a
    unfold psiOf
    have heps : Complex.normSq (eps a) = 1 := by
      rw [Complex.normSq_eq_norm_sq, norm_eps]; norm_num
    rw [Complex.sq_norm, show eps a * ext φ (univ.image a) -
        c * (eps a * ext (ReaderLC.laughVec Q N) (univ.image a)) =
        eps a * (ext φ (univ.image a) - c * ext (ReaderLC.laughVec Q N) (univ.image a)) by ring,
      Complex.normSq_mul, heps, one_mul]
  simp_rw [h1]
  rw [sum_image_count (fun T => Complex.normSq (ext φ T - c * ext (ReaderLC.laughVec Q N) T))]
  · rw [sum_ext (N := N)]
    · simp only [ext_val]
    · intro T hT; simp [ext, hT]
  · intro T hT; simp [ext, hT]

theorem normSq_expand {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) (c : ℂ) :
    ∑ S, Complex.normSq (φ S - c * Ψ S) = ∑ S, Complex.normSq (φ S) -
      2 * (starRingEnd ℂ c * ∑ S, star (Ψ S) * φ S).re + Complex.normSq c * ∑ S, Complex.normSq (Ψ S) := by
  have h : ∀ S, Complex.normSq (φ S - c * Ψ S) = Complex.normSq (φ S) -
      2 * (starRingEnd ℂ c * (star (Ψ S) * φ S)).re + Complex.normSq c * Complex.normSq (Ψ S) := by
    intro S
    rw [Complex.normSq_sub, Complex.normSq_mul, map_mul]
    have : φ S * (starRingEnd ℂ c * starRingEnd ℂ (Ψ S)) = starRingEnd ℂ c * (star (Ψ S) * φ S) := by
      rw [Complex.star_def]; ring
    rw [this]; ring
  rw [Finset.sum_congr rfl (fun S _ => h S), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, Finset.mul_sum (s := univ) (a := starRingEnd ℂ c),
    Complex.re_sum]

theorem sum_normSq_eq_zero {ι : Type*} [Fintype ι] (Ψ : ι → ℂ)
    (h : ∑ S, Complex.normSq (Ψ S) = 0) : ∀ S, Ψ S = 0 := by
  intro S
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S))).mp h S
    (mem_univ S)
  exact Complex.normSq_eq_zero.mp this

theorem dist_lower {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) (c : ℂ) :
    ∑ S, Complex.normSq (φ S) -
      (∑ S, Complex.normSq (Ψ S))⁻¹ * Complex.normSq (∑ S, star (Ψ S) * φ S) ≤
      ∑ S, Complex.normSq (φ S - c * Ψ S) := by
  rw [normSq_expand]
  set r := ∑ S, Complex.normSq (Ψ S) with hr
  set z := ∑ S, star (Ψ S) * φ S with hz
  rcases (Finset.sum_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S)) : 0 ≤ r).lt_or_eq with
    hpos | hzero
  · have hr0 : r ≠ 0 := ne_of_gt hpos
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      Complex.normSq_apply]
    have key : (∑ S, Complex.normSq (φ S) - 2 * (c.re * z.re - -c.im * z.im) +
        (c.re * c.re + c.im * c.im) * r) - (∑ S, Complex.normSq (φ S) -
          r⁻¹ * (z.re * z.re + z.im * z.im)) =
        r⁻¹ * ((r * c.re - z.re) ^ 2 + (r * c.im - z.im) ^ 2) := by
      field_simp; ring
    have : 0 ≤ r⁻¹ * ((r * c.re - z.re) ^ 2 + (r * c.im - z.im) ^ 2) := by positivity
    linarith
  · have hΨ := sum_normSq_eq_zero Ψ hzero.symm
    have hz0 : z = 0 := by rw [hz]; simp [hΨ]
    have hr' : r = 0 := hzero.symm
    rw [hz0, hr']; simp

theorem dist_attained {ι : Type*} [Fintype ι] (φ Ψ : ι → ℂ) :
    ∑ S, Complex.normSq (φ S - ((∑ S, star (Ψ S) * φ S) /
        ((∑ S, Complex.normSq (Ψ S) : ℝ) : ℂ)) * Ψ S) =
      ∑ S, Complex.normSq (φ S) -
        (∑ S, Complex.normSq (Ψ S))⁻¹ * Complex.normSq (∑ S, star (Ψ S) * φ S) := by
  rw [normSq_expand]
  set r := ∑ S, Complex.normSq (Ψ S) with hr
  set z := ∑ S, star (Ψ S) * φ S with hz
  rcases (Finset.sum_nonneg (fun S _ => Complex.normSq_nonneg (Ψ S)) : 0 ≤ r).lt_or_eq with
    hpos | hzero
  · have hr0 : r ≠ 0 := ne_of_gt hpos
    rw [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
      Complex.normSq_apply, Complex.div_ofReal_re, Complex.div_ofReal_im]
    field_simp; ring
  · have hΨ := sum_normSq_eq_zero Ψ hzero.symm
    have hz0 : z = 0 := by rw [hz]; simp [hΨ]
    have hr' : r = 0 := hzero.symm
    rw [hz0, hr']; simp

theorem dist_ge {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    (N.factorial : ℝ) * (∑ S, Complex.normSq (φ S) -
      (∑ S, Complex.normSq (ReaderLC.laughVec Q N S))⁻¹ *
        Complex.normSq (∑ S, star (ReaderLC.laughVec Q N S) * φ S)) ≤
      OAI.Laughlin.distanceToLaughlinSq (psiOf φ) := by
  unfold OAI.Laughlin.distanceToLaughlinSq
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨c, rfl⟩
  dsimp only
  rw [dist_sum]
  exact mul_le_mul_of_nonneg_left (dist_lower _ _ c) (by positivity)

theorem dist_le {N Q : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    OAI.Laughlin.distanceToLaughlinSq (psiOf φ) ≤
      (N.factorial : ℝ) * (∑ S, Complex.normSq (φ S) -
        (∑ S, Complex.normSq (ReaderLC.laughVec Q N S))⁻¹ *
          Complex.normSq (∑ S, star (ReaderLC.laughVec Q N S) * φ S)) := by
  unfold OAI.Laughlin.distanceToLaughlinSq
  refine csInf_le ⟨0, ?_⟩ ⟨(∑ S, star (ReaderLC.laughVec Q N S) * φ S) /
      ((∑ S, Complex.normSq (ReaderLC.laughVec Q N S) : ℝ) : ℂ), ?_⟩
  · rintro _ ⟨c, rfl⟩; positivity
  · dsimp only
    rw [dist_sum, dist_attained]

/-! ## Reader C's matrix: hermiticity and quadratic form -/

theorem sphereH_herm (Q : ℕ) : (ReaderLC.sphereH Q).IsHermitian := by
  unfold ReaderLC.sphereH Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem laughProj_herm (Q N : ℕ) : (ReaderLC.laughProj Q N).IsHermitian := by
  unfold ReaderLC.laughProj Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_vecMulVec, star_star, Complex.star_def,
    Complex.conj_ofReal]

theorem gap_herm (Q N : ℕ) :
    (ReaderLC.sphereRes Q N -
      ((1 / 25 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - ReaderLC.laughProj Q N)).IsHermitian := by
  have h1 : (ReaderLC.sphereRes Q N).IsHermitian :=
    (sphereH_herm Q).submatrix Subtype.val
  have h2 : ((1 / 25 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - ReaderLC.laughProj Q N) =
      (((1 / 25 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - ReaderLC.laughProj Q N))ᴴ := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (laughProj_herm Q N).eq, Complex.star_def, Complex.conj_ofReal]
  exact h1.sub h2.symm

theorem gap_quad (Q N : ℕ) (φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    star φ ⬝ᵥ ((ReaderLC.sphereRes Q N -
      ((1 / 25 : ℝ) : ℂ) • ((1 : Matrix _ _ ℂ) - ReaderLC.laughProj Q N)) *ᵥ φ) =
      ((∑ p ∈ range (2 * Q - 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ ext φ) T) -
        (1 / 25 : ℝ) * (∑ S, Complex.normSq (φ S) -
          (∑ S, Complex.normSq (ReaderLC.laughVec Q N S))⁻¹ *
            Complex.normSq (∑ S, star (ReaderLC.laughVec Q N S) * φ S)) : ℝ) : ℂ) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, dotProduct_sub, quad_sphereRes, quad_laughProj, star_dot_self,
    ← Fin.sum_univ_eq_sum_range (fun p => ∑ T, Complex.normSq ((Bv Q p *ᵥ ext φ) T)),
    smul_eq_mul]
  push_cast
  ring

/-! ## The two statements -/

theorem C_main_mp : (type_of% @OAI.LaughlinGap.thm_main) → (type_of% @ReaderLC.reading_main) := by
  intro h
  obtain ⟨N₀, h2, hN⟩ := h
  refine ⟨N₀, h2, fun N hN0 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gap_herm _ _, fun φ => ?_⟩
  rw [gap_quad, Complex.zero_le_real]
  have h1 := hN (n + 2) hN0 (psiOf φ) (psiOf_antisymm φ)
  rw [energy_psiOf] at h1
  have h3 := dist_ge φ
  have hpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  set X := ∑ p ∈ range (2 * (3 * (n + 2 - 1)) - 1), ∑ T,
    Complex.normSq ((Bv (3 * (n + 2 - 1)) p *ᵥ ext φ) T)
  set D := ∑ S, Complex.normSq (φ S) -
    (∑ S, Complex.normSq (ReaderLC.laughVec (3 * (n + 2 - 1)) (n + 2) S))⁻¹ *
      Complex.normSq (∑ S, star (ReaderLC.laughVec (3 * (n + 2 - 1)) (n + 2) S) * φ S)
  have h4 : ((n + 2).factorial : ℝ) * (1 / 25 * D) ≤ ((n + 2).factorial : ℝ) * X := by
    linarith
  have h5 := le_of_mul_le_mul_left h4 hpos
  linarith

theorem C_main_mpr : (type_of% @ReaderLC.reading_main) → (type_of% @OAI.LaughlinGap.thm_main) := by
  intro h
  obtain ⟨N₀, h2, hN⟩ := h
  refine ⟨N₀, h2, fun N hN0 ψ hψ => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨φ, rfl⟩ : ∃ φ, ψ = psiOf φ := ⟨_, antisymm_eq_psiOf ψ hψ⟩
  have hq := (hN (n + 2) hN0).dotProduct_mulVec_nonneg φ
  rw [gap_quad, Complex.zero_le_real] at hq
  rw [energy_psiOf]
  have h3 := dist_le φ
  have hpos : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  set X := ∑ p ∈ range (2 * (3 * (n + 2 - 1)) - 1), ∑ T,
    Complex.normSq ((Bv (3 * (n + 2 - 1)) p *ᵥ ext φ) T)
  set D := ∑ S, Complex.normSq (φ S) -
    (∑ S, Complex.normSq (ReaderLC.laughVec (3 * (n + 2 - 1)) (n + 2) S))⁻¹ *
      Complex.normSq (∑ S, star (ReaderLC.laughVec (3 * (n + 2 - 1)) (n + 2) S) * φ S)
  have h4 := mul_nonneg hpos.le hq
  nlinarith

/-- Reader C's blind reading of the corollary `thm:main` and OpenAI's frozen `thm_main` say the
same thing. -/
theorem C_main : (type_of% @OAI.LaughlinGap.thm_main) ↔ (type_of% @ReaderLC.reading_main) :=
  ⟨C_main_mp, C_main_mpr⟩

end TargetO.LaughlinGap

#print axioms TargetO.LaughlinGap.C_main_mp
#print axioms TargetO.LaughlinGap.C_main_mpr
#print axioms TargetO.LaughlinGap.C_main
