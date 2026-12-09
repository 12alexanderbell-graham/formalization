import Mathlib
import Readings.Laughlin
import ComparatorChallenges.LaughlinPlanar
import Closure.LaughlinPlanar

/-! # Target O, Laughlin family: reader B's planar readings against the frozen `OAI.Laughlin.planar_gap`
(run 2026-12-09T0428Z).

Frozen statement taken with `type_of%`, never retyped. Main results:
* `B_plane_block : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLB.reading_cor_plane_block)`;
* `B_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLB.reading_cor_plane)`;
* converses `B_plane_block_mpr`, and the equivalences `B_plane_block_iff`, `B_plane_iff`, `B_plane_iff_block`.

Route.
1. Degree block to finite modes. A tensor `ψ : TensPl N` supported on total degree `L` (`Deg L`) has all entries
   `≤ L` (`Box L`), so `ipPl` (a `finsum`) is the finite sum over `Fin N → Fin (L+1)` (`ipPl_eq`), and B's `Hpl`
   restricts to the finite-mode operator `Hr L N = ∑_{i<j} ∑_{p ≤ 2L} |v_p⟩⟨v_p|_{ij}` with the frozen coefficients
   `v_p = pairLimitCoefficient p` (`restr_Hpl`, from `B_pairMatPl_eq` of `ClosurePlanar.lean`: B's matrix element is
   `∑_{p<a+b} v_p(a,b) v_p(c,d)`, and B's sum over `y₁ ≤ x_i + x_j` is the double sum over modes, `inner_conv`).
   `Hpl` preserves the degree (`deg_Hpl`, `Hpl_blkD`).
2. Tensors to occupations: the sphere dictionary of `ClosureFockAB.lean` (`psiOf φ a = eps a · φ̃(image a)`, copied
   with the sphere coefficient replaced by the planar one; `coef_rel`: `v_p(x,y)·sgn = (pairVecPl (p+1) x y +
   pairVecPl (p+1) y x)/√2`, so the frozen `P_p` = reader C's `B_{p+1}` is the second-quantized pair operator).
   `energy_psiOf` + polarization give `⟨psiOf χ, Hr psiOf φ⟩ = N! ⟨χ̃, H φ̃⟩` with `H` the frozen
   `planarHamiltonian L`; antisymmetry of `Hr` and particle-number conservation of `H` give the operator identity
   `Hr (psiOf φ) = psiOf (H φ̃)` (`Hsph_psiOf`). Hence (`block_val`) B's block expression is
   `N! · (squareNorm − γ · pairEnergy)` of the occupation coefficients, which lie in the block `(N, L)`
   (`supp_extF`); the frozen statement gives the block inequality (`C_plane`, `block_ineq_of_C`).
3. All finitely supported tensors: split into degree parts (`ipPl_split`, `finsum_sum_comm`); `Hpl` commutes with
   the degree projection, so B's full reading is the sum of its block readings (`B_plane_of_block`), and block
   tensors are finitely supported (`B_block_of_plane`).
4. Converse: a frozen block vector `x` (N ≥ 2) becomes the antisymmetric planar tensor `extN L (psiOf x)` of degree `L`
   (`extN_deg`, `extN_antisymm`), whose B-expression is `N!` times the frozen block quantity; for `N < 2` the pair
   energy is `0`; then `ENNReal.tsum_le_tsum` over the blocks of a `HomogeneousState`.
Scope: purely algebraic, per finite block, like both statements. Imports `Closure.LaughlinPlanar` (= `ClosurePlanar.lean`
of this run, built to an olean in the scratch dir).
-/

open scoped Matrix ComplexOrder ComplexConjugate
open Finset

set_option linter.unusedSimpArgs false

namespace TargetO.LaughlinPlanarB

/-! ## Finite-mode tensors and the reduced pair operator -/

abbrev State (N Q : ℕ) := (Fin N → Fin (Q + 1)) → ℂ

def Antisymmetric {N Q : ℕ} (ψ : State N Q) : Prop :=
  ∀ (i j : Fin N), i ≠ j → ∀ a, ψ (a ∘ Equiv.swap i j) = -ψ a

/-- Pair amplitude with the frozen planar tensor coefficients `v_p = pairLimitCoefficient p`. -/
noncomputable def pairAmplitude {N Q : ℕ} (ψ : State N Q)
    (i j : Fin N) (p : ℕ) (a : Fin N → Fin (Q + 1)) : ℂ :=
  ∑ x : Fin (Q+1), ∑ y : Fin (Q+1),
    (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) * ψ (Function.update (Function.update a i x) j y)

noncomputable def energy {N Q : ℕ} (ψ : State N Q) : ℝ :=
  ∑ i : Fin N, ∑ j : Fin N, if i < j then
    ∑ p ∈ Finset.range (2 * Q + 1), ∑ a : Fin N → Fin (Q + 1),
      if a i = 0 ∧ a j = 0 then ‖pairAmplitude ψ i j p a‖ ^ 2 else 0
  else 0

/-- Inner product on finite-mode tensors (conjugate-linear in the first slot). -/
def ip {Q N : ℕ} (ψ φ : State N Q) : ℂ := ∑ x, conj (ψ x) * φ x

/-- `∑_p |v_p⟩⟨v_p|` on the sites `i, j`. -/
noncomputable def pairLiftR (Q N : ℕ) (i j : Fin N) (ψ : State N Q) : State N Q :=
  fun x => ∑ p ∈ range (2 * Q + 1),
    (OAI.Laughlin.pairLimitCoefficient p (x i) (x j) : ℂ) * pairAmplitude ψ i j p x

noncomputable def Hr (Q N : ℕ) (ψ : State N Q) : State N Q :=
  fun x => ∑ i : Fin N, ∑ j ∈ Ioi i, pairLiftR Q N i j ψ x

/-- The frozen planar Hamiltonian on modes `Fin (Q+1)`. -/
noncomputable abbrev HF (Q : ℕ) := OAI.Laughlin.Planar.planarHamiltonian Q

/-- The frozen `P_p` (= reader C's `B_{p+1}`, `TargetO.LaughlinPlanar.planarPairMatrix_eq`). -/
noncomputable abbrev Bv (Q p : ℕ) : Matrix (Finset (Fin (Q + 1))) (Finset (Fin (Q + 1))) ℂ :=
  ReaderLC.Bop (fun i j : Fin (Q + 1) => ((ReaderLC.pairVecPl (p + 1) i.1 j.1 : ℝ) : ℂ))

theorem HF_def (Q : ℕ) : HF Q = ∑ p ∈ range (2 * Q + 1), (Bv Q p)ᴴ * Bv Q p :=
  TargetO.LaughlinPlanar.planarHamiltonian_eq Q

theorem HF_herm (Q : ℕ) : (HF Q).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [HF_def, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-! ## Signs, `psiOf` (copied from `ClosureFockAB.lean`) -/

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

theorem half_sqrt (d : ℝ) : 2 * (d / Real.sqrt ((2 : ℕ) : ℝ)) / Real.sqrt 2 = d := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  simp only [Nat.cast_ofNat]
  rw [mul_div_assoc, div_div, h]; ring

theorem coef_rel (p : ℕ) {Q : ℕ} (x y : Fin (Q + 1)) :
    (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) * fsgn x y =
      (((ReaderLC.pairVecPl (p + 1) x.1 y.1 + ReaderLC.pairVecPl (p + 1) y.1 x.1) / Real.sqrt 2 : ℝ) : ℂ) := by
  have z : ∀ a b : ℕ, ¬ a < b → ReaderLC.pairVecPl (p + 1) a b = 0 := by
    intro a b h; unfold ReaderLC.pairVecPl; rw [ite_eq_right]; exact fun h' => h h'.1
  unfold fsgn
  rcases lt_trichotomy x y with h | h | h
  · have h' : (x : ℕ) < y := h
    rw [ite_eq_left h, TargetO.LaughlinPlanar.pairVecPl_eq p x y h', z y x (by omega), add_zero,
      half_sqrt, mul_one]
  · subst h
    have h0 : OAI.Laughlin.pairLimitCoefficient p x x = 0 := by
      have := TargetO.LaughlinPlanar.pairLimit_antisymm p x x; linarith
    rw [h0, z x x (lt_irrefl _)]; simp
  · have h' : (y : ℕ) < x := h
    rw [ite_eq_right (not_lt.mpr h.le), z x y (by omega), zero_add,
      TargetO.LaughlinPlanar.pairVecPl_eq p y x h', half_sqrt,
      TargetO.LaughlinPlanar.pairLimit_antisymm p x y]
    push_cast; ring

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
    ‖∑ x : Fin (Q + 1), ∑ y : Fin (Q + 1), (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) *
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
    set S0 : ℂ := ∑ x, ∑ y, ((ReaderLC.pairVecPl (p + 1) x.1 y.1 : ℝ) : ℂ) *
      (Fz b x * Fz b y * extF φ (insert x (insert y T))) with hS0
    have hHs : ∀ x y : Fin (Q + 1), Fz b y * Fz b x * extF φ (insert y (insert x T)) =
        Fz b x * Fz b y * extF φ (insert x (insert y T)) := by
      intro x y; rw [Finset.insert_comm]; ring
    have e1 : ∑ x, ∑ y, ((ReaderLC.pairVecPl (p + 1) y.1 x.1 : ℝ) : ℂ) *
        (Fz b x * Fz b y * extF φ (insert x (insert y T))) = S0 := by
      rw [Finset.sum_comm, hS0]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [hHs]
    have hamp : ∑ x : Fin (Q + 1), ∑ y : Fin (Q + 1), (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) *
        psiOf φ (Fin.cons x (Fin.cons y b) : Fin (n + 2) → Fin (Q + 1)) =
        eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) * (S0 + S0)) := by
      simp_rw [hpsi]
      have : ∀ x y : Fin (Q + 1), (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) *
          (eps b * (fsgn x y * (Fz b x * Fz b y * extF φ (insert x (insert y T))))) =
          eps b * (((1 / Real.sqrt 2 : ℝ) : ℂ) *
            (((ReaderLC.pairVecPl (p + 1) x.1 y.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * extF φ (insert x (insert y T))) +
            ((ReaderLC.pairVecPl (p + 1) y.1 x.1 : ℝ) : ℂ) *
              (Fz b x * Fz b y * extF φ (insert x (insert y T))))) := by
        intro x y
        have hc := coef_rel p x y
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
        · have : ReaderLC.pairVecPl (p + 1) x.1 y.1 = 0 := by
            unfold ReaderLC.pairVecPl; rw [ite_eq_right]; exact fun h => hxy h.1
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
      ∑ b : Fin n → Fin (Q + 1), ‖∑ x : Fin (Q + 1), ∑ y : Fin (Q + 1), (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) *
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
      ((Equiv.Perm.signAux π⁻¹ : ℤ) : ℂ) * ∑ x : Fin (Q + 1), ∑ y : Fin (Q + 1), (OAI.Laughlin.pairLimitCoefficient p x y : ℂ) *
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
      ∑ p ∈ range (2 * Q + 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ extF φ) T) := by
  set X := ∑ p ∈ range (2 * Q + 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ extF φ) T) with hX
  have hpair : ∀ i j : Fin (n + 2), i < j →
      (∑ p ∈ range (2 * Q + 1), ∑ a : Fin (n + 2) → Fin (Q + 1),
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
  have hite : ∀ i j : Fin (n + 2), (if i < j then (∑ p ∈ range (2 * Q + 1),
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
theorem B_ip_pairLift (Q N : ℕ) (ψ : State N Q) {i j : Fin N} (hij : i ≠ j) :
    ip ψ (pairLiftR Q N i j ψ) =
      ((∑ p ∈ range (2 * Q + 1), ∑ a : Fin N → Fin (Q + 1),
        if a i = 0 ∧ a j = 0 then ‖pairAmplitude ψ i j p a‖ ^ 2 else 0 : ℝ) : ℂ) := by
  unfold ip pairLiftR
  simp_rw [Finset.mul_sum]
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

theorem B_ip_Hsph_eq_sum (Q N : ℕ) (ψ : State N Q) :
    ip ψ (Hr Q N ψ) =
      ∑ i : Fin N, ∑ j ∈ Ioi i, ip ψ (pairLiftR Q N i j ψ) := by
  unfold ip Hr
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem B_ip_Hsph (Q N : ℕ) (ψ : State N Q) :
    ip ψ (Hr Q N ψ) = (energy ψ : ℂ) := by
  rw [B_ip_Hsph_eq_sum]
  unfold energy
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter]
  have hf : (univ.filter fun j => i < j) = Ioi i := by ext; simp
  rw [hf, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [B_ip_pairLift Q N ψ (ne_of_lt (Finset.mem_Ioi.mp hj))]


/-! ## Reader B's Laughlin vector is OpenAI's -/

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

theorem pairLift_add (N : ℕ) (i j : Fin N) (ψ χ : State N Q) :
    pairLiftR Q N i j (ψ + χ) = pairLiftR Q N i j ψ + pairLiftR Q N i j χ := by
  funext x; simp only [pairLiftR, pairAmplitude, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem pairLift_smul (N : ℕ) (i j : Fin N) (c : ℂ) (ψ : State N Q) :
    pairLiftR Q N i j (c • ψ) = c • pairLiftR Q N i j ψ := by
  funext x; simp only [pairLiftR, pairAmplitude, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by ring

theorem Hsph_add (N : ℕ) (ψ χ : State N Q) :
    Hr Q N (ψ + χ) = Hr Q N ψ + Hr Q N χ := by
  funext x; simp only [Hr, pairLift_add, Pi.add_apply, Finset.sum_add_distrib]

theorem Hsph_smul (N : ℕ) (c : ℂ) (ψ : State N Q) :
    Hr Q N (c • ψ) = c • Hr Q N ψ := by
  funext x; simp only [Hr, pairLift_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem ip_add_left {N : ℕ} (a b c : State N Q) :
    ip (a + b) c = ip a c + ip b c := by
  unfold ip; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [add_mul]

theorem ip_add_right {N : ℕ} (a b c : State N Q) :
    ip a (b + c) = ip a b + ip a c := by
  unfold ip; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_add]

theorem ip_sub_left {N : ℕ} (a b c : State N Q) :
    ip (a - b) c = ip a c - ip b c := by
  unfold ip; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [sub_mul]

theorem ip_sub_right {N : ℕ} (a b c : State N Q) :
    ip a (b - c) = ip a b - ip a c := by
  unfold ip; rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; simp [mul_sub]

theorem ip_smul_left {N : ℕ} (c : ℂ) (a b : State N Q) :
    ip (c • a) b = conj c * ip a b := by
  unfold ip; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; simp only [Pi.smul_apply, smul_eq_mul, map_mul]; ring

theorem ip_smul_right {N : ℕ} (c : ℂ) (a b : State N Q) :
    ip a (c • b) = c * ip a b := by
  unfold ip; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem ip_self {N : ℕ} (e : State N Q) :
    ip e e = ((∑ x, Complex.normSq (e x) : ℝ) : ℂ) := by
  unfold ip; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_; rw [Complex.normSq_eq_conj_mul_self]

theorem ip_self_eq_zero {N : ℕ} (e : State N Q) (h : ip e e = 0) : e = 0 := by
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
    star v ⬝ᵥ (HF Q *ᵥ v) =
      ((∑ p ∈ range (2 * Q + 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T) : ℝ) : ℂ) := by
  rw [HF_def, Matrix.sum_mulVec, dotProduct_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, star_dot_self]

theorem ip_psiOf_psiOf {N : ℕ} (χ φ : {S : Finset (Fin (Q + 1)) // S.card = N} → ℂ) :
    ip (psiOf χ) (psiOf φ) = (N.factorial : ℂ) * (star (extF χ) ⬝ᵥ extF φ) := by
  unfold ip psiOf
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
theorem ip_psiOf_Hsph {n : ℕ} (χ φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) :
    ip (psiOf χ) (Hr Q (n + 2) (psiOf φ)) =
      ((n + 2).factorial : ℂ) * (star (extF χ) ⬝ᵥ (HF Q *ᵥ extF φ)) := by
  have := polar (V := {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ)
    (fun χ φ => ip (psiOf χ) (Hr Q (n + 2) (psiOf φ)) -
      ((n + 2).factorial : ℂ) * (star (extF χ) ⬝ᵥ (HF Q *ᵥ extF φ))) ?_ ?_ ?_ ?_ ?_ χ φ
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
    rw [B_ip_Hsph Q _, energy_psiOf, quad_sphereH]; push_cast; ring

end New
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

theorem HF_cons (Q : ℕ) : Cons (HF Q) := by
  intro S T h
  rw [HF_def] at h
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
section Antisymm

open Matrix

variable {Q N : ℕ}

theorem pc_swap (Q p : ℕ) (x y : Fin (Q + 1)) :
    OAI.Laughlin.pairLimitCoefficient p y x = -OAI.Laughlin.pairLimitCoefficient p x y :=
  TargetO.LaughlinPlanar.pairLimit_antisymm p x y

theorem pairAmplitude_swap (ψ : State N Q) {i j : Fin N} (hij : i ≠ j) (p : ℕ) (a : Fin N → Fin (Q + 1)) :
    pairAmplitude ψ j i p a = -pairAmplitude ψ i j p a := by
  unfold pairAmplitude
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pc_swap Q p u w, Function.update_comm (Ne.symm hij)]
  push_cast; ring

theorem pairLift_swap_sites (ψ : State N Q) {i j : Fin N} (hij : i ≠ j)
    (x : Fin N → Fin (Q + 1)) :
    pairLiftR Q N j i ψ x = pairLiftR Q N i j ψ x := by
  unfold pairLiftR
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [pc_swap Q p (x i) (x j), pairAmplitude_swap ψ hij]
  push_cast; ring

theorem update_update_comp (σ : Equiv.Perm (Fin N)) (x : Fin N → Fin (Q + 1)) (i j : Fin N)
    (a b : Fin (Q + 1)) :
    Function.update (Function.update (x ∘ σ) i a) j b =
      Function.update (Function.update x (σ i) a) (σ j) b ∘ σ := by
  funext m
  simp only [Function.comp_apply, Function.update_apply, σ.injective.eq_iff]

theorem pairLift_perm (σ : Equiv.Perm (Fin N)) (s : ℂ) (ψ : State N Q)
    (hψ : ∀ z, ψ (z ∘ σ) = s * ψ z) (i j : Fin N) (x : Fin N → Fin (Q + 1)) :
    pairLiftR Q N i j ψ (x ∘ σ) = s * pairLiftR Q N (σ i) (σ j) ψ x := by
  unfold pairLiftR pairAmplitude
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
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

theorem Hsph_perm (σ : Equiv.Perm (Fin N)) (s : ℂ) (ψ : State N Q)
    (hψ : ∀ z, ψ (z ∘ σ) = s * ψ z) (x : Fin N → Fin (Q + 1)) :
    Hr Q N ψ (x ∘ σ) = s * Hr Q N ψ x := by
  show ∑ i, ∑ j ∈ Ioi i, pairLiftR Q N i j ψ (x ∘ σ) =
    s * ∑ i, ∑ j ∈ Ioi i, pairLiftR Q N i j ψ x
  have e : ∑ i, ∑ j ∈ Ioi i, pairLiftR Q N i j ψ (x ∘ σ) =
      s * ∑ i, ∑ j ∈ Ioi i, pairLiftR Q N (σ i) (σ j) ψ x := by
    simp only [pairLift_perm σ s ψ hψ, Finset.mul_sum]
  rw [e]
  exact congrArg (s * ·) (pair_sum_perm (fun i j => pairLiftR Q N i j ψ x)
    (fun i j hij => (pairLift_swap_sites ψ hij x).symm) σ)

theorem Hsph_antisymm {ψ : State N Q} (hψ : Antisymmetric ψ) :
    Antisymmetric (Hr Q N ψ) := by
  intro k l hkl x
  rw [Hsph_perm (Equiv.swap k l) (-1) ψ (fun z => by rw [hψ k l hkl z]; ring)]
  ring

/-- **Operator identity.** On an antisymmetric tensor `psiOf φ` (occupation coefficients `φ` on the
`N`-particle block), B's `H_{N,Q}` acts as reader C's Fock matrix `sphereH Q` (= the frozen
`hamiltonian Q`, `TargetO.LaughlinFock.ham_eq`). -/
theorem Hsph_psiOf {n : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) :
    Hr Q (n + 2) (psiOf φ) =
      psiOf (fun S => (HF Q *ᵥ extF φ) S.1) := by
  have hw : extF (fun S : {S : Finset (Fin (Q + 1)) // S.card = n + 2} =>
      (HF Q *ᵥ extF φ) S.1) = HF Q *ᵥ extF φ :=
    mulVec_supp (HF_cons Q) φ
  have hanti : Antisymmetric (Hr Q (n + 2) (psiOf φ)) :=
    Hsph_antisymm (psiOf_antisymm φ)
  obtain ⟨χ', hh⟩ : ∃ χ', Hr Q (n + 2) (psiOf φ) = psiOf χ' :=
    ⟨_, antisymm_eq_psiOf _ hanti⟩
  have key : ∀ d : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ,
      ip (psiOf d) (Hr Q (n + 2) (psiOf φ)) =
        ip (psiOf d) (psiOf (fun S => (HF Q *ᵥ extF φ) S.1)) := by
    intro d; rw [ip_psiOf_Hsph, ip_psiOf_psiOf, hw]
  have e0 : ip (Hr Q (n + 2) (psiOf φ) - psiOf (fun S => (HF Q *ᵥ extF φ) S.1))
      (Hr Q (n + 2) (psiOf φ) - psiOf (fun S => (HF Q *ᵥ extF φ) S.1)) = 0 := by
    have e1 : Hr Q (n + 2) (psiOf φ) - psiOf (fun S => (HF Q *ᵥ extF φ) S.1) =
        psiOf (χ' - fun S => (HF Q *ᵥ extF φ) S.1) := by rw [psiOf_sub, ← hh]
    conv_lhs => arg 1; rw [e1]
    rw [ip_sub_right, key, sub_self]
  exact sub_eq_zero.mp (ip_self_eq_zero _ e0)

end Antisymm
section ReaderBBlock

open Matrix

variable {Q : ℕ}

/-- The frozen quadratic form `⟨v, (H² - γH) v⟩` is the real number `‖Hv‖² - γ ∑_p ‖B_p v‖²`. -/
theorem quad_M (γ : ℝ) (v : Finset (Fin (Q + 1)) → ℂ) :
    star v ⬝ᵥ ((HF Q * HF Q - (γ : ℂ) • HF Q) *ᵥ v) =
      ((∑ T, Complex.normSq ((HF Q *ᵥ v) T) -
        γ * ∑ p ∈ range (2 * Q + 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T) : ℝ) : ℂ) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    quad_sphereH, Matrix.dotProduct_mulVec]
  have e : star v ᵥ* HF Q = star (HF Q *ᵥ v) := by
    rw [Matrix.star_mulVec, (HF_herm Q).eq]
  rw [e, star_dot_self, smul_eq_mul]
  push_cast; ring

/-- B's block expression on `psiOf φ` is `N!` times the frozen quadratic form on `extF φ`. -/
theorem B_val {n : ℕ} (φ : {S : Finset (Fin (Q + 1)) // S.card = n + 2} → ℂ) (γ : ℝ) :
    ip (psiOf φ) (Hr Q (n + 2) (Hr Q (n + 2) (psiOf φ))) -
        (γ : ℂ) * ip (psiOf φ) (Hr Q (n + 2) (psiOf φ)) =
      ((n + 2).factorial : ℂ) * (star (extF φ) ⬝ᵥ
        ((HF Q * HF Q - (γ : ℂ) • HF Q) *ᵥ extF φ)) := by
  rw [Hsph_psiOf φ, ip_psiOf_Hsph, ip_psiOf_psiOf, mulVec_supp (HF_cons Q),
    Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]
  ring

end ReaderBBlock

/-! ## The frozen quadratic form in the frozen vocabulary -/

section Frozen

variable {Q : ℕ}

theorem pairEnergy_eq (v : Finset (Fin (Q + 1)) → ℂ) :
    OAI.Laughlin.Planar.pairEnergy Q (OAI.Laughlin.Planar.planarPairMatrix Q) v =
      ∑ p ∈ range (2 * Q + 1), ∑ T, Complex.normSq ((Bv Q p *ᵥ v) T) := by
  unfold OAI.Laughlin.Planar.pairEnergy
  simp only [TargetO.LaughlinPlanar.planarPairMatrix_eq, Complex.sq_norm]

theorem squareNorm_eq (v : Finset (Fin (Q + 1)) → ℂ) :
    OAI.Laughlin.Planar.squareNorm Q (HF Q) v = ∑ T, Complex.normSq ((HF Q *ᵥ v) T) := by
  unfold OAI.Laughlin.Planar.squareNorm
  simp only [Complex.sq_norm]

theorem quad_F (γ : ℝ) (v : Finset (Fin (Q + 1)) → ℂ) :
    star v ⬝ᵥ ((HF Q * HF Q - (γ : ℂ) • HF Q) *ᵥ v) =
      ((OAI.Laughlin.Planar.squareNorm Q (HF Q) v -
        γ * OAI.Laughlin.Planar.pairEnergy Q (OAI.Laughlin.Planar.planarPairMatrix Q) v : ℝ) : ℂ) := by
  rw [quad_M, squareNorm_eq, pairEnergy_eq]

end Frozen

/-! ## Reader B's planar tensors on a degree block -/

section Planar

variable {N Q : ℕ}

/-- `Fin (Q+1)`-valued configurations as `ℕ`-valued ones. -/
def emb (a : Fin N → Fin (Q + 1)) : Fin N → ℕ := fun i => (a i : ℕ)

theorem emb_apply (a : Fin N → Fin (Q + 1)) (i : Fin N) : emb a i = (a i : ℕ) := rfl

theorem emb_injective : Function.Injective (emb (N := N) (Q := Q)) := by
  intro a b h; funext i; exact Fin.ext (congrFun h i)

/-- Supported on configurations with all entries `≤ Q`. -/
def Box (Q : ℕ) (ψ : ReaderLB.TensPl N) : Prop := ∀ x, ψ x ≠ 0 → ∀ i, x i ≤ Q

/-- Supported on total degree `L`. -/
def Deg (L : ℕ) (ψ : ReaderLB.TensPl N) : Prop := ∀ x, ψ x ≠ 0 → ∑ i, x i = L

/-- Restriction to `Fin (Q+1)`-valued configurations. -/
def restr (Q : ℕ) (ψ : ReaderLB.TensPl N) : State N Q := fun a => ψ (emb a)

theorem box_of_deg {L : ℕ} {ψ : ReaderLB.TensPl N} (h : Deg L ψ) : Box L ψ := by
  intro x hx i
  rw [← h x hx]
  exact Finset.single_le_sum (f := x) (fun _ _ => Nat.zero_le _) (mem_univ i)

theorem ipPl_eq {ψ : ReaderLB.TensPl N} (hψ : Box Q ψ) (φ : ReaderLB.TensPl N) :
    ReaderLB.ipPl ψ φ = ip (restr Q ψ) (restr Q φ) := by
  unfold ReaderLB.ipPl ip restr
  rw [finsum_eq_sum_of_support_subset (s := univ.image (emb (N := N) (Q := Q)))]
  · rw [Finset.sum_image (fun a _ b _ h => emb_injective h)]
  · intro x hx
    rw [Function.mem_support] at hx
    have h0 : ψ x ≠ 0 := fun h => hx (by rw [h, map_zero, zero_mul])
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    exact ⟨fun i => ⟨x i, Nat.lt_succ_of_le (hψ x h0 i)⟩, rfl⟩

theorem sum_update2 (x : Fin N → ℕ) {i j : Fin N} (hij : i ≠ j) (u v : ℕ) :
    ∑ k, Function.update (Function.update x i u) j v k + x i + x j = ∑ k, x k + u + v := by
  have key : ∀ k, Function.update (Function.update x i u) j v k + (if k = i then x i else 0) +
      (if k = j then x j else 0) = x k + (if k = i then u else 0) + (if k = j then v else 0) := by
    intro k
    by_cases hkj : k = j
    · subst hkj
      rw [Function.update_self, ite_eq_right (Ne.symm hij), ite_eq_right (Ne.symm hij)]
      simp only [ite_true]; ring
    · by_cases hki : k = i
      · subst hki
        rw [Function.update_of_ne hkj, Function.update_self, ite_eq_right hkj, ite_eq_right hkj]
        simp only [ite_true]; ring
      · simp [Function.update_of_ne hkj, Function.update_of_ne hki, hkj, hki]
  have := Finset.sum_congr rfl (fun k (_ : k ∈ (univ : Finset (Fin N))) => key k)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true] at this
  exact this

theorem deg_Hpl {L : ℕ} {ψ : ReaderLB.TensPl N} (h : Deg L ψ) : Deg L (ReaderLB.Hpl N ψ) := by
  intro x hx
  unfold ReaderLB.Hpl at hx
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  unfold ReaderLB.pairLiftPl at hj'
  obtain ⟨y, hy, hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj'
  have hd := h _ (right_ne_zero_of_mul hy')
  have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.mp hj)
  have hyl : y < x i + x j + 1 := Finset.mem_range.mp hy
  have := sum_update2 x hij y (x i + x j - y)
  omega

/-- The degree-`L` part. -/
def blkD (L : ℕ) (ψ : ReaderLB.TensPl N) : ReaderLB.TensPl N :=
  fun x => if ∑ i, x i = L then ψ x else 0

theorem Hpl_blkD (L : ℕ) (ψ : ReaderLB.TensPl N) :
    ReaderLB.Hpl N (blkD L ψ) = blkD L (ReaderLB.Hpl N ψ) := by
  funext x
  have hdeg : ∀ i, ∀ j ∈ Ioi i, ∀ y ∈ range (x i + x j + 1),
      ∑ k, Function.update (Function.update x i y) j (x i + x j - y) k = ∑ k, x k := by
    intro i j hj y hy
    have := sum_update2 x (ne_of_lt (Finset.mem_Ioi.mp hj)) y (x i + x j - y)
    have := Finset.mem_range.mp hy
    omega
  simp only [ReaderLB.Hpl, ReaderLB.pairLiftPl, blkD]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun y hy => ?_
    rw [ite_eq_left (by rw [hdeg i j hj y hy, hx])]
  · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j hj =>
      Finset.sum_eq_zero fun y hy => ?_
    rw [ite_eq_right (by rw [hdeg i j hj y hy]; exact hx), mul_zero]

theorem emb_update (a : Fin N → Fin (Q + 1)) (i j : Fin N) (u v : Fin (Q + 1)) :
    emb (Function.update (Function.update a i u) j v) =
      Function.update (Function.update (emb a) i (u : ℕ)) j (v : ℕ) := by
  funext k; simp only [emb, Function.update_apply]; split_ifs <;> rfl

theorem pl_zero {p a b : ℕ} (h : a + b ≠ p + 1) : OAI.Laughlin.pairLimitCoefficient p a b = 0 := by
  unfold OAI.Laughlin.pairLimitCoefficient; rw [ite_eq_right h]

theorem inner_conv (Q s : ℕ) (G : ℕ → ℕ → ℂ) (hu : ∀ u v, Q < u → G u v = 0)
    (hv : ∀ u v, Q < v → G u v = 0) (hs : ∀ u v, u + v ≠ s → G u v = 0) :
    ∑ u : Fin (Q + 1), ∑ v : Fin (Q + 1), G u v = ∑ y ∈ range (s + 1), G y (s - y) := by
  have h1 : ∀ u : ℕ, ∑ v : Fin (Q + 1), G u v = G u (s - u) := by
    intro u
    rw [Fin.sum_univ_eq_sum_range (fun v => G u v) (Q + 1)]
    by_cases hm : s - u < Q + 1
    · rw [Finset.sum_eq_single (s - u)]
      · intro v _ hv'; exact hs u v (by omega)
      · intro h; exact absurd (mem_range.mpr hm) h
    · rw [hv u (s - u) (by omega)]
      exact Finset.sum_eq_zero fun v hv' => hs u v (by have := mem_range.mp hv'; omega)
  simp_rw [h1]
  rw [Fin.sum_univ_eq_sum_range (fun u => G u (s - u)) (Q + 1)]
  calc ∑ u ∈ range (Q + 1), G u (s - u) = ∑ u ∈ range (Q + s + 2), G u (s - u) :=
        Finset.sum_subset (fun u hu => by simp only [mem_range] at hu ⊢; omega)
          (fun u _ hu' => hu u _ (by simp only [mem_range] at hu'; omega))
    _ = ∑ y ∈ range (s + 1), G y (s - y) :=
        (Finset.sum_subset (fun u hu => by simp only [mem_range] at hu ⊢; omega)
          (fun u _ hu' => hs u _ (by simp only [mem_range] at hu'; omega))).symm

theorem pairLiftPl_emb {ψ : ReaderLB.TensPl N} (hψ : Box Q ψ) {i j : Fin N} (hij : i ≠ j)
    (a : Fin N → Fin (Q + 1)) :
    ReaderLB.pairLiftPl N i j ψ (emb a) = pairLiftR Q N i j (restr Q ψ) a := by
  unfold ReaderLB.pairLiftPl pairLiftR pairAmplitude restr
  simp only [emb_update, emb_apply]
  simp_rw [TargetO.LaughlinPlanar.B_pairMatPl_eq]
  push_cast
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hS : (a i : ℕ) + a j ≤ 2 * Q := by have := (a i).isLt; have := (a j).isLt; omega
  rw [Finset.sum_subset (s₁ := range ((a i : ℕ) + a j)) (s₂ := range (2 * Q + 1))
    (fun p hp => by simp only [mem_range] at hp ⊢; omega)
    (fun p _ hp => by
      rw [Finset.sum_eq_zero]
      intro y _
      rw [pl_zero (by simp only [mem_range] at hp; omega)]; simp)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : (a i : ℕ) + a j = p + 1
  · have hc := inner_conv Q ((a i : ℕ) + a j)
      (fun u v => (OAI.Laughlin.pairLimitCoefficient p u v : ℂ) *
        ψ (Function.update (Function.update (emb a) i u) j v))
      (fun u v hu => by
        by_cases h0 : ψ (Function.update (Function.update (emb a) i u) j v) = 0
        · simp only [h0, mul_zero]
        · have := hψ _ h0 i
          rw [Function.update_of_ne hij, Function.update_self] at this; omega)
      (fun u v hv => by
        by_cases h0 : ψ (Function.update (Function.update (emb a) i u) j v) = 0
        · simp only [h0, mul_zero]
        · have := hψ _ h0 j
          rw [Function.update_self] at this; omega)
      (fun u v huv => by rw [pl_zero (by omega)]; simp)
    beta_reduce at hc
    rw [hc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  · rw [pl_zero hp]; simp

theorem restr_Hpl {ψ : ReaderLB.TensPl N} (hψ : Box Q ψ) :
    restr Q (ReaderLB.Hpl N ψ) = Hr Q N (restr Q ψ) := by
  funext a
  show ∑ i, ∑ j ∈ Ioi i, ReaderLB.pairLiftPl N i j ψ (emb a) =
    ∑ i, ∑ j ∈ Ioi i, pairLiftR Q N i j (restr Q ψ) a
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj =>
    pairLiftPl_emb hψ (ne_of_lt (mem_Ioi.mp hj)) a

theorem restr_antisymm {ψ : ReaderLB.TensPl N} (h : ReaderLB.IsAntisymmPl ψ) :
    Antisymmetric (restr Q ψ) := by
  intro i j hij a
  show ψ (emb a ∘ Equiv.swap i j) = -ψ (emb a)
  rw [h, Equiv.Perm.sign_swap hij]; simp

theorem supp_extF {L : ℕ} {ψ : ReaderLB.TensPl N} (hd : Deg L ψ) :
    TargetO.LaughlinPlanar.Supp N L
      (extF (fun S : {S : Finset (Fin (L + 1)) // S.card = N} => restr L ψ (S.1.orderEmbOfFin S.2))) := by
  intro T hT
  by_contra hne
  have hc := card_of_extF_ne _ hne
  apply hT
  refine ⟨hc, ?_⟩
  rw [extF_of_card _ hc] at hne
  have := hd _ hne
  unfold TargetO.LaughlinPlanar.wt
  refine Eq.trans ?_ this
  simp only [emb]
  conv_lhs => rw [← Finset.image_orderEmbOfFin_univ T hc]
  rw [Finset.sum_image (fun x _ y _ h => (T.orderEmbOfFin hc).injective h)]

end Planar

/-! ## Main theorems -/

theorem gammaStar_eq : ReaderLB.gammaStar = OAI.Laughlin.gammaStar := by
  unfold ReaderLB.gammaStar OAI.Laughlin.gammaStar; rfl

/-- On a degree block, B's expression is `N!` times the frozen block quantity of the occupation
coefficients. -/
theorem block_val {n L : ℕ} {ψ : ReaderLB.TensPl (n + 2)} (hψ : ReaderLB.IsAntisymmPl ψ)
    (hd : Deg L ψ) (γ : ℝ) :
    ReaderLB.ipPl ψ (ReaderLB.Hpl (n + 2) (ReaderLB.Hpl (n + 2) ψ)) -
        (γ : ℂ) * ReaderLB.ipPl ψ (ReaderLB.Hpl (n + 2) ψ) =
      (((n + 2).factorial : ℝ) * (OAI.Laughlin.Planar.squareNorm L (HF L)
          (extF (fun S : {S : Finset (Fin (L + 1)) // S.card = n + 2} => restr L ψ (S.1.orderEmbOfFin S.2))) -
        γ * OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L)
          (extF (fun S : {S : Finset (Fin (L + 1)) // S.card = n + 2} =>
            restr L ψ (S.1.orderEmbOfFin S.2)))) : ℝ) := by
  set φ : {S : Finset (Fin (L + 1)) // S.card = n + 2} → ℂ :=
    fun S => restr L ψ (S.1.orderEmbOfFin S.2) with hφ
  have hb := box_of_deg hd
  have hb2 := box_of_deg (deg_Hpl hd)
  have he : restr L ψ = psiOf φ := antisymm_eq_psiOf _ (restr_antisymm hψ)
  rw [ipPl_eq hb, ipPl_eq hb, restr_Hpl hb2, restr_Hpl hb, he, B_val, quad_F]
  push_cast; ring

theorem B_plane_block :
    (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLB.reading_cor_plane_block) := by
  intro hF N hN L ψ hψ h1 _
  have hd : Deg L ψ := fun x hx => by by_contra h; exact hx (h1 x h)
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  have hineq := TargetO.LaughlinPlanar.block_ineq_of_C (TargetO.LaughlinPlanar.C_plane hF) (n + 2) L
    (supp_extF hd)
  rw [gammaStar_eq, block_val hψ hd, Complex.ofReal_re]
  have : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
  nlinarith


/-! ## Degree blocks: all finitely supported tensors from the blocks -/

section Blocks

variable {N : ℕ}

theorem blkD_antisymm {L : ℕ} {ψ : ReaderLB.TensPl N} (h : ReaderLB.IsAntisymmPl ψ) :
    ReaderLB.IsAntisymmPl (blkD L ψ) := by
  intro σ x
  have hs : ∑ i, (x ∘ σ) i = ∑ i, x i := Equiv.sum_comp σ x
  unfold blkD
  rw [hs]
  split_ifs
  · exact h σ x
  · rw [mul_zero]

theorem blkD_deg (L : ℕ) (ψ : ReaderLB.TensPl N) : ∀ x, ∑ i, x i ≠ L → blkD L ψ x = 0 :=
  fun x hx => by unfold blkD; rw [ite_eq_right hx]

theorem blkD_box (L : ℕ) (ψ : ReaderLB.TensPl N) : ∀ x, blkD L ψ x ≠ 0 → ∀ i, x i ≤ L :=
  box_of_deg (fun x hx => by by_contra h; exact hx (blkD_deg L ψ x h))

theorem ipPl_split {ψ : ReaderLB.TensPl N} (hfin : (Function.support ψ).Finite)
    (χ : ReaderLB.TensPl N) :
    ReaderLB.ipPl ψ χ = ∑ L ∈ hfin.toFinset.image (fun x : Fin N → ℕ => ∑ i, x i),
      ReaderLB.ipPl (blkD L ψ) (blkD L χ) := by
  unfold ReaderLB.ipPl
  have pt : ∀ x, conj (ψ x) * χ x = ∑ L ∈ hfin.toFinset.image (fun x : Fin N → ℕ => ∑ i, x i),
      conj (blkD L ψ x) * blkD L χ x := by
    intro x
    by_cases hx : ψ x = 0
    · rw [hx, map_zero, zero_mul]
      refine (Finset.sum_eq_zero fun L _ => ?_).symm
      simp [blkD, hx]
    · rw [Finset.sum_eq_single (∑ i, x i)]
      · simp [blkD]
      · intro L _ hL; simp [blkD, Ne.symm hL]
      · intro hn; exact absurd (mem_image.mpr ⟨x, hfin.mem_toFinset.mpr hx, rfl⟩) hn
  simp_rw [pt]
  refine finsum_sum_comm _ _ fun L _ => hfin.subset fun x hx => ?_
  rw [Function.mem_support] at hx ⊢
  intro h0; apply hx; simp [blkD, h0]

theorem finite_of_box {L : ℕ} {ψ : ReaderLB.TensPl N} (h : Box L ψ) : (Function.support ψ).Finite :=
  (Set.finite_range (emb (N := N) (Q := L))).subset fun x hx =>
    ⟨fun i => ⟨x i, Nat.lt_succ_of_le (h x hx i)⟩, rfl⟩

end Blocks

/-- B's two planar readings are equivalent: the full one follows from the block one by splitting a
finitely supported tensor into its degree parts (`Hpl` preserves the degree, `Hpl_blkD`). -/
theorem B_plane_of_block :
    (type_of% @ReaderLB.reading_cor_plane_block) → (type_of% @ReaderLB.reading_cor_plane) := by
  intro hB N hN ψ hfin hψ
  rw [ipPl_split hfin, ipPl_split hfin]
  simp only [← Hpl_blkD]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.re_sum]
  exact Finset.sum_nonneg fun L _ => hB N hN L _ (blkD_antisymm hψ) (blkD_deg L ψ) (blkD_box L ψ)

theorem B_block_of_plane :
    (type_of% @ReaderLB.reading_cor_plane) → (type_of% @ReaderLB.reading_cor_plane_block) := by
  intro hP N hN L ψ hψ _ h2
  exact hP N hN ψ (finite_of_box h2) hψ

theorem B_plane_iff_block :
    (type_of% @ReaderLB.reading_cor_plane) ↔ (type_of% @ReaderLB.reading_cor_plane_block) :=
  ⟨B_block_of_plane, B_plane_of_block⟩

/-- OpenAI's frozen planar statement implies reader B's full planar reading. -/
theorem B_plane : (type_of% @OAI.Laughlin.planar_gap) → (type_of% @ReaderLB.reading_cor_plane) :=
  fun hF => B_plane_of_block (B_plane_block hF)

/-! ## Converse: reader B's block reading implies the frozen statement -/

section Converse

variable {N Q : ℕ}

/-- Extension by zero of a finite-mode tensor to `ℕ`-valued configurations. -/
noncomputable def extN (Q : ℕ) (f : State N Q) : ReaderLB.TensPl N :=
  fun z => if h : ∀ i, z i ≤ Q then f (fun i => ⟨z i, Nat.lt_succ_of_le (h i)⟩) else 0

theorem extN_emb (f : State N Q) (a : Fin N → Fin (Q + 1)) : extN Q f (emb a) = f a := by
  unfold extN; rw [dite_eq_left (fun i => (Nat.le_of_lt_succ (a i).isLt : emb a i ≤ Q))]; rfl

theorem extN_antisymm {f : State N Q} (hf : Antisymmetric f) : ReaderLB.IsAntisymmPl (extN Q f) := by
  have hsw : ∀ (i j : Fin N), i ≠ j → ∀ z, extN Q f (z ∘ Equiv.swap i j) = -extN Q f z := by
    intro i j hij z
    unfold extN
    by_cases h : ∀ k, z k ≤ Q
    · have h' : ∀ k, (z ∘ Equiv.swap i j) k ≤ Q := fun k => h _
      rw [dite_eq_left h', dite_eq_left h]
      exact hf i j hij (fun k => ⟨z k, Nat.lt_succ_of_le (h k)⟩)
    · have h' : ¬ ∀ k, (z ∘ Equiv.swap i j) k ≤ Q := fun h'' => h (fun k => by
        have := h'' (Equiv.swap i j k); simpa [Function.comp] using this)
      rw [dite_eq_right h', dite_eq_right h, neg_zero]
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro a; simp
  | swap_mul g x y hxy ih =>
    intro a
    rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    have : a ∘ ⇑(Equiv.swap x y * g) = (a ∘ ⇑(Equiv.swap x y)) ∘ ⇑g := by
      rw [Equiv.Perm.coe_mul]; rfl
    rw [this, ih, hsw x y hxy]; push_cast; ring

theorem extN_deg {L : ℕ} {φ : {S : Finset (Fin (L + 1)) // S.card = N} → ℂ}
    (hφ : TargetO.LaughlinPlanar.Supp N L (extF φ)) : Deg L (extN L (psiOf φ)) := by
  intro z hz
  unfold extN at hz
  split_ifs at hz with h
  · set a : Fin N → Fin (L + 1) := fun i => ⟨z i, Nat.lt_succ_of_le (h i)⟩ with ha
    have h1 : extF φ (univ.image a) ≠ 0 := by
      intro h0; apply hz; unfold psiOf; rw [h0, mul_zero]
    have hc := card_of_extF_ne φ h1
    have hinj := injective_of_card_image a hc
    have hw : TargetO.LaughlinPlanar.wt (univ.image a) = L := by
      by_contra hw; exact h1 (hφ _ (fun h' => hw h'.2))
    unfold TargetO.LaughlinPlanar.wt at hw
    rw [Finset.sum_image (fun x _ y _ hxy => hinj hxy)] at hw
    exact hw
  · exact absurd rfl hz

end Converse

theorem block_ineq_of_B (hB : type_of% @ReaderLB.reading_cor_plane_block) (N L : ℕ)
    {x : Finset (Fin (L + 1)) → ℂ} (hx : TargetO.LaughlinPlanar.Supp N L x) :
    OAI.Laughlin.gammaStar * OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x ≤
      OAI.Laughlin.Planar.squareNorm L (OAI.Laughlin.Planar.planarHamiltonian L) x := by
  by_cases hN : 2 ≤ N
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
    set φ : {S : Finset (Fin (L + 1)) // S.card = n + 2} → ℂ := fun S => x S.1 with hφdef
    have hxe : extF φ = x := by
      funext T; unfold extF; split_ifs with h
      · rfl
      · exact (hx T (fun h' => h h'.1)).symm
    have hsφ : TargetO.LaughlinPlanar.Supp (n + 2) L (extF φ) := by rw [hxe]; exact hx
    set ψ := extN L (psiOf φ) with hψdef
    have hd : Deg L ψ := extN_deg hsφ
    have hanti : ReaderLB.IsAntisymmPl ψ := extN_antisymm (psiOf_antisymm φ)
    have h := hB (n + 2) (by omega) L ψ hanti (fun z hz => by by_contra h0; exact hz (hd z h0))
      (box_of_deg hd)
    have hr : restr L ψ = psiOf φ := funext fun a => extN_emb _ a
    have hfun : (fun S : {S : Finset (Fin (L + 1)) // S.card = n + 2} =>
        restr L ψ (S.1.orderEmbOfFin S.2)) = φ := by
      funext S; rw [hr]; unfold psiOf
      rw [eps_sorted, one_mul, Finset.image_orderEmbOfFin_univ, extF_val]
    rw [gammaStar_eq, block_val hanti hd, Complex.ofReal_re, hfun, hxe] at h
    have hf : (0 : ℝ) < ((n + 2).factorial : ℝ) := by positivity
    have := (mul_nonneg_iff_of_pos_left hf).1 h
    linarith
  · have hE : OAI.Laughlin.Planar.pairEnergy L (OAI.Laughlin.Planar.planarPairMatrix L) x = 0 := by
      rw [TargetO.LaughlinPlanar.energy_eq hx]
      refine Finset.sum_eq_zero fun m _ => ?_
      rw [TargetO.LaughlinPlanar.shift_kill_card (TargetO.LaughlinPlanar.Bm_shift L m) (by omega) hx]
      simp
    rw [hE, mul_zero]
    exact TargetO.LaughlinPlanar.squareNorm_nonneg _ _ _

/-- Reader B's block reading implies OpenAI's frozen planar statement. -/
theorem B_plane_block_mpr :
    (type_of% @ReaderLB.reading_cor_plane_block) → (type_of% @OAI.Laughlin.planar_gap) := by
  intro hB N ψ
  unfold OAI.Laughlin.Planar.fullEnergy OAI.Laughlin.Planar.fullSquareNorm
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun L => ?_
  rw [← ENNReal.ofReal_mul TargetO.LaughlinPlanar.gammaStar_nonneg]
  exact ENNReal.ofReal_le_ofReal
    (block_ineq_of_B hB N L (TargetO.LaughlinPlanar.supp_of_homogeneous ψ L))

theorem B_plane_block_iff :
    (type_of% @OAI.Laughlin.planar_gap) ↔ (type_of% @ReaderLB.reading_cor_plane_block) :=
  ⟨B_plane_block, B_plane_block_mpr⟩

theorem B_plane_iff :
    (type_of% @OAI.Laughlin.planar_gap) ↔ (type_of% @ReaderLB.reading_cor_plane) :=
  ⟨B_plane, fun h => B_plane_block_mpr (B_block_of_plane h)⟩

end TargetO.LaughlinPlanarB

#print axioms TargetO.LaughlinPlanarB.B_plane_block
#print axioms TargetO.LaughlinPlanarB.B_plane
#print axioms TargetO.LaughlinPlanarB.B_plane_block_mpr
#print axioms TargetO.LaughlinPlanarB.B_plane_block_iff
#print axioms TargetO.LaughlinPlanarB.B_plane_iff
#print axioms TargetO.LaughlinPlanarB.B_plane_iff_block
