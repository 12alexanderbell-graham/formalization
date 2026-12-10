-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-03T1428Z/O/epni/ortho/OutputEnergy.lean with the comparator challenge import replaced by OpenAI's library
-- module OAI.InformationTheory.PhotonNumber.Inequality (which restates the challenge's declarations) and earlier
-- closure imports replaced by their library-environment copies (Closure.X -> Closure.XLib), so that library
-- theorems can be used alongside (a module cannot import both).
import OAI.InformationTheory.PhotonNumber.Inequality
import Closure.EpniOrthoLib

namespace EpniOrtho

open OAI.EntropyPhotonNumber Finset
open scoped ComplexOrder

noncomputable section

/-- Verbatim copy of `EpniClosure.OutputFiniteEnergy` (run 0828Z, `Closure.lean` line ~415). -/
def OutputFiniteEnergy : Prop :=
  ∀ (n : ℕ) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → ∀ (SA SB SC : State n),
    FiniteEnergy SA → FiniteEnergy SB → IsBeamSplitterOutput η SA SB SC → FiniteEnergy SC

theorem diag_nonneg {n : ℕ} (S : State n) (k : NumberIndex n) : 0 ≤ (entry S.op k k).re :=
  S.positive.re_inner_nonneg_right (numberKet k)

/-- The finite box `{k | k ≤ m}` (componentwise). -/
def box {n : ℕ} (m : NumberIndex n) : Finset (NumberIndex n) :=
  Fintype.piFinset fun j => range (m j + 1)

lemma mem_box {n : ℕ} {m k : NumberIndex n} : k ∈ box m ↔ ∀ j, k j ≤ m j := by
  simp only [box, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]

/-- **Open step 1** (positivity): each diagonal output block has nonnegative real part.
It is `⟨v, (ρA ⊗ ρB) v⟩` for the finite real vector `v_a = beamCoefficient η k e (splitLeft a)
(splitRight a)` (Schur product theorem on the finite principal sections of `ρA`, `ρB`). -/
def OutputBlockNonneg : Prop :=
  ∀ (n : ℕ) (η : ℝ) (ρA ρB : State n) (k e : NumberIndex n),
    0 ≤ (outputBlock η ρA ρB k k e).re

/-- **Open step 2** (sector sum): in the sector of fixed per-mode total `m = k + e`, the
diagonal output blocks sum to the input diagonal convolution. This is the per-mode
orthonormality `EpniOrtho.oneMode_orthonormal` (file `Ortho.lean`) applied mode by mode
(`Finset.prod_univ_sum`), plus reality of the diagonals of positive operators. -/
def SectorSum : Prop :=
  ∀ (n : ℕ) (η : ℝ), η ∈ Set.Icc (0 : ℝ) 1 → ∀ (ρA ρB : State n) (m : NumberIndex n),
    ∑ k ∈ box m, (outputBlock η ρA ρB k k (m - k)).re
      = ∑ x ∈ box m, (entry ρA.op x x).re * (entry ρB.op (m - x) (m - x)).re

lemma sum_sigma_box {n : ℕ} (M : Finset (NumberIndex n))
    (h : NumberIndex n × NumberIndex n → ℝ) :
    ∑ m ∈ M, ∑ k ∈ box m, h (k, m - k)
      = ∑ p ∈ (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2)), h p := by
  rw [sum_image, sum_sigma]
  rintro ⟨m, k⟩ hq ⟨m', k'⟩ hq' e
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_box] at hq hq'
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, e2⟩ := e
  have : m = m' := by
    funext j
    have h1 := congrFun e2 j
    have h2 := hq.2 j
    have h3 := hq'.2 j
    simp only [Pi.sub_apply] at h1
    omega
  subst this
  rfl

lemma totalNumber_split {n : ℕ} {m k : NumberIndex n} (hk : k ∈ box m) :
    (totalNumber k : ℝ) + totalNumber (m - k) = totalNumber m := by
  have hk' := mem_box.1 hk
  have : totalNumber k + totalNumber (m - k) = totalNumber m := by
    unfold totalNumber
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := hk' j
    simp only [Pi.sub_apply]
    omega
  exact_mod_cast this

/-- `OutputFiniteEnergy` modulo the two named finite facts. -/
theorem outputFiniteEnergy_of (hpos : OutputBlockNonneg) (hsec : SectorSum) :
    OutputFiniteEnergy := by
  intro n η hη SA SB SC hA hB hC
  let a : NumberIndex n → ℝ := fun x => (entry SA.op x x).re
  let b : NumberIndex n → ℝ := fun x => (entry SB.op x x).re
  let O : NumberIndex n → NumberIndex n → ℝ := fun k e => (outputBlock η SA SB k k e).re
  let tn : NumberIndex n → ℝ := fun x => (totalNumber x : ℝ)
  have ha0 : ∀ x, 0 ≤ a x := fun x => diag_nonneg SA x
  have hb0 : ∀ x, 0 ≤ b x := fun x => diag_nonneg SB x
  have hO0 : ∀ k e, 0 ≤ O k e := fun k e => hpos n η SA SB k e
  have htn : ∀ x, 0 ≤ tn x := fun x => Nat.cast_nonneg _
  have hO : ∀ k, HasSum (fun e => O k e) (entry SC.op k k).re := fun k => Complex.hasSum_re (hC k k)
  set EA := ∑' x, tn x * a x with hEA
  set EB := ∑' x, tn x * b x with hEB
  have hpA : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, tn x * a x ≤ EA := fun X =>
    hA.sum_le_tsum X (fun x _ => mul_nonneg (htn x) (ha0 x))
  have hpB : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, tn x * b x ≤ EB := fun X =>
    hB.sum_le_tsum X (fun x _ => mul_nonneg (htn x) (hb0 x))
  have h1A : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, a x ≤ 1 := fun X =>
    sum_le_hasSum X (fun x _ => ha0 x) SA.trace_one
  have h1B : ∀ X : Finset (NumberIndex n), ∑ x ∈ X, b x ≤ 1 := fun X =>
    sum_le_hasSum X (fun x _ => hb0 x) SB.trace_one
  have hEA0 : 0 ≤ EA := tsum_nonneg fun x => mul_nonneg (htn x) (ha0 x)
  unfold FiniteEnergy
  refine summable_of_sum_le (c := EA + EB)
    (fun k => mul_nonneg (Nat.cast_nonneg _) (diag_nonneg SC k)) ?_
  intro F
  have hsum : HasSum (fun e => ∑ k ∈ F, tn k * O k e)
      (∑ k ∈ F, (totalNumber k : ℝ) * (entry SC.op k k).re) :=
    hasSum_sum fun k _ => (hO k).mul_left _
  refine hasSum_le_of_sum_le hsum ?_
  intro G
  let M : Finset (NumberIndex n) := (F ×ˢ G).image fun p => p.1 + p.2
  let X : Finset (NumberIndex n) := M.biUnion fun m => box m
  let S := (M.sigma fun m => box m).image (fun q => (q.2, q.1 - q.2))
  have hsub : F ×ˢ G ⊆ S := by
    intro p hp
    refine mem_image.2 ⟨⟨p.1 + p.2, p.1⟩, ?_, ?_⟩
    · refine mem_sigma.2 ⟨mem_image.2 ⟨p, hp, rfl⟩, mem_box.2 fun j => ?_⟩
      simp only [Pi.add_apply]
      omega
    · refine Prod.ext rfl ?_
      funext j
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
  have hsub2 : S ⊆ X ×ˢ X := by
    intro p hp
    obtain ⟨⟨m, k⟩, hq, rfl⟩ := mem_image.1 hp
    obtain ⟨hm, hk⟩ := mem_sigma.1 hq
    refine mem_product.2 ⟨mem_biUnion.2 ⟨m, hm, hk⟩, mem_biUnion.2 ⟨m, hm, mem_box.2 fun j => ?_⟩⟩
    simp only [Pi.sub_apply]
    omega
  calc ∑ e ∈ G, ∑ k ∈ F, tn k * O k e
      = ∑ p ∈ F ×ˢ G, tn p.1 * O p.1 p.2 := by rw [sum_comm, sum_product]
    _ ≤ ∑ p ∈ F ×ˢ G, (tn p.1 + tn p.2) * O p.1 p.2 :=
        sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (htn _)) (hO0 _ _)
    _ ≤ ∑ p ∈ S, (tn p.1 + tn p.2) * O p.1 p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ =>
          mul_nonneg (add_nonneg (htn _) (htn _)) (hO0 _ _)
    _ = ∑ m ∈ M, ∑ k ∈ box m, (tn k + tn (m - k)) * O k (m - k) :=
        (sum_sigma_box M fun p => (tn p.1 + tn p.2) * O p.1 p.2).symm
    _ = ∑ m ∈ M, tn m * ∑ k ∈ box m, O k (m - k) := by
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [totalNumber_split hk]
    _ = ∑ m ∈ M, tn m * ∑ x ∈ box m, a x * b (m - x) := by
        refine sum_congr rfl fun m _ => ?_
        rw [hsec n η hη SA SB m]
    _ = ∑ m ∈ M, ∑ x ∈ box m, (tn x + tn (m - x)) * (a x * b (m - x)) := by
        refine sum_congr rfl fun m _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        rw [totalNumber_split hk]
    _ = ∑ p ∈ S, (tn p.1 + tn p.2) * (a p.1 * b p.2) :=
        sum_sigma_box M fun p => (tn p.1 + tn p.2) * (a p.1 * b p.2)
    _ ≤ ∑ p ∈ X ×ˢ X, (tn p.1 + tn p.2) * (a p.1 * b p.2) :=
        sum_le_sum_of_subset_of_nonneg hsub2 fun p _ _ =>
          mul_nonneg (add_nonneg (htn _) (htn _)) (mul_nonneg (ha0 _) (hb0 _))
    _ = (∑ x ∈ X, tn x * a x) * (∑ y ∈ X, b y) + (∑ x ∈ X, a x) * (∑ y ∈ X, tn y * b y) := by
        rw [sum_product, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun y _ => ?_
        ring
    _ ≤ EA * 1 + 1 * EB :=
        add_le_add (mul_le_mul (hpA X) (h1B X) (sum_nonneg fun y _ => hb0 y) hEA0)
          (mul_le_mul (h1A X) (hpB X) (sum_nonneg fun y _ => mul_nonneg (htn y) (hb0 y))
            zero_le_one)
    _ = EA + EB := by ring

/-! ## The sector sum from the per-mode orthonormality -/

lemma splitRight_eq {n : ℕ} {k e : NumberIndex n} (a : SectorSplit k e) :
    splitRight a = k + e - splitLeft a := by
  funext j; rfl

lemma sum_sectorSplit {n : ℕ} (k e : NumberIndex n) (g : NumberIndex n → ℂ) :
    ∑ a : SectorSplit k e, g (splitLeft a) = ∑ x ∈ box (k + e), g x := by
  refine Finset.sum_bij' (fun a _ => splitLeft a)
    (fun x hx => fun j => ⟨x j, by have := mem_box.1 hx j; simp only [Pi.add_apply] at this; omega⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro a _
    refine mem_box.2 fun j => ?_
    have := (a j).isLt
    simp only [splitLeft, Pi.add_apply]
    omega
  · intro x _; exact mem_univ _
  · intro a _; funext j; rfl
  · intro x _; funext j; rfl
  · intro a _; rfl

lemma outputBlock_box {n : ℕ} (η : ℝ) (ρA ρB : State n) (k l e : NumberIndex n) :
    outputBlock η ρA ρB k l e =
      ∑ x ∈ box (k + e), ∑ y ∈ box (l + e),
        (beamCoefficient η k e x (k + e - x) : ℂ) * entry ρA.op x y *
          entry ρB.op (k + e - x) (l + e - y) * (beamCoefficient η l e y (l + e - y) : ℂ) := by
  unfold outputBlock
  simp only [splitRight_eq]
  rw [← sum_sectorSplit k e]
  refine sum_congr rfl fun a _ => ?_
  exact sum_sectorSplit l e (fun y => (beamCoefficient η k e (splitLeft a) (k + e - splitLeft a) : ℂ) *
    entry ρA.op (splitLeft a) y * entry ρB.op (k + e - splitLeft a) (l + e - y) *
    (beamCoefficient η l e y (l + e - y) : ℂ))

lemma beam_orth {n : ℕ} (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) (m x y : NumberIndex n)
    (hx : x ∈ box m) (hy : y ∈ box m) :
    ∑ k ∈ box m, beamCoefficient η k (m - k) x (m - x) * beamCoefficient η k (m - k) y (m - y)
      = if x = y then 1 else 0 := by
  have hx' := mem_box.1 hx
  have hy' := mem_box.1 hy
  unfold beamCoefficient
  simp only [← prod_mul_distrib, Pi.sub_apply]
  have := Finset.prod_univ_sum (t := fun j => range (m j + 1))
    (f := fun j t => oneModeBeamCoefficient η t (m j - t) (x j) (m j - x j) *
      oneModeBeamCoefficient η t (m j - t) (y j) (m j - y j))
  rw [box, ← this]
  rw [prod_congr rfl fun j _ => oneMode_orthonormal η h0 h1 (m j) (x j) (y j) (hx' j) (hy' j)]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact prod_eq_zero (mem_univ j) (if_neg hj)

theorem diag_im {n : ℕ} (S : State n) (x : NumberIndex n) : (entry S.op x x).im = 0 :=
  ((Complex.nonneg_iff.1 (S.positive.inner_nonneg_right (numberKet x))).2).symm

theorem sectorSum : SectorSum := by
  intro n η hη ρA ρB m
  have hk : ∀ k ∈ box m, k + (m - k) = m := by
    intro k hk
    have := mem_box.1 hk
    funext j
    have := this j
    simp only [Pi.add_apply, Pi.sub_apply]
    omega
  have hc : ∑ k ∈ box m, outputBlock η ρA ρB k k (m - k)
      = ∑ x ∈ box m, entry ρA.op x x * entry ρB.op (m - x) (m - x) := by
    calc ∑ k ∈ box m, outputBlock η ρA ρB k k (m - k)
        = ∑ k ∈ box m, ∑ x ∈ box m, ∑ y ∈ box m,
            (beamCoefficient η k (m - k) x (m - x) : ℂ) * entry ρA.op x y *
              entry ρB.op (m - x) (m - y) * (beamCoefficient η k (m - k) y (m - y) : ℂ) := by
          refine sum_congr rfl fun k hk' => ?_
          rw [outputBlock_box, hk k hk']
      _ = ∑ x ∈ box m, ∑ y ∈ box m, entry ρA.op x y * entry ρB.op (m - x) (m - y) *
            ((∑ k ∈ box m, beamCoefficient η k (m - k) x (m - x) *
              beamCoefficient η k (m - k) y (m - y) : ℝ) : ℂ) := by
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun y _ => ?_
          push_cast
          rw [mul_sum]
          refine sum_congr rfl fun k _ => ?_
          ring
      _ = ∑ x ∈ box m, ∑ y ∈ box m, entry ρA.op x y * entry ρB.op (m - x) (m - y) *
            ((if x = y then 1 else 0 : ℝ) : ℂ) := by
          refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
          rw [beam_orth η hη.1 hη.2 m x y hx hy]
      _ = ∑ x ∈ box m, entry ρA.op x x * entry ρB.op (m - x) (m - x) := by
          refine sum_congr rfl fun x hx => ?_
          rw [sum_eq_single x (fun y _ hyx => by rw [if_neg (Ne.symm hyx)]; simp)
            (fun hx' => absurd hx hx'), if_pos rfl, Complex.ofReal_one, mul_one]
  rw [← Complex.re_sum, hc, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.mul_re, diag_im ρA x, diag_im ρB (m - x)]
  ring

/-- **`OutputFiniteEnergy` modulo the positivity of the diagonal output blocks.** -/
theorem outputFiniteEnergy_of_nonneg (hpos : OutputBlockNonneg) : OutputFiniteEnergy :=
  outputFiniteEnergy_of hpos sectorSum

/-! ## Positivity of the diagonal output blocks (Schur product theorem) -/

lemma kernel_posSemidef {n : ℕ} {I : Type*} [Fintype I] (T : Fock n →L[ℂ] Fock n)
    (hT : T.IsPositive) (f : I → NumberIndex n) :
    (Matrix.of fun a b => entry T (f a) (f b)).PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext a b
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, entry]
    rw [show star (inner ℂ (numberKet (f b)) (T (numberKet (f a))))
        = inner ℂ (T (numberKet (f a))) (numberKet (f b)) from inner_conj_symm _ _,
      hT.inner_left_eq_inner_right]
  · have hw := hT.inner_nonneg_right (∑ b, x b • numberKet (f b))
    convert hw using 1
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, entry, map_sum, map_smul, inner_sum,
      sum_inner, inner_smul_left, inner_smul_right, mul_sum, Pi.star_apply]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [Complex.star_def]
    ring

theorem outputBlockNonneg : OutputBlockNonneg := by
  intro n η ρA ρB k e
  classical
  let P : Matrix (SectorSplit k e) (SectorSplit k e) ℂ :=
    Matrix.of fun a b => entry ρA.op (splitLeft a) (splitLeft b)
  let Q : Matrix (SectorSplit k e) (SectorSplit k e) ℂ :=
    Matrix.of fun a b => entry ρB.op (splitRight a) (splitRight b)
  let v : SectorSplit k e → ℂ := fun a => (beamCoefficient η k e (splitLeft a) (splitRight a) : ℂ)
  have hPQ : (Matrix.hadamard P Q).PosSemidef :=
    (kernel_posSemidef ρA.op ρA.positive (splitLeft (k := k) (e := e))).hadamard
      (kernel_posSemidef ρB.op ρB.positive (splitRight (k := k) (e := e)))
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.1 hPQ).2 v
  have heq : dotProduct (star v) (Matrix.mulVec (Matrix.hadamard P Q) v)
      = outputBlock η ρA ρB k k e := by
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.of_apply, outputBlock,
      Pi.star_apply, v, P, Q, Complex.star_def, Complex.conj_ofReal, mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  rw [← heq]
  exact (Complex.nonneg_iff.1 h).1

/-- **`OutputFiniteEnergy`, unconditionally.** -/
theorem outputFiniteEnergy : OutputFiniteEnergy :=
  outputFiniteEnergy_of_nonneg outputBlockNonneg

end

end EpniOrtho

#print axioms EpniOrtho.outputFiniteEnergy_of
#print axioms EpniOrtho.sectorSum
#print axioms EpniOrtho.outputFiniteEnergy_of_nonneg
#print axioms EpniOrtho.outputBlockNonneg
#print axioms EpniOrtho.outputFiniteEnergy
