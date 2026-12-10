import Closure.PTFNoiseCore

/-! # Target O, family O72: closures of the three readings of the noise-sensitivity corollary (run 2026-12-10T1028Z).

Each closure takes the frozen statement `OAI.LeanBlast.GotsmanLinial.gotsmanLinialStatement` as a hypothesis and
proves the reader's corollary with the absolute constant `C = 16` (the manuscript's argument gives `8√2`). The bound
itself is `TargetO.PTFNoise.core`, on the frozen cube `Fin n → Bool`; here each reader's noise sensitivity is shown
equal to `noiseCore`: reader A through the cube equivalence `eA` of `Closure.PTF` and flip sets as Boolean flip
patterns, reader B directly, reader C through `cubeCoord` and the change of variables `y = x xor e`. -/

open OAI.LeanBlast.GotsmanLinial TargetO.PTF TargetO.PTFNoise

namespace TargetO.PTFNoise

theorem ite_one_zero_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℝ) else 0) = if Q then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP, if_pos (h.mp hP)]
  · rw [if_neg hP, if_neg (fun hQ => hP (h.mpr hQ))]

/-! ## Reader B -/

theorem noiseB_eq {n : ℕ} (η : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    ReaderB.noiseSens η (fun x => ReaderB.sgn (MvPolynomial.eval (fun i => ReaderB.pm (x i)) p)) =
      noiseCore η (polynomialThreshold p) := by
  unfold ReaderB.noiseSens noiseCore
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ite_one_zero_congr (Q := polynomialThreshold p x ≠
      polynomialThreshold p (fun i => xor (x i) (e i)))]
  · ring
  · rw [sgnB_ne_iff]
    unfold polynomialThreshold
    rw [thresholdSign_ne_iff]
    rfl

theorem closure_B_noise (hF : type_of% @gotsmanLinialStatement) :
    type_of% @ReaderB.readingNoiseSensitivity := by
  refine ⟨16, fun n d _ p hdeg η hη hη2 => ?_⟩
  rw [noiseB_eq]
  exact core hF n d p hdeg η hη hη2

/-! ## Reader A -/

/-- Flip patterns as sets of flipped coordinates. -/
def patternEquiv (n : ℕ) : Cube n ≃ Finset (Fin n) where
  toFun e := Finset.univ.filter (fun i => e i = true)
  invFun S i := decide (i ∈ S)
  left_inv e := by funext i; simp
  right_inv S := by ext i; simp

theorem weightA {n : ℕ} (η : ℝ) (e : Cube n) :
    η ^ (patternEquiv n e).card * (1 - η) ^ (patternEquiv n e)ᶜ.card =
      ∏ i, if e i then η else 1 - η := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  simp only [patternEquiv, Equiv.coe_fn_mk, Finset.compl_filter]

theorem flipSetA {n : ℕ} (x e : Cube n) :
    ReaderA.flipSet (eA n x) (patternEquiv n e) = eA n (fun i => xor (x i) (e i)) := by
  funext i
  simp only [ReaderA.flipSet, patternEquiv, eA, Equiv.coe_fn_mk, Finset.mem_filter,
    Finset.mem_univ, true_and]
  cases x i <;> cases e i <;> simp [TargetO.PTF.toUnits]

theorem noiseA_eq {n : ℕ} (η : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    ReaderA.noiseSensitivity η (fun x => ReaderA.sgn (ReaderA.evalCube P x)) =
      noiseCore η (polynomialThreshold P) := by
  unfold ReaderA.noiseSensitivity noiseCore
  rw [← (eA n).sum_comp]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← (patternEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [weightA, flipSetA]
  congr 1
  apply ite_one_zero_congr
  dsimp only
  rw [evalA, evalA, sgnA_ne_iff]
  unfold polynomialThreshold
  rw [thresholdSign_ne_iff]

theorem closure_A_noise (hF : type_of% @gotsmanLinialStatement) :
    type_of% @ReaderA.readingNoiseSensitivity := by
  refine ⟨16, fun n d _ P hdeg η hη hη2 => ?_⟩
  rw [noiseA_eq]
  exact core hF n d P hdeg η hη hη2

/-! ## Reader C -/

theorem sgnOne_eq (t : ℝ) : ReaderC.sgnOne t = thresholdSign t := by
  unfold ReaderC.sgnOne thresholdSign
  by_cases h : 0 ≤ t <;> simp [h]

theorem cubeCoord_eq_iff {n : ℕ} (x y : Cube n) (i : Fin n) :
    cubeCoord x i = cubeCoord y i ↔ x i = y i := by
  unfold cubeCoord
  cases x i <;> cases y i <;> norm_num

theorem noiseC_eq {n : ℕ} (η : ℝ) (p : MvPolynomial (Fin n) ℝ) :
    ReaderC.noiseSens η (ReaderC.ptfOf p) = noiseCore η (polynomialThreshold p) := by
  unfold ReaderC.noiseSens noiseCore
  have hcard : ((ReaderC.cube n).card : ℝ) = 2 ^ n := by
    rw [cube_eq_image, Finset.card_image_of_injective _ (cubeCoord_injective n)]
    simp
  rw [hcard, cube_eq_image, Finset.sum_image (fun x _ y _ h => cubeCoord_injective n h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_image (fun x _ y _ h => cubeCoord_injective n h)]
  rw [← (xorEquiv x).sum_comp]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hw : (∏ i : Fin n, if cubeCoord x i = cubeCoord (xorEquiv x e) i then 1 - η else η) =
      ∏ i, if e i then η else 1 - η := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [cubeCoord_eq_iff, xorEquiv, Equiv.coe_fn_mk]
    cases x i <;> cases e i <;> simp
  rw [hw]
  congr 1
  apply ite_one_zero_congr
  have hx : xorEquiv x e = fun i => xor (x i) (e i) := funext fun i => Bool.xor_comm _ _
  rw [hx]
  simp only [ReaderC.ptfOf, sgnOne_eq, polynomialThreshold, polynomialValue]

theorem closure_C_noise (hF : type_of% @gotsmanLinialStatement) :
    type_of% @ReaderC.reading_ptf_noise := by
  refine ⟨16, fun n d _ p hdeg η hη hη2 => ?_⟩
  rw [noiseC_eq]
  exact core hF n d p hdeg η hη hη2

end TargetO.PTFNoise

#print axioms TargetO.PTFNoise.closure_A_noise
#print axioms TargetO.PTFNoise.closure_B_noise
#print axioms TargetO.PTFNoise.closure_C_noise
