import Closure.Bridge4Gauss

/-! # A5 paper 4 bridges: the advantage of a test on LWE (writer W4)

`lwe_A`, `lwe_B`: the frozen advantage of the readers' oracles, seen as frozen tests, is the readers' advantage.
The acceptance probability of a test under a law `P` on a finite type is `∑ₓ P x · (oracle value)`; the frozen LWE
law is expanded into sums over the secret, the matrix and the error vector, and the readers' sums (over
representatives in `range q`, resp. over `Fin q`) are reindexed by `ZMod.val`. -/

open QL QL.Common QL.Euclid QL.P04

namespace Bridge4

namespace LweAux

open scoped ENNReal
open Finset

/-! ## Expectations under a PMF on a finite type -/

/-- The expectation of a real function under a law on a finite type. -/
noncomputable def ex {X : Type} [Fintype X] (P : PMF X) (g : X → ℝ) : ℝ := ∑ x, (P x).toReal * g x

lemma ex_bind {X Y : Type} [Fintype X] [Fintype Y] (P : PMF X) (K : X → PMF Y) (g : Y → ℝ) :
    ex (P.bind K) g = ∑ x, (P x).toReal * ex (K x) g := by
  unfold ex
  have h : ∀ y, (P.bind K y).toReal = ∑ x, (P x).toReal * (K x y).toReal := fun y => by
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp only [ENNReal.toReal_mul]
  simp only [h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

lemma ex_pure {X : Type} [Fintype X] [DecidableEq X] (a : X) (g : X → ℝ) : ex (PMF.pure a) g = g a := by
  unfold ex
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hb
    simp [PMF.pure_apply, hb]
  · simp

lemma ex_map {X Y : Type} [Fintype X] [Fintype Y] (P : PMF X) (f : X → Y) (g : Y → ℝ) :
    ex (P.map f) g = ex P (fun x => g (f x)) := by
  classical
  rw [← PMF.bind_pure_comp, ex_bind]
  simp only [Function.comp_apply, ex_pure]
  rfl

lemma unif_toReal (X : Type) [Fintype X] [Nonempty X] (x : X) :
    ((PMF.uniformOfFintype X) x).toReal = (Fintype.card X : ℝ)⁻¹ := by
  simp [PMF.uniformOfFintype_apply]

lemma clampP_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ((clampP x : NNReal) : ℝ) = x := by
  unfold clampP
  rw [min_eq_left (Real.toNNReal_le_one.mpr h1)]
  exact Real.coe_toNNReal _ h0

/-- The acceptance probability of a test `x ↦ Bernoulli(f x)` with `f ∈ [0,1]`. -/
lemma accept_eq {X : Type} [Fintype X] (P : PMF X) (D : X → PMF Bool) (f : X → ℝ)
    (hD : ∀ x, D x = PMF.bernoulli (clampP (f x)) (clampP_le_one _))
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    Cryptography.acceptProbability (P.bind D) = ex P f := by
  unfold Cryptography.acceptProbability PMF.prob ex
  rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ENNReal.toReal_mul, hD x, PMF.bernoulli_apply]
  simp only [Bool.cond_true, ENNReal.coe_toReal]
  rw [clampP_eq (h0 x) (h1 x)]

/-! ## Cardinalities -/

lemma card_vec (k q : ℕ) [NeZero q] : (Fintype.card (Fin k → ZMod q) : ℝ) = (q : ℝ) ^ k := by
  simp

lemma card_mat (m k q : ℕ) [NeZero q] :
    (Fintype.card (Matrix (Fin m) (Fin k) (ZMod q)) : ℝ) = (q : ℝ) ^ (m * k) := by
  have h : Fintype.card (Matrix (Fin m) (Fin k) (ZMod q)) = Fintype.card (Fin m → Fin k → ZMod q) :=
    Fintype.card_congr (Equiv.refl _)
  rw [h]
  simp
  ring

lemma card_samples (m k q : ℕ) [NeZero q] :
    (Fintype.card (Samples (ZMod q) (ZMod q) m k) : ℝ) = (q : ℝ) ^ (m * (k + 1)) := by
  rw [Fintype.card_prod, Nat.cast_mul, card_mat, card_vec, mul_add, mul_one, pow_add]

/-! ## The frozen laws, expanded -/

lemma ex_lwe (k m q : ℕ) [NeZero q] (α : ℝ) (f : Samples (ZMod q) (ZMod q) m k → ℝ) :
    ex (lweRounded k m q α) f =
      ∑ s : Fin k → ZMod q, ∑ A : Matrix (Fin m) (Fin k) (ZMod q), ∑ e : Fin m → ZMod q,
        ((q : ℝ) ^ k)⁻¹ * ((q : ℝ) ^ (m * k))⁻¹ *
          (errors q m (floorLaw (α * q) (1 / 2)) e).toReal * f (A, Matrix.mulVec A s + e) := by
  unfold lweRounded lweSamples lweSamplesAt
  rw [ex_bind]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [ex_bind, unif_toReal, card_vec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [ex_map, unif_toReal, card_mat]
  unfold ex
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  ring

lemma ex_unif (k m q : ℕ) [NeZero q] (f : Samples (ZMod q) (ZMod q) m k → ℝ) :
    ex (PMF.uniformOfFintype (Samples (ZMod q) (ZMod q) m k)) f =
      ∑ A : Matrix (Fin m) (Fin k) (ZMod q), ∑ b : Fin m → ZMod q,
        ((q : ℝ) ^ (m * (k + 1)))⁻¹ * f (A, b) := by
  unfold ex
  simp only [unif_toReal, card_samples]
  rw [Fintype.sum_prod_type]

lemma pi_apply {ι : Type} [Fintype ι] {α : ι → Type} (μ : ∀ i, PMF (α i)) (x : ∀ i, α i) :
    PMF.pi μ x = ∏ i, μ i (x i) := rfl

lemma errors_A (m q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (e : Fin m → ZMod q) :
    (errors q m (floorLaw s (1 / 2)) e).toReal = ∏ i, ReaderLat4A.roundedGaussMod q s (e i).val := by
  unfold errors iid
  rw [pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => gauss_A q s hs (e i)

lemma errors_B (m q : ℕ) [NeZero q] (s : ℝ) (hs : 0 < s) (e : Fin m → ZMod q) :
    (errors q m (floorLaw s (1 / 2)) e).toReal = ∏ i, ReaderLat4B.errWeight q s (e i).val := by
  unfold errors iid
  rw [pi_apply, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ => gauss_B q s hs (e i)

lemma val_mulVec_add {m k q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin k) (ZMod q)) (s : Fin k → ZMod q)
    (e : Fin m → ZMod q) (i : Fin m) :
    ((Matrix.mulVec A s + e) i).val = (∑ j, (A i j).val * (s j).val + (e i).val) % q := by
  rw [← ZMod.val_natCast]
  congr 1
  simp only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val, Pi.add_apply, Matrix.mulVec,
    dotProduct]

/-! ## Reindexing: representatives `range q` (reader A), `Fin q` (reader B) -/

lemma piFinset_univ_image {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq β]
    (φ : α → β) :
    Fintype.piFinset (fun _ : ι => Finset.univ.image φ) =
      Finset.univ.image (fun x : ι → α => fun i => φ (x i)) := by
  ext y
  simp only [Fintype.mem_piFinset, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨fun i => (h i).choose, funext fun i => (h i).choose_spec⟩
  · rintro ⟨x, rfl⟩ i
    exact ⟨x i, rfl⟩

lemma sum_piFinset_image {ι α β : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq β]
    (φ : α → β) (hφ : Function.Injective φ) (F : (ι → β) → ℝ) :
    ∑ y ∈ Fintype.piFinset (fun _ : ι => Finset.univ.image φ), F y = ∑ x : ι → α, F (fun i => φ (x i)) := by
  rw [piFinset_univ_image, Finset.sum_image]
  intro x _ x' _ h
  funext i
  exact hφ (congrFun h i)

lemma range_eq_image (q : ℕ) [NeZero q] : Finset.range q = Finset.univ.image (fun z : ZMod q => z.val) := by
  ext a
  simp only [Finset.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro h
    exact ⟨a, ZMod.val_cast_of_lt h⟩
  · rintro ⟨z, rfl⟩
    exact z.val_lt

lemma vecs_eq_image (k q : ℕ) [NeZero q] :
    ReaderLat4A.vecs k q = Finset.univ.image (fun x : Fin k → ZMod q => fun i => (x i).val) := by
  rw [ReaderLat4A.vecs, range_eq_image, piFinset_univ_image]

lemma sum_vecs (k q : ℕ) [NeZero q] (F : (Fin k → ℕ) → ℝ) :
    ∑ y ∈ ReaderLat4A.vecs k q, F y = ∑ x : Fin k → ZMod q, F (fun i => (x i).val) := by
  rw [ReaderLat4A.vecs, range_eq_image]
  exact sum_piFinset_image _ (ZMod.val_injective q) F

lemma sum_mats (m k q : ℕ) [NeZero q] (F : (Fin m → Fin k → ℕ) → ℝ) :
    ∑ y ∈ ReaderLat4A.mats m k q, F y =
      ∑ A : Matrix (Fin m) (Fin k) (ZMod q), F (fun i j => (A i j).val) := by
  rw [ReaderLat4A.mats, vecs_eq_image]
  refine (sum_piFinset_image (fun x : Fin k → ZMod q => fun i => (x i).val) ?_ F).trans rfl
  intro x x' h
  funext i
  exact ZMod.val_injective q (congrFun h i)

/-- `ZMod q ≃ Fin q` by the representative. -/
def zfin (q : ℕ) [NeZero q] : ZMod q ≃ Fin q where
  toFun z := ⟨z.val, z.val_lt⟩
  invFun i := (i.val : ZMod q)
  left_inv z := ZMod.natCast_zmod_val z
  right_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)

lemma sum_fin_vec (k q : ℕ) [NeZero q] (F : (Fin k → Fin q) → ℝ) :
    ∑ x : Fin k → Fin q, F x = ∑ x : Fin k → ZMod q, F (fun i => ⟨(x i).val, (x i).val_lt⟩) :=
  (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin k => zfin q) _ _ fun _ => rfl).symm

lemma sum_fin_mat (m k q : ℕ) [NeZero q] (F : (Fin m → Fin k → Fin q) → ℝ) :
    ∑ x : Fin m → Fin k → Fin q, F x =
      ∑ A : Matrix (Fin m) (Fin k) (ZMod q), F (fun i j => ⟨(A i j).val, (A i j).val_lt⟩) :=
  (Fintype.sum_equiv (Equiv.piCongrRight fun _ : Fin m => Equiv.piCongrRight fun _ : Fin k => zfin q)
    _ _ fun _ => rfl).symm

/-! ## The four acceptance probabilities -/

lemma lweSide_A (n' m q : ℕ) [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4A.StatelessOracle) :
    Cryptography.acceptProbability ((lweRounded n' m q α).bind (testA (n' := n') (m := m) (q := q) O)) =
      ReaderLat4A.lweAccept n' m q α O := by
  have hs : 0 < α * q := mul_pos hα (Nat.cast_pos.mpr (NeZero.pos q))
  rw [accept_eq _ (testA O) (fun x => O.prob (ReaderLat4A.encSamples fun i => (fun j => (x.1 i j).val, (x.2 i).val)))
    (fun _ => rfl) (fun _ => O.prob_nonneg _) (fun _ => O.prob_le_one _), ex_lwe]
  unfold ReaderLat4A.lweAccept
  simp only [sum_vecs, sum_mats]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun e _ => ?_
  rw [errors_A m q _ hs]
  simp only [val_mulVec_add, ReaderLat4A.ip]

lemma unifSide_A (n' m q : ℕ) [NeZero q] (O : ReaderLat4A.StatelessOracle) :
    Cryptography.acceptProbability ((uniformLaw (Samples (ZMod q) (ZMod q) m n')).bind
      (testA (n' := n') (m := m) (q := q) O)) = ReaderLat4A.unifAccept n' m q O := by
  rw [accept_eq _ (testA O) (fun x => O.prob (ReaderLat4A.encSamples fun i => (fun j => (x.1 i j).val, (x.2 i).val)))
    (fun _ => rfl) (fun _ => O.prob_nonneg _) (fun _ => O.prob_le_one _), ex_unif]
  unfold ReaderLat4A.unifAccept
  simp only [sum_vecs, sum_mats]

lemma lweSide_B (n' m q : ℕ) [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4B.StatelessOracle) :
    Cryptography.acceptProbability ((lweRounded n' m q α).bind (testB (n' := n') (m := m) (q := q) O)) =
      ReaderLat4B.lweExp n' m q (α * q) O.acc := by
  have hs : 0 < α * q := mul_pos hα (Nat.cast_pos.mpr (NeZero.pos q))
  rw [accept_eq _ (testB O) (fun x => O.acc (ReaderLat4B.encSamples m n' (fun i j => (x.1 i j).val) fun i => (x.2 i).val))
    (fun _ => rfl) (fun _ => O.nonneg _) (fun _ => O.le_one _), ex_lwe]
  unfold ReaderLat4B.lweExp
  simp only [sum_fin_vec, sum_fin_mat, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun e _ => ?_
  rw [errors_B m q _ hs]
  simp only [val_mulVec_add, one_div]
  ring

lemma unifSide_B (n' m q : ℕ) [NeZero q] (O : ReaderLat4B.StatelessOracle) :
    Cryptography.acceptProbability ((uniformLaw (Samples (ZMod q) (ZMod q) m n')).bind
      (testB (n' := n') (m := m) (q := q) O)) = ReaderLat4B.uniExp n' m q O.acc := by
  rw [accept_eq _ (testB O) (fun x => O.acc (ReaderLat4B.encSamples m n' (fun i j => (x.1 i j).val) fun i => (x.2 i).val))
    (fun _ => rfl) (fun _ => O.nonneg _) (fun _ => O.le_one _), ex_unif]
  unfold ReaderLat4B.uniExp
  simp only [sum_fin_vec, sum_fin_mat, Finset.mul_sum, one_div]

end LweAux

open LweAux

/-! ## 3. The advantage of a test on LWE -/

theorem lwe_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4A.StatelessOracle) :
    (testA (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4A.lweAdvantage n' m q α O := by
  unfold LWETest.advantage Cryptography.testAdvantage Cryptography.signedAdvantage ReaderLat4A.lweAdvantage
  rw [lweSide_A n' m q α hα O, unifSide_A n' m q O]

theorem lwe_B {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4B.StatelessOracle) :
    (testB (n' := n') (m := m) (q := q) O).advantage α = ReaderLat4B.lweAdvantage O.acc n' m q α := by
  unfold LWETest.advantage Cryptography.testAdvantage Cryptography.signedAdvantage ReaderLat4B.lweAdvantage
  rw [lweSide_B n' m q α hα O, unifSide_B n' m q O]

end Bridge4

#print axioms Bridge4.lwe_A
#print axioms Bridge4.lwe_B
