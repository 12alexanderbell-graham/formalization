import Closure.Bridge4Gauss

/-! # A5 paper 4 bridges: Regev's scheme, the IND-CPA advantage (writer W5)

The frozen advantage `cpaAdvantage` of the adversaries `advA`, `advB` is computed as a finite expectation and
reindexed (elements of `ZMod q` to their representatives by `ZMod.val`) to the readers' sums. -/

open QL QL.Common QL.Euclid QL.P04

namespace Bridge4

open scoped ENNReal Matrix

/-! ## Finite expectations -/

/-- The expectation of `g` under a law on a finite type. -/
noncomputable def ex {X : Type} [Fintype X] (P : PMF X) (g : X → ℝ) : ℝ := ∑ x, (P x).toReal * g x

lemma ex_bind {X Y : Type} [Fintype X] [Fintype Y] (P : PMF X) (K : X → PMF Y) (g : Y → ℝ) :
    ex (P.bind K) g = ex P (fun x => ex (K x) g) := by
  have h : ∀ y, ((P.bind K) y).toReal = ∑ x, (P x).toReal * (K x y).toReal := by
    intro y
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (P.apply_ne_top x) ((K x).apply_ne_top y))]
    simp only [ENNReal.toReal_mul]
  simp only [ex, h, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring

lemma ex_pure {X : Type} [Fintype X] (a : X) (g : X → ℝ) : ex (PMF.pure a) g = g a := by
  classical
  simp only [ex, PMF.pure_apply]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma ex_map {X Y : Type} [Fintype X] [Fintype Y] (P : PMF X) (f : X → Y) (g : Y → ℝ) :
    ex (P.map f) g = ex P (fun x => g (f x)) := by
  rw [← PMF.bind_pure_comp, ex_bind]
  simp [ex_pure]

lemma ex_uniform {X : Type} [Fintype X] [Nonempty X] (g : X → ℝ) :
    ex (PMF.uniformOfFintype X) g = (Fintype.card X : ℝ)⁻¹ * ∑ x, g x := by
  simp [ex, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, Finset.mul_sum]

lemma ex_pi {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type} [∀ i, Fintype (α i)]
    (μ : ∀ i, PMF (α i)) (g : (∀ i, α i) → ℝ) :
    ex (PMF.pi μ) g = ∑ x, (∏ i, (μ i (x i)).toReal) * g x := by
  simp only [ex]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← ENNReal.toReal_prod]
  rfl

lemma accept_bind {X : Type} [Fintype X] (P : PMF X) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    Cryptography.acceptProbability (P.bind fun x => PMF.bernoulli (clampP (f x)) (clampP_le_one _)) = ex P f := by
  have hc : ∀ x, ((clampP (f x) : NNReal) : ℝ≥0∞).toReal = f x := by
    intro x
    have : clampP (f x) = Real.toNNReal (f x) := min_eq_left (Real.toNNReal_le_one.2 (hf x).2)
    rw [this, ENNReal.coe_toReal, Real.coe_toNNReal _ (hf x).1]
  unfold Cryptography.acceptProbability PMF.prob
  rw [PMF.toOuterMeasure_apply_singleton, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun x _ => ENNReal.mul_ne_top (P.apply_ne_top x) (PMF.apply_ne_top _ _))]
  simp [ENNReal.toReal_mul, PMF.bernoulli_apply, hc, ex]

/-! ## The frozen view -/

/-- The view of the adversary in `cpaAdvantage`. -/
noncomputable def view (n' m q : ℕ) [NeZero q] (α : ℝ) (bit : Bool) : PMF (PublicKey n' m q × Ciphertext n' q) :=
  ((keyPair n' m q α).map Prod.fst).bind fun key => (encryption key bit).map (key, ·)

lemma cpa_eq {n' m q : ℕ} [NeZero q] (α : ℝ) (f : PublicKey n' m q × Ciphertext n' q → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    cpaAdvantage α (fun v => PMF.bernoulli (clampP (f v)) (clampP_le_one _)) =
      |ex (view n' m q α false) f - ex (view n' m q α true) f| := by
  simp only [cpaAdvantage, Cryptography.testAdvantage, Cryptography.signedAdvantage]
  rw [accept_bind _ f hf, accept_bind _ f hf]
  rfl

lemma ex_view (n' m q : ℕ) [NeZero q] (α : ℝ) (bit : Bool) (G : PublicKey n' m q × Ciphertext n' q → ℝ) :
    ex (view n' m q α bit) G =
      ((q : ℝ) ^ n')⁻¹ * ∑ s : Fin n' → ZMod q, ((q : ℝ) ^ (m * n'))⁻¹ *
        ∑ A : Matrix (Fin m) (Fin n') (ZMod q), ∑ e : Fin m → ZMod q,
          (∏ i, (((floorLaw (α * q) (1 / 2)).map (Int.cast : ℤ → ZMod q)) (e i)).toReal) *
            (((2 : ℝ) ^ m)⁻¹ * ∑ subset : Fin m → Bool,
              G ((A, A *ᵥ s + e), (∑ i with subset i, A i,
                (if bit then ((q / 2 : ℕ) : ZMod q) else 0) + ∑ i with subset i, (A *ᵥ s + e) i))) := by
  simp only [view, keyPair, lweSamplesAt, encryption, errors, ex_bind, ex_map, ex_uniform, ex_pi]
  have h1 : Fintype.card (Fin n' → ZMod q) = q ^ n' := by simp
  have h2 : Fintype.card (Matrix (Fin m) (Fin n') (ZMod q)) = q ^ (m * n') := by
    rw [show Fintype.card (Matrix (Fin m) (Fin n') (ZMod q)) = Fintype.card (Fin m → Fin n' → ZMod q) from rfl]
    simp [pow_mul, mul_comm]
  have h3 : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  rw [h1, h2, h3]
  push_cast
  rfl

/-! ## Representatives -/

lemma val_eq_of_cast {q : ℕ} (x : ZMod q) (N : ℕ) (h : (N : ZMod q) = x) : x.val = N % q := by
  rw [← h, ZMod.val_natCast]

lemma mulVec_val_A {m n' q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin n') (ZMod q)) (s : Fin n' → ZMod q)
    (e : Fin m → ZMod q) (i : Fin m) :
    ((A *ᵥ s + e) i).val = (ReaderLat4A.ip (fun j => (A i j).val) (fun j => (s j).val) + (e i).val) % q := by
  apply val_eq_of_cast
  simp [ReaderLat4A.ip, Matrix.mulVec, dotProduct]

lemma mulVec_val_B {m n' q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin n') (ZMod q)) (s : Fin n' → ZMod q)
    (e : Fin m → ZMod q) (i : Fin m) :
    ((A *ᵥ s + e) i).val = ((∑ j, (A i j).val * (s j).val) + (e i).val) % q := by
  apply val_eq_of_cast
  simp [Matrix.mulVec, dotProduct]

lemma ct1_val {m n' q : ℕ} [NeZero q] (A : Matrix (Fin m) (Fin n') (ZMod q)) (F : Finset (Fin m)) (j : Fin n') :
    ((∑ i ∈ F, A i) j).val = (∑ i ∈ F, (A i j).val) % q := by
  apply val_eq_of_cast
  have h : (∑ i ∈ F, A i) j = ∑ i ∈ F, A i j := Finset.sum_apply j F (fun i => A i)
  rw [h]
  simp

lemma ct2_val {m q : ℕ} [NeZero q] (v : Fin m → ZMod q) (F : Finset (Fin m)) (b : Bool) :
    ((if b then ((q / 2 : ℕ) : ZMod q) else 0) + ∑ i ∈ F, v i).val =
      ((if b then q / 2 else 0) + ∑ i ∈ F, (v i).val) % q := by
  apply val_eq_of_cast
  cases b <;> simp

lemma sum_vecs (n q : ℕ) [NeZero q] (f : (Fin n → ℕ) → ℝ) :
    ∑ v ∈ ReaderLat4A.vecs n q, f v = ∑ x : Fin n → ZMod q, f (fun j => (x j).val) := by
  refine Finset.sum_nbij' (fun v j => (v j : ZMod q)) (fun x j => (x j).val) ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intro x _; simp [ReaderLat4A.vecs, Fintype.mem_piFinset, ZMod.val_lt]
  · intro v hv
    simp only [ReaderLat4A.vecs, Fintype.mem_piFinset, Finset.mem_range] at hv
    funext j; exact ZMod.val_cast_of_lt (hv j)
  · intro x _; funext j; simp
  · intro v hv
    simp only [ReaderLat4A.vecs, Fintype.mem_piFinset, Finset.mem_range] at hv
    congr 1; funext j; exact (ZMod.val_cast_of_lt (hv j)).symm

lemma sum_mats (m n q : ℕ) [NeZero q] (f : (Fin m → Fin n → ℕ) → ℝ) :
    ∑ v ∈ ReaderLat4A.mats m n q, f v =
      ∑ x : Matrix (Fin m) (Fin n) (ZMod q), f (fun i j => (x i j).val) := by
  refine Finset.sum_nbij' (fun v => (fun i j => (v i j : ZMod q) : Matrix (Fin m) (Fin n) (ZMod q)))
    (fun x i j => (x i j).val) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intro x _; simp [ReaderLat4A.mats, ReaderLat4A.vecs, Fintype.mem_piFinset, ZMod.val_lt]
  · intro v hv
    simp only [ReaderLat4A.mats, ReaderLat4A.vecs, Fintype.mem_piFinset, Finset.mem_range] at hv
    funext i j; exact ZMod.val_cast_of_lt (hv i j)
  · intro x _; funext i j; simp
  · intro v hv
    simp only [ReaderLat4A.mats, ReaderLat4A.vecs, Fintype.mem_piFinset, Finset.mem_range] at hv
    congr 1; funext i j; exact (ZMod.val_cast_of_lt (hv i j)).symm

lemma sum_finsets (m : ℕ) (f : Finset (Fin m) → ℝ) :
    ∑ S : Finset (Fin m), f S = ∑ b : Fin m → Bool, f (Finset.univ.filter fun i => b i = true) := by
  refine Finset.sum_nbij' (fun S i => decide (i ∈ S)) (fun b => Finset.univ.filter fun i => b i = true)
    ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · intro S _; ext i; simp
  · intro b _; funext i; simp
  · intro S _; congr 1; ext i; simp

lemma sum_fin (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) [NeZero q] (f : (ι → Fin q) → ℝ) :
    ∑ x : ι → Fin q, f x = ∑ y : ι → ZMod q, f (fun i => ⟨(y i).val, ZMod.val_lt _⟩) := by
  refine Finset.sum_nbij' (fun x i => ((x i : ℕ) : ZMod q)) (fun y i => ⟨(y i).val, ZMod.val_lt _⟩)
    ?_ ?_ ?_ ?_ ?_
  · intros; simp
  · intros; simp
  · intro x _; funext i; exact Fin.ext (ZMod.val_cast_of_lt (x i).isLt)
  · intro y _; funext i; simp
  · intro x _; congr 1; funext i; exact Fin.ext (ZMod.val_cast_of_lt (x i).isLt).symm

lemma sum_fin_mat (m n q : ℕ) [NeZero q] (f : (Fin m → Fin n → Fin q) → ℝ) :
    ∑ x : Fin m → Fin n → Fin q, f x =
      ∑ y : Matrix (Fin m) (Fin n) (ZMod q), f (fun i j => ⟨(y i j).val, ZMod.val_lt _⟩) := by
  refine Finset.sum_nbij' (fun x => (fun i j => ((x i j : ℕ) : ZMod q) : Matrix (Fin m) (Fin n) (ZMod q)))
    (fun y i j => ⟨(y i j).val, ZMod.val_lt _⟩) ?_ ?_ ?_ ?_ ?_
  · intros; exact Finset.mem_univ _
  · intros; simp
  · intro x _; funext i j; exact Fin.ext (ZMod.val_cast_of_lt (x i j).isLt)
  · intro y _; funext i j; simp
  · intro x _; congr 1; funext i j; exact Fin.ext (ZMod.val_cast_of_lt (x i j).isLt).symm

/-! ## Reader A -/

lemma regevAccept_eq (n' m q : ℕ) [NeZero q] (α : ℝ) (hα : 0 < α) (acc : List Bool → ℝ) (bit : Bool) :
    ex (view n' m q α bit) (fun v => acc (ReaderLat4A.encPkCt q (fun i j => (v.1.1 i j).val)
      (fun i => (v.1.2 i).val) ((fun j => (v.2.1 j).val), (v.2.2).val))) =
      ReaderLat4A.regevAccept n' m q α acc bit := by
  have hs : 0 < α * q := mul_pos hα (by exact_mod_cast Nat.pos_of_neZero q)
  have hg : ∀ t : ZMod q, (((floorLaw (α * q) (1 / 2)).map (Int.cast : ℤ → ZMod q)) t).toReal =
      ReaderLat4A.roundedGaussMod q (α * q) t.val := fun t => gauss_A q (α * q) hs t
  rw [ex_view]
  simp only [ReaderLat4A.regevAccept, ReaderLat4A.regevEnc, sum_vecs, sum_mats, sum_finsets]
  simp only [Finset.mul_sum, hg, ct1_val, ct2_val, mulVec_val_A, mul_assoc]

theorem regev_A {n' m q : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (acc : List Bool → ℝ)
    (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage α (advA (n' := n') (m := m) (q := q) acc) =
      |ReaderLat4A.regevAccept n' m q α acc false - ReaderLat4A.regevAccept n' m q α acc true| := by
  rw [← regevAccept_eq n' m q α hα acc false, ← regevAccept_eq n' m q α hα acc true]
  exact cpa_eq α _ fun v => hacc _

/-! ## Reader B -/

lemma regevExp_eq (n k : ℕ) (hn : 2 ≤ n) (acc : List ReaderLat4B.Sym → ℝ) (bit : Bool) (μ : ℕ)
    (hμ : μ = if bit then 1 else 0) :
    ex (view (k * n) (ReaderLat4B.regevM n k) (2 ^ n) (ReaderLat4B.regevAlpha n k) bit)
      (fun v => acc (ReaderLat4B.encRegev n k (ReaderLat4B.regevM n k) (k * n)
        (fun i j => (v.1.1 i j).val) (fun i => (v.1.2 i).val) (fun j => (v.2.1 j).val) (v.2.2).val)) =
      ReaderLat4B.regevExp acc n k μ := by
  have h1 : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
  have h2 : 0 < ReaderLat4B.regevM n k := by
    unfold ReaderLat4B.regevM; exact Nat.add_pos_right _ (by omega)
  have hs : 0 < ReaderLat4B.regevAlpha n k * ((2 ^ n : ℕ) : ℝ) := by
    refine mul_pos ?_ (by positivity)
    unfold ReaderLat4B.regevAlpha
    refine div_pos one_pos (mul_pos (mul_pos (by norm_num) (by exact_mod_cast h1)) ?_)
    exact Real.sqrt_pos.2 (by exact_mod_cast h2)
  have hg : ∀ t : ZMod (2 ^ n),
      (((floorLaw (ReaderLat4B.regevAlpha n k * ((2 ^ n : ℕ) : ℝ)) (1 / 2)).map (Int.cast : ℤ → ZMod (2 ^ n)))
        t).toReal = ReaderLat4B.errWeight (2 ^ n) (ReaderLat4B.regevAlpha n k * ((2 ^ n : ℕ) : ℝ)) t.val :=
    fun t => gauss_B (2 ^ n) _ hs t
  subst hμ
  rw [ex_view]
  simp only [hg, ct1_val, ct2_val, mulVec_val_B]
  simp only [ReaderLat4B.regevExp, sum_fin, sum_fin_mat, ← Finset.sum_filter]
  cases bit <;>
  simp only [Finset.mul_sum, one_div, Bool.false_eq_true, if_true, if_false, zero_mul, one_mul]

theorem regev_B (n k : ℕ) (hn : 2 ≤ n) (acc : List ReaderLat4B.Sym → ℝ) (hacc : ∀ w, 0 ≤ acc w ∧ acc w ≤ 1) :
    cpaAdvantage (noiseRate k n) (advB n k acc) = ReaderLat4B.regevAdvantage acc n k := by
  rw [show noiseRate k n = ReaderLat4B.regevAlpha n k from rfl]
  rw [ReaderLat4B.regevAdvantage, ← regevExp_eq n k hn acc false 0 rfl, ← regevExp_eq n k hn acc true 1 rfl]
  exact cpa_eq _ _ fun v => hacc _

#print axioms regev_A
#print axioms regev_B

end Bridge4
