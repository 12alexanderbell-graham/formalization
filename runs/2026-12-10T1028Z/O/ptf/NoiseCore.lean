import Closure.PTF

/-! # Target O, family O72: noise-sensitivity core (run 2026-12-10T1028Z).

Shared core for the closures of the three readings of the manuscript's noise-sensitivity corollary
(`06-consequences.tex`, lines 27-66) from the frozen comparator statement
`OAI.LeanBlast.GotsmanLinial.gotsmanLinialStatement` (`I(sgn p) ≤ 8 d √n` for multilinear `p`).

On the frozen cube `Fin n → Bool`, `noiseCore η f` is the noise sensitivity written as an explicit finite sum over
`x` and the flip pattern `e`. The argument is the manuscript's random bucketing, in a variant that needs no
monotonicity of `η ↦ NS_η`: each coordinate goes to one of `q` buckets with probability `η` each, or is frozen
with probability `1 - qη` (`μ q η`, defined for `qη ≤ 1`). For signs `a` and buckets `b`, the restriction
`z ↦ f (xab a b z)` is the threshold of a polynomial in `q` variables of degree at most `d` (substitution `sub`),
which agrees on the cube with a multilinear one of degree at most `min d q` (`polyB (mlCoeff _)`, reusing
`Closure.PTF.polyB`), so the frozen statement bounds its total influence by `8 d √q`. The exact finite
double-counting identity `bucket_identity` gives `E_{a,b} I = q · NS_η(f)`, hence `q · NS_η ≤ 8 d √q`; with
`q = ⌊1/η⌋₊` (so `1/2 ≤ qη ≤ 1` for `0 < η ≤ 1/2`) this is `NS_η ≤ 16 d √η` (`core`). The case `d = 0`
(constant threshold) is separate. -/

open OAI.LeanBlast.GotsmanLinial

local notation "gflip" => OAI.LeanBlast.GotsmanLinial.flip

namespace TargetO.PTFNoise

/-- Pushforward of a product weight along a coordinatewise map. -/
theorem sum_pushforward {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β]
    [DecidableEq β] (ψ : α → β) (μ : α → ℝ) (H : (ι → β) → ℝ) :
    ∑ b : ι → α, (∏ i, μ (b i)) * H (fun i => ψ (b i)) =
      ∑ e : ι → β, (∏ i, ∑ c, if ψ c = e i then μ c else 0) * H e := by
  simp_rw [Fintype.prod_sum, Fintype.prod_ite_zero, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have : ∀ e : ι → β, (∀ i, ψ (b i) = e i) ↔ (fun i => ψ (b i)) = e := fun e => funext_iff.symm
  simp_rw [this, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

/-- Weighted sum of a product weight. -/
theorem sum_prod_weight {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (μ : α → ℝ) :
    ∑ b : ι → α, ∏ i, μ (b i) = (∑ c, μ c) ^ Fintype.card ι := by
  rw [← Fintype.prod_sum]; simp


variable {n q : ℕ}

noncomputable def noiseCore (η : ℝ) (f : Cube n → ℝ) : ℝ :=
  ∑ x : Cube n, ∑ e : Cube n, (2 ^ n : ℝ)⁻¹ * (∏ i, if e i then η else 1 - η) *
    (if f x ≠ f (fun i => xor (x i) (e i)) then 1 else 0)

noncomputable def Hf (f : Cube n → ℝ) (e : Cube n) : ℝ :=
  ∑ x : Cube n, if f x ≠ f (fun i => xor (x i) (e i)) then 1 else 0

def vecB (b : Fin n → Option (Fin q)) (z : Cube q) : Cube n := fun i => (b i).elim false z
def xab (a : Cube n) (b : Fin n → Option (Fin q)) (z : Cube q) : Cube n :=
  fun i => xor (a i) (vecB b z i)
def flipSetOf (b : Fin n → Option (Fin q)) (j : Fin q) : Cube n := fun i => decide (b i = some j)

def xorEquiv (v : Cube n) : Cube n ≃ Cube n where
  toFun a i := xor (a i) (v i)
  invFun a i := xor (a i) (v i)
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

theorem xab_flip (a : Cube n) (b : Fin n → Option (Fin q)) (z : Cube q) (j : Fin q) :
    xab a b (gflip j z) = fun i => xor (xab a b z i) (flipSetOf b j i) := by
  funext i
  simp only [xab, vecB, flipSetOf, OAI.LeanBlast.GotsmanLinial.flip]
  cases h : b i with
  | none => simp
  | some k =>
    by_cases hk : k = j
    · subst hk; simp [Function.update_self]
    · simp [hk]

theorem stepA (f : Cube n → ℝ) (b : Fin n → Option (Fin q)) (j : Fin q) :
    ∑ a : Cube n, ∑ z : Cube q,
      (if f (xab a b z) ≠ f (xab a b (gflip j z)) then (1 : ℝ) else 0) =
      2 ^ q * Hf f (flipSetOf b j) := by
  rw [Finset.sum_comm]
  simp_rw [xab_flip]
  have : ∀ z : Cube q, ∑ a : Cube n,
      (if f (xab a b z) ≠ f (fun i => xor (xab a b z i) (flipSetOf b j i)) then (1 : ℝ) else 0) =
      Hf f (flipSetOf b j) := fun z =>
    Equiv.sum_comp (xorEquiv (vecB b z))
      (fun x => if f x ≠ f (fun i => xor (x i) (flipSetOf b j i)) then (1 : ℝ) else 0)
  simp_rw [this]
  simp

theorem avgSens_eq (g : Cube q → ℝ) :
    averageSensitivity g =
      ∑ j : Fin q, (∑ z : Cube q, if g z ≠ g (gflip j z) then (1 : ℝ) else 0) / 2 ^ q := by
  unfold averageSensitivity sensitiveVertices
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  rw [Finset.natCast_card_filter]

noncomputable def μ (q : ℕ) (η : ℝ) : Option (Fin q) → ℝ := fun c => c.elim (1 - q * η) (fun _ => η)

theorem weight_calc (η : ℝ) (j : Fin q) (t : Bool) :
    ∑ c : Option (Fin q), (if decide (c = some j) = t then μ q η c else 0) =
      if t then η else 1 - η := by
  rw [Fintype.sum_option]
  have h2 : ∑ k : Fin q, (if k = j then (0 : ℝ) else η) =
      ∑ k : Fin q, η - ∑ k : Fin q, (if k = j then η else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> ring
  cases t <;> simp [μ, h2]

theorem noiseCore_eq (η : ℝ) (f : Cube n → ℝ) :
    noiseCore η f = (2 ^ n : ℝ)⁻¹ * ∑ e : Cube n, (∏ i, if e i then η else 1 - η) * Hf f e := by
  unfold noiseCore Hf
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  ring

theorem bucket_identity (η : ℝ) (f : Cube n → ℝ) :
    ∑ a : Cube n, ∑ b : Fin n → Option (Fin q), (∏ i, μ q η (b i)) *
      averageSensitivity (fun z => f (xab a b z)) = q * 2 ^ n * noiseCore η f := by
  have key : ∀ b : Fin n → Option (Fin q), ∑ a : Cube n, (∏ i, μ q η (b i)) *
      averageSensitivity (fun z => f (xab a b z)) =
      (∏ i, μ q η (b i)) * ∑ j : Fin q, Hf f (flipSetOf b j) := by
    intro b
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [avgSens_eq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_div, stepA]
    field_simp
  rw [Finset.sum_comm]
  simp_rw [key, Finset.mul_sum]
  rw [Finset.sum_comm]
  have push : ∀ j : Fin q, ∑ b : Fin n → Option (Fin q), (∏ i, μ q η (b i)) * Hf f (flipSetOf b j) =
      ∑ e : Cube n, (∏ i, if e i then η else 1 - η) * Hf f e := by
    intro j
    have := sum_pushforward (ι := Fin n) (fun c : Option (Fin q) => decide (c = some j)) (μ q η) (Hf f)
    simp only [weight_calc] at this
    exact this
  simp_rw [push]
  rw [noiseCore_eq]
  simp
  field_simp

open TargetO.PTF

/-! ## Multilinearization on the cube. -/

def oddSet (m : Fin q →₀ ℕ) : Finset (Fin q) := Finset.univ.filter (fun i => m i % 2 = 1)

noncomputable def mlCoeff (P : MvPolynomial (Fin q) ℝ) (S : Finset (Fin q)) : ℝ :=
  ∑ m ∈ P.support.filter (fun m => oddSet m = S), P.coeff m

theorem coord_pow (z : Cube q) (i : Fin q) (k : ℕ) :
    cubeCoord z i ^ k = if k % 2 = 1 then cubeCoord z i else 1 := by
  unfold cubeCoord
  cases z i
  · simp only [Bool.false_eq_true, if_false]
    rcases Nat.even_or_odd k with h | h
    · rw [h.neg_one_pow, if_neg (by rw [Nat.even_iff] at h; omega)]
    · rw [h.neg_one_pow, if_pos (by rw [Nat.odd_iff] at h; omega)]
  · simp

theorem ml_eval (P : MvPolynomial (Fin q) ℝ) (z : Cube q) :
    polynomialValue (polyB (mlCoeff P)) z = polynomialValue P z := by
  rw [polyB_eval]
  unfold ReaderB.evalML mlCoeff
  unfold polynomialValue
  rw [MvPolynomial.eval_eq']
  simp_rw [Finset.sum_mul]
  have : ∀ S : Finset (Fin q), ∑ m ∈ P.support.filter (fun m => oddSet m = S),
      P.coeff m * ∏ i ∈ S, ReaderB.pm (z i) =
      ∑ m ∈ P.support.filter (fun m => oddSet m = S), P.coeff m * ∏ i ∈ oddSet m, ReaderB.pm (z i) := by
    intro S
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [(Finset.mem_filter.mp hm).2]
  simp_rw [this]
  rw [Finset.sum_fiberwise]
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  rw [oddSet, Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [coord_pow]
  rfl

theorem card_oddSet_le (P : MvPolynomial (Fin q) ℝ) (m : Fin q →₀ ℕ) (hm : m ∈ P.support) :
    (oddSet m).card ≤ P.totalDegree := by
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finset.card_eq_sum_ones]
  calc ∑ i ∈ oddSet m, 1 ≤ ∑ i ∈ oddSet m, m i := Finset.sum_le_sum fun i hi => by
        have := (Finset.mem_filter.mp hi).2; omega
    _ ≤ ∑ i, m i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem ml_degree (P : MvPolynomial (Fin q) ℝ) (d : ℕ) (hP : P.totalDegree ≤ d) :
    (polyB (mlCoeff P)).totalDegree ≤ min d q := by
  refine polyB_degree _ fun S hS => ?_
  have hSq : S.card ≤ q := by simpa using Finset.card_le_univ S
  have hdS : d < S.card := by omega
  refine Finset.sum_eq_zero fun m hm => ?_
  exfalso
  obtain ⟨hm1, hm2⟩ := Finset.mem_filter.mp hm
  have := card_oddSet_le P m hm1
  rw [hm2] at this
  omega

/-! ## Substitution of the bucketed variables. -/

theorem totalDegree_bind₁_le {σ τ : Type*} (f : σ → MvPolynomial τ ℝ)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ ℝ) :
    (MvPolynomial.bind₁ f p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm => ?_
  rw [MvPolynomial.bind₁_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  calc m i * (f i).totalDegree ≤ m i * 1 := Nat.mul_le_mul_left _ (hf i)
    _ = m i := mul_one _

noncomputable def sub (a : Cube n) (b : Fin n → Option (Fin q)) (i : Fin n) :
    MvPolynomial (Fin q) ℝ :=
  (b i).elim (MvPolynomial.C (cubeCoord a i))
    (fun k => MvPolynomial.C (if a i then -1 else 1) * MvPolynomial.X k)

theorem sub_deg (a : Cube n) (b : Fin n → Option (Fin q)) (i : Fin n) :
    (sub a b i).totalDegree ≤ 1 := by
  unfold sub
  cases b i with
  | none => simp [MvPolynomial.totalDegree_C]
  | some k =>
    simp only [Option.elim]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]

theorem sub_eval (a : Cube n) (b : Fin n → Option (Fin q)) (z : Cube q) (i : Fin n) :
    MvPolynomial.eval (cubeCoord z) (sub a b i) = cubeCoord (xab a b z) i := by
  simp only [sub, xab, vecB, cubeCoord]
  have key : ∀ (c : Option (Fin q)) (t : Bool), MvPolynomial.eval (cubeCoord z)
      (c.elim (MvPolynomial.C (if t = true then 1 else -1)) fun k =>
        MvPolynomial.C (if t = true then -1 else 1) * MvPolynomial.X k) =
      if (t ^^ c.elim false z) = true then 1 else -1 := by
    intro c t
    cases c with
    | none => cases t <;> simp
    | some k => cases t <;> cases hz : z k <;> simp [cubeCoord, hz]
  exact key (b i) (a i)

theorem value_bind (p : MvPolynomial (Fin n) ℝ) (a : Cube n) (b : Fin n → Option (Fin q))
    (z : Cube q) :
    polynomialValue (MvPolynomial.bind₁ (sub a b) p) z = polynomialValue p (xab a b z) := by
  unfold polynomialValue
  show MvPolynomial.eval₂Hom (RingHom.id ℝ) (cubeCoord z) (MvPolynomial.bind₁ (sub a b) p) = _
  rw [MvPolynomial.eval₂Hom_bind₁]
  have h : (fun i => MvPolynomial.eval₂Hom (RingHom.id ℝ) (cubeCoord z) (sub a b i)) =
      cubeCoord (xab a b z) := funext fun i => sub_eval a b z i
  rw [h]
  rfl

theorem avg_bound (hF : GotsmanLinialStatement) (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hdeg : p.totalDegree ≤ d) (a : Cube n)
    (b : Fin n → Option (Fin q)) :
    averageSensitivity (fun z => polynomialThreshold p (xab a b z)) ≤ 8 * d * Real.sqrt q := by
  set P := MvPolynomial.bind₁ (sub a b) p
  have hP : P.totalDegree ≤ d :=
    (totalDegree_bind₁_le _ (sub_deg a b) p).trans hdeg
  have h := hF q (min d q) hq (le_min hd hq) (min_le_right _ _) _ (polyB_multilinear _)
    (ml_degree P d hP)
  have hg : (fun z => polynomialThreshold p (xab a b z)) = polynomialThreshold (polyB (mlCoeff P)) := by
    funext z
    unfold polynomialThreshold
    rw [ml_eval, value_bind]
  rw [hg]
  refine h.trans ?_
  gcongr
  exact_mod_cast min_le_left d q

theorem mu_nonneg (η : ℝ) (hη : 0 ≤ η) (hqη : q * η ≤ 1) (c : Option (Fin q)) : 0 ≤ μ q η c := by
  cases c <;> simp [μ] <;> linarith

theorem sum_mu (η : ℝ) : ∑ c : Option (Fin q), μ q η c = 1 := by
  rw [Fintype.sum_option]; simp [μ]

theorem noise_q (hF : GotsmanLinialStatement) (p : MvPolynomial (Fin n) ℝ) (d : ℕ)
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hdeg : p.totalDegree ≤ d) (η : ℝ) (hη : 0 ≤ η)
    (hqη : (q : ℝ) * η ≤ 1) :
    q * noiseCore η (polynomialThreshold p) ≤ 8 * d * Real.sqrt q := by
  have hid := bucket_identity (q := q) η (polynomialThreshold p)
  have hle : ∑ a : Cube n, ∑ b : Fin n → Option (Fin q), (∏ i, μ q η (b i)) *
      averageSensitivity (fun z => polynomialThreshold p (xab a b z)) ≤
      ∑ a : Cube n, ∑ b : Fin n → Option (Fin q), (∏ i, μ q η (b i)) * (8 * d * Real.sqrt q) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      mul_le_mul_of_nonneg_left (avg_bound hF p d hd hq hdeg a b)
        (Finset.prod_nonneg fun i _ => mu_nonneg η hη hqη _)
  simp_rw [← Finset.sum_mul, sum_prod_weight, sum_mu] at hle
  rw [hid] at hle
  simp at hle
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

theorem core (hF : GotsmanLinialStatement) (n d : ℕ) (p : MvPolynomial (Fin n) ℝ)
    (hdeg : p.totalDegree ≤ d) (η : ℝ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) :
    noiseCore η (polynomialThreshold p) ≤ 16 * d * Real.sqrt η := by
  rcases Nat.eq_zero_or_pos d with hd0 | hd
  · subst hd0
    have hp : p = MvPolynomial.C (p.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hdeg)
    have hconst : ∀ x y : Cube n, polynomialThreshold p x = polynomialThreshold p y := by
      intro x y; rw [hp]; simp [polynomialThreshold, polynomialValue]
    have : noiseCore η (polynomialThreshold p) = 0 :=
      Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun e _ => by
        rw [if_neg (not_not.mpr (hconst _ _)), mul_zero]
    rw [this]; simp
  · set q := ⌊1 / η⌋₊ with hqdef
    have h1η : (2 : ℝ) ≤ 1 / η := by rw [le_div_iff₀ hη]; linarith
    have hq2 : 2 ≤ q := Nat.le_floor (by exact_mod_cast h1η)
    have hqle : (q : ℝ) ≤ 1 / η := Nat.floor_le (by positivity)
    have hqlt : 1 / η < q + 1 := Nat.lt_floor_add_one _
    have hqη : (q : ℝ) * η ≤ 1 := by rw [le_div_iff₀ hη] at hqle; linarith
    have hqη2 : 1 / 2 ≤ (q : ℝ) * η := by
      rw [div_lt_iff₀ hη] at hqlt
      have : ((q : ℝ) + 1) * η = q * η + η := by ring
      linarith
    have hN := noise_q hF p d hd (by omega) hdeg η hη.le hqη
    set N := noiseCore η (polynomialThreshold p)
    have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr (by exact_mod_cast (show 0 < q by omega))
    have ht : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
    have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt (by positivity)
    have htt : Real.sqrt η * Real.sqrt η = η := Real.mul_self_sqrt hη.le
    have hsN : Real.sqrt q * N ≤ 8 * d := by
      have e1 : Real.sqrt q * (Real.sqrt q * N) = q * N := by rw [← mul_assoc, hss]
      have e2 : Real.sqrt q * (8 * d) = 8 * d * Real.sqrt q := by ring
      have : Real.sqrt q * (Real.sqrt q * N) ≤ Real.sqrt q * (8 * d) := by rw [e1, e2]; exact hN
      exact le_of_mul_le_mul_left this hs
    have hst : 1 ≤ 2 * Real.sqrt q * Real.sqrt η := by
      nlinarith [mul_pos hs ht]
    have hd' : (0 : ℝ) ≤ d := by positivity
    rcases le_or_gt N 0 with hN0 | hN0
    · nlinarith
    · nlinarith

end TargetO.PTFNoise
