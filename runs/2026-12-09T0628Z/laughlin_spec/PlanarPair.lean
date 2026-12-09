import Mathlib

/-!
# OpenAI's planar pair coefficients are the relative-degree-one vectors (every pair degree)

Auditor run 2026-12-09T0628Z (48.4, under run 2026-12-09T0428Z's locks), target O, Laughlin family O156.

OpenAI's frozen `OAI.Laughlin.planar_gap` (`ComparatorChallenges/LaughlinPlanar.lean`, openai/math 3344da5) builds
the planar V₁ Hamiltonian from the coefficient formula `pairLimitCoefficient` (the source's `v_p^*`, eq:pairstar of
`lem:pair`), never from the definition of `P^{(1)}` ("the orthogonal projector onto relative degree one",
sections/07-plane.tex). Before this file that link rested on run 0428Z's float probe (total degree ≤ 20). This file
proves it for every pair degree, from the definition, with no challenge module imported.

Setting. Two particles in the Bargmann space, orthonormal basis `e_j = z^j/√(j!)`. The pair degree `K = x₁ + x₂` is
conserved; its sector has basis `e_a ⊗ e_{K-a}`, `a = 0, …, K`, written here as a function `u : ℕ → ℝ` read on
`a ≤ K`. The relative-degree operator is `w ∂_w` with `w = (z₁ - z₂)/√2`, i.e.
`w ∂_w = (z₁∂₁ - z₁∂₂ - z₂∂₁ + z₂∂₂)/2` (Euler's identity in the unitary variables `(w, Z)`: eigenvalue `m` on
`w^m Z^{K-m}`), with `z_i ∂_j e_x = √(x_j (x_i + 1)) e_{x - δ_j + δ_i}` (the matrix reader A wrote, `hop`). In the
sector this is `relDeg K` below. The sector vector of OpenAI's coefficients is
`tvec K a = pairLimitCoefficient (K - 1) a (K - a)` (the tensor coefficient of `e_a ⊗ e_{K-a}`; the frozen
`planarCoefficient` is this divided by `√2`, summed over ordered pairs against `c_j c_i`).

Results (all `K ≥ 1`):
* `relDeg_tvec`     : `w ∂_w tvec = tvec` (relative degree one);
* `sum_tvec_sq`     : `∑_a tvec² = 1` (unit vector; via `∑ (2i - n)² C(n, i) = n 2ⁿ`, `sum_sq_choose`);
* `eigen_iff`       : `w ∂_w u = u` on the sector iff `u` is a multiple of `tvec` (the eigenspace is one line);
* `eigen_proj`      : every such `u` equals `⟨tvec, u⟩ tvec`, so `|tvec⟩⟨tvec|` is the orthogonal projector onto
                      relative degree one in the sector;
* `tvec_antisymm`   : `tvec K (K - a) = - tvec K a` (the line is antisymmetric, i.e. fermionic).
-/

namespace TargetO.LaughlinPlanarPair

open Finset

noncomputable section

/-- OpenAI's `OAI.Laughlin.pairLimitCoefficient`, restated character for character. -/
noncomputable def pairLimitCoefficient (p x y : ℕ) : ℝ :=
  if x+y = p+1 then
    ((x : ℝ)-(y : ℝ)) * Real.sqrt ((p.factorial : ℝ) /
      (((2 : ℕ) : ℝ)^p * (x.factorial : ℝ) * (y.factorial : ℝ))) / Real.sqrt (2 : ℕ)
  else 0

/-- `w ∂_w` on the two-particle sector of pair degree `K` (basis `e_a ⊗ e_{K-a}`). At `a = 0` and `a = K` the
out-of-range neighbour carries the coefficient `√0 = 0`. -/
def relDeg (K : ℕ) (u : ℕ → ℝ) (a : ℕ) : ℝ :=
  ((K : ℝ) * u a - Real.sqrt ((a : ℝ) * ((K : ℝ) - a + 1)) * u (a - 1)
    - Real.sqrt (((a : ℝ) + 1) * ((K : ℝ) - a)) * u (a + 1)) / 2

/-- OpenAI's coefficients in the sector of pair degree `K`. -/
def tvec (K a : ℕ) : ℝ := pairLimitCoefficient (K - 1) a (K - a)

/-- The common constant `√((K-1)!/2^{K-1}) / √2`. -/
def cK (K : ℕ) : ℝ := Real.sqrt (((K - 1).factorial : ℝ) / (2 : ℝ) ^ (K - 1)) / Real.sqrt 2

lemma cK_pos (K : ℕ) : 0 < cK K := by
  unfold cK
  apply div_pos
  · apply Real.sqrt_pos.2; positivity
  · positivity

lemma tvec_eq (K a b : ℕ) (hK : 1 ≤ K) (h : a + b = K) :
    tvec K a = cK K * ((a : ℝ) - b) / Real.sqrt ((a.factorial : ℝ) * b.factorial) := by
  have hb : K - a = b := by omega
  have hc : a + b = K - 1 + 1 := by omega
  unfold tvec pairLimitCoefficient cK
  rw [hb]
  split_ifs
  have h1 : ((K - 1).factorial : ℝ) / (((2 : ℕ) : ℝ) ^ (K - 1) * (a.factorial : ℝ) * (b.factorial : ℝ))
      = (((K - 1).factorial : ℝ) / (2 : ℝ) ^ (K - 1)) / ((a.factorial : ℝ) * b.factorial) := by
    push_cast; rw [div_div, mul_assoc]
  rw [h1, Real.sqrt_div (by positivity)]
  push_cast
  have : Real.sqrt ((a.factorial : ℝ) * b.factorial) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have : Real.sqrt 2 ≠ 0 := by positivity
  field_simp

/-- `√((a+1)(b+1)) / √(a! (b+1)!) = (a+1) / √((a+1)! b!)`. -/
lemma sqrt_step (a b : ℕ) :
    Real.sqrt (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt ((a.factorial : ℝ) * (b + 1).factorial)
      = ((a : ℝ) + 1) / Real.sqrt (((a + 1).factorial : ℝ) * b.factorial) := by
  have hA : 0 < Real.sqrt ((a.factorial : ℝ) * (b + 1).factorial) := Real.sqrt_pos.2 (by positivity)
  have hB : 0 < Real.sqrt (((a + 1).factorial : ℝ) * b.factorial) := Real.sqrt_pos.2 (by positivity)
  rw [div_eq_div_iff hA.ne' hB.ne']
  rw [← Real.sqrt_mul (by positivity)]
  conv_rhs => rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) + 1), ← Real.sqrt_mul (by positivity)]
  congr 1
  push_cast [Nat.factorial_succ]
  ring

/-- `relDeg` is linear. -/
lemma relDeg_sub_smul (K : ℕ) (u t : ℕ → ℝ) (μ : ℝ) (a : ℕ) :
    relDeg K (fun x => u x - μ * t x) a = relDeg K u a - μ * relDeg K t a := by
  unfold relDeg; ring

/-- **Relative degree one.** OpenAI's planar coefficients are an eigenvector of `w ∂_w` with eigenvalue `1`. -/
theorem relDeg_tvec (K : ℕ) (hK : 1 ≤ K) (a : ℕ) (ha : a ≤ K) :
    relDeg K (tvec K) a = tvec K a := by
  obtain ⟨b, rfl⟩ : ∃ b, K = a + b := ⟨K - a, by omega⟩
  have hsab : 0 < Real.sqrt ((a.factorial : ℝ) * b.factorial) := Real.sqrt_pos.2 (by positivity)
  -- the left neighbour term, as a multiple of `1/√(a! b!)`
  have hL : Real.sqrt ((a : ℝ) * (((a + b : ℕ) : ℝ) - a + 1)) * tvec (a + b) (a - 1)
      = cK (a + b) * (a : ℝ) * ((a : ℝ) - 1 - ((b : ℝ) + 1)) / Real.sqrt ((a.factorial : ℝ) * b.factorial) := by
    rcases a with _ | a
    · simp
    · rw [Nat.add_sub_cancel, tvec_eq (a + 1 + b) a (b + 1) hK (by omega)]
      have hs := sqrt_step a b
      have e1 : (((a + 1 : ℕ) : ℝ) * (((a + 1 + b : ℕ) : ℝ) - ((a + 1 : ℕ) : ℝ) + 1))
          = ((a : ℝ) + 1) * ((b : ℝ) + 1) := by push_cast; ring
      rw [e1]
      have hA : 0 < Real.sqrt ((a.factorial : ℝ) * (b + 1).factorial) := Real.sqrt_pos.2 (by positivity)
      have hB : 0 < Real.sqrt (((a + 1).factorial : ℝ) * b.factorial) := Real.sqrt_pos.2 (by positivity)
      have key : Real.sqrt (((a : ℝ) + 1) * ((b : ℝ) + 1)) =
          ((a : ℝ) + 1) / Real.sqrt (((a + 1).factorial : ℝ) * b.factorial)
            * Real.sqrt ((a.factorial : ℝ) * (b + 1).factorial) := by
        rw [← hs]; field_simp
      rw [key]
      push_cast
      field_simp
      ring
  -- the right neighbour term
  have hR : Real.sqrt (((a : ℝ) + 1) * (((a + b : ℕ) : ℝ) - a)) * tvec (a + b) (a + 1)
      = cK (a + b) * (b : ℝ) * ((a : ℝ) + 1 - ((b : ℝ) - 1)) / Real.sqrt ((a.factorial : ℝ) * b.factorial) := by
    rcases b with _ | b
    · simp
    · rw [tvec_eq (a + (b + 1)) (a + 1) b hK (by omega)]
      have hs := sqrt_step b a
      have e1 : (((a : ℝ) + 1) * (((a + (b + 1) : ℕ) : ℝ) - a)) = ((b : ℝ) + 1) * ((a : ℝ) + 1) := by
        push_cast; ring
      rw [e1]
      have hA : 0 < Real.sqrt ((b.factorial : ℝ) * (a + 1).factorial) := Real.sqrt_pos.2 (by positivity)
      have hB : 0 < Real.sqrt (((a + 1).factorial : ℝ) * b.factorial) := Real.sqrt_pos.2 (by positivity)
      have key : Real.sqrt (((b : ℝ) + 1) * ((a : ℝ) + 1)) =
          ((b : ℝ) + 1) / Real.sqrt (((b + 1).factorial : ℝ) * a.factorial)
            * Real.sqrt ((b.factorial : ℝ) * (a + 1).factorial) := by
        rw [← hs]; field_simp
      rw [key]
      have e2 : ((b.factorial : ℝ) * (a + 1).factorial) = ((a + 1).factorial : ℝ) * b.factorial := by ring
      have e3 : (((b + 1).factorial : ℝ) * a.factorial) = (a.factorial : ℝ) * (b + 1).factorial := by ring
      rw [e2, e3]
      push_cast
      field_simp
      ring
  have hmid := tvec_eq (a + b) a b hK rfl
  unfold relDeg
  rw [hL, hR, hmid]
  push_cast
  field_simp
  ring

/-- `∑ (2i - n)² C(n, i) = n 2ⁿ` (the binomial variance). -/
theorem sum_sq_choose (n : ℕ) :
    ∑ i ∈ range (n + 1), (2 * (i : ℝ) - n) ^ 2 * (n.choose i : ℝ) = (n : ℝ) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hc : ∑ i ∈ range (n + 1), (n.choose i : ℝ) = 2 ^ n := by exact_mod_cast Nat.sum_range_choose n
    set g : ℕ → ℝ := fun i => (2 * (i : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2 with hg
    show ∑ i ∈ range (n + 1 + 1), g i * ((n + 1).choose i : ℝ) = ((n + 1 : ℕ) : ℝ) * 2 ^ (n + 1)
    have ha : ∑ i ∈ range (n + 1 + 1), g i * ((n + 1).choose i : ℝ)
        = ∑ j ∈ range (n + 1), g (j + 1) * (n.choose j : ℝ)
          + (∑ j ∈ range (n + 1), g (j + 1) * (n.choose (j + 1) : ℝ) + g 0 * (n.choose 0 : ℝ)) := by
      rw [sum_range_succ']
      simp only [Nat.choose_succ_succ', Nat.cast_add, mul_add, sum_add_distrib, Nat.choose_zero_right]
      ring
    have hc2 : ∑ j ∈ range (n + 1), g (j + 1) * (n.choose (j + 1) : ℝ) + g 0 * (n.choose 0 : ℝ)
        = ∑ i ∈ range (n + 1), g i * (n.choose i : ℝ) := by
      have h := sum_range_succ' (fun i => g i * (n.choose i : ℝ)) (n + 1)
      rw [sum_range_succ] at h
      simp only [Nat.choose_succ_self, Nat.cast_zero, mul_zero, add_zero] at h
      linarith
    rw [ha, hc2]
    have hb : ∀ i : ℕ, g (i + 1) = (2 * (i : ℝ) - n + 1) ^ 2 := by intro i; simp only [hg]; push_cast; ring
    have hd : ∀ i : ℕ, g i = (2 * (i : ℝ) - n - 1) ^ 2 := by intro i; simp only [hg]; push_cast; ring
    simp only [hb]
    simp only [hd]
    have hsum : ∑ i ∈ range (n + 1), (2 * (i : ℝ) - n + 1) ^ 2 * (n.choose i : ℝ)
        + ∑ i ∈ range (n + 1), (2 * (i : ℝ) - n - 1) ^ 2 * (n.choose i : ℝ)
        = 2 * ∑ i ∈ range (n + 1), (2 * (i : ℝ) - n) ^ 2 * (n.choose i : ℝ)
          + 2 * ∑ i ∈ range (n + 1), (n.choose i : ℝ) := by
      rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      ring
    push_cast
    linear_combination hsum + 2 * ih + 2 * hc

/-- **Unit vector.** OpenAI's planar coefficients have norm one in every sector `K ≥ 1`. -/
theorem sum_tvec_sq (K : ℕ) (hK : 1 ≤ K) : ∑ a ∈ range (K + 1), tvec K a ^ 2 = 1 := by
  have hterm : ∀ a ∈ range (K + 1), tvec K a ^ 2
      = (((K - 1).factorial : ℝ) / 2 ^ K / K.factorial) * ((2 * (a : ℝ) - K) ^ 2 * (K.choose a : ℝ)) := by
    intro a ha
    have ha' : a ≤ K := Nat.lt_succ_iff.mp (mem_range.mp ha)
    rw [tvec_eq K a (K - a) hK (by omega), Nat.cast_choose ℝ ha', Nat.cast_sub ha']
    unfold cK
    rw [div_pow, mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    ring
  rw [sum_congr rfl hterm, ← mul_sum, sum_sq_choose]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel, Nat.factorial_succ]
  push_cast
  field_simp

/-- Every multiple of `tvec` has relative degree one. -/
theorem relDeg_smul_tvec (K : ℕ) (hK : 1 ≤ K) (μ : ℝ) (a : ℕ) (ha : a ≤ K) :
    relDeg K (fun x => μ * tvec K x) a = μ * tvec K a := by
  have := relDeg_sub_smul K (fun _ => 0) (tvec K) (-μ) a
  unfold relDeg at this ⊢
  rw [← relDeg_tvec K hK a ha]
  unfold relDeg
  ring

lemma tvec_zero_ne (K : ℕ) (hK : 1 ≤ K) : tvec K 0 ≠ 0 := by
  rw [tvec_eq K 0 K hK (by omega)]
  have hs : 0 < Real.sqrt (((0 : ℕ).factorial : ℝ) * K.factorial) := Real.sqrt_pos.2 (by positivity)
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast (show K ≠ 0 by omega)
  have h0 : ((0 : ℕ) : ℝ) - (K : ℝ) ≠ 0 := by simpa using hK'
  exact div_ne_zero (mul_ne_zero (cK_pos K).ne' h0) hs.ne'

/-- **The eigenspace is one line.** A vector of the sector with relative degree one is a multiple of `tvec`. -/
theorem eigen_unique (K : ℕ) (hK : 1 ≤ K) (u : ℕ → ℝ) (hu : ∀ a ≤ K, relDeg K u a = u a) :
    ∀ a ≤ K, u a = (u 0 / tvec K 0) * tvec K a := by
  have ht0 := tvec_zero_ne K hK
  set μ := u 0 / tvec K 0 with hμ
  set v : ℕ → ℝ := fun x => u x - μ * tvec K x with hvdef
  have hv : ∀ a ≤ K, relDeg K v a = v a := by
    intro a ha
    rw [hvdef, relDeg_sub_smul, hu a ha, relDeg_tvec K hK a ha]
  have hv0 : v 0 = 0 := by
    simp only [hvdef, hμ]
    field_simp
    ring
  have key : ∀ n, n ≤ K → v n = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn
      rcases n with _ | m
      · exact hv0
      · have hm : m ≤ K := by omega
        have h1 : v m = 0 := ih m (by omega) hm
        have h2 : v (m - 1) = 0 := ih (m - 1) (by omega) (by omega)
        have e := hv m hm
        unfold relDeg at e
        rw [h1, h2] at e
        have hpos : 0 < Real.sqrt (((m : ℝ) + 1) * ((K : ℝ) - m)) := by
          apply Real.sqrt_pos.2
          have : (m : ℝ) + 1 ≤ K := by exact_mod_cast hn
          apply mul_pos <;> linarith
        have h3 : Real.sqrt (((m : ℝ) + 1) * ((K : ℝ) - m)) * v (m + 1) = 0 := by linarith
        rcases mul_eq_zero.1 h3 with h | h
        · exact absurd h hpos.ne'
        · exact h
  intro a ha
  have := key a ha
  simp only [hvdef] at this
  linarith

/-- **The projector.** Every vector of relative degree one in the sector is `⟨tvec, u⟩ tvec`: `|tvec⟩⟨tvec|` is the
orthogonal projector onto relative degree one there, i.e. `P^{(1)}` restricted to pair degree `K`. -/
theorem eigen_proj (K : ℕ) (hK : 1 ≤ K) (u : ℕ → ℝ) (hu : ∀ a ≤ K, relDeg K u a = u a) :
    ∀ a ≤ K, u a = (∑ b ∈ range (K + 1), tvec K b * u b) * tvec K a := by
  have h := eigen_unique K hK u hu
  have hs : ∑ b ∈ range (K + 1), tvec K b * u b = u 0 / tvec K 0 := by
    calc ∑ b ∈ range (K + 1), tvec K b * u b
        = ∑ b ∈ range (K + 1), (u 0 / tvec K 0) * tvec K b ^ 2 := by
          refine sum_congr rfl fun b hb => ?_
          rw [h b (Nat.lt_succ_iff.mp (mem_range.mp hb))]
          ring
      _ = (u 0 / tvec K 0) * ∑ b ∈ range (K + 1), tvec K b ^ 2 := by rw [mul_sum]
      _ = u 0 / tvec K 0 := by rw [sum_tvec_sq K hK, mul_one]
  intro a ha
  rw [hs]
  exact h a ha

/-- The relative-degree-one line is antisymmetric under exchange of the two particles (fermionic). -/
theorem tvec_antisymm (K : ℕ) (hK : 1 ≤ K) (a : ℕ) (ha : a ≤ K) : tvec K (K - a) = - tvec K a := by
  rw [tvec_eq K (K - a) a hK (by omega), tvec_eq K a (K - a) hK (by omega),
    mul_comm ((K - a).factorial : ℝ)]
  ring

end

end TargetO.LaughlinPlanarPair

#print axioms TargetO.LaughlinPlanarPair.relDeg_tvec
#print axioms TargetO.LaughlinPlanarPair.sum_tvec_sq
#print axioms TargetO.LaughlinPlanarPair.eigen_unique
#print axioms TargetO.LaughlinPlanarPair.eigen_proj
#print axioms TargetO.LaughlinPlanarPair.relDeg_smul_tvec
#print axioms TargetO.LaughlinPlanarPair.tvec_antisymm
