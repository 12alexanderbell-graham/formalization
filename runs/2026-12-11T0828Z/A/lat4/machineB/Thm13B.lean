import Machine4.DefsT13
import Machine4.Thm12B
import Closure.Bridge4Lwe
import Closure.Bridge4Ndmin

/-!
# A5 paper 4: reader B's Theorem 1.3 from Anthropic's `easy_turing` (writer T, glue; run 2026-12-11T0828Z)

`thm13B_of_easy'` has exactly the type of `Machine4.thm13B_of_easy` (`BThmIface.lean`) and of
`ReaderLat4B.reading_thm_1_3` once `heasy` is supplied (checked by `rfl` at the end).

The glue is that of `Machine4.Thm12B` (whose helpers in `Machine4.TB` it reuses) with three changes, as run 0428Z's
`Thm13.lean`: the quantity is the least normalized determinant (`Bridge4.ndmin_B` identifies Anthropic's
`minNormalizedDet (latticeOf B)` with reader B's `ndmin B`); the gap factor needs no rearranging (Anthropic's
`C₀ · x.factor (log n + √(k log n)) · d` is `C₀ · √(kn) · T₀ · (T₀/α)^(1/k) · d`, reader B's factor with `C₀` for
`C`); the time is `u = n^k`, and `u^(C₀ E) = n^(k C₀ E) ≤ n^(C k)` for `C ≥ C₀ E` and `n ≥ 1`.
`C = max (max C₀ (C₀ E)) 1 > 0` again serves both.
-/

noncomputable section

namespace Machine4.TB

/-- `C₀ · (√(kn) · T₀ · r) · d ≤ C · √(kn) · T₀ · r · d` after `C₀ ≤ C`. -/
theorem gap_le13 {C₀ : ℕ} {C T₀ α dd : ℝ} {kk nn : ℕ} (hC : (C₀ : ℝ) ≤ C) (hT : 0 ≤ T₀) (hα : 0 < α)
    (hdd : 0 ≤ dd) :
    (C₀ : ℝ) *
        (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ))) * dd
      ≤ C * Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd := by
  have hr : (0 : ℝ) ≤ (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) :=
    Real.rpow_nonneg (div_nonneg hT hα.le) _
  have hW : (0 : ℝ) ≤ Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd :=
    mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hT) hr) hdd
  calc (C₀ : ℝ) * (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ))) * dd
      = (C₀ : ℝ) *
          (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd) := by ring
    _ ≤ C * (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd) :=
        mul_le_mul_of_nonneg_right hC hW
    _ = C * Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd := by ring

/-- `(n^k)^(C₀E) ≤ n^(C k)` for `C ≥ C₀E` and `n ≥ 1`: the exponent of the time. -/
theorem pow_le_rpow {nn kk C₀ E : ℕ} {C : ℝ} (hn : (1 : ℝ) ≤ (nn : ℝ))
    (hC : ((C₀ * E : ℕ) : ℝ) ≤ C) :
    ((nn : ℝ) ^ kk) ^ (C₀ * E) ≤ (nn : ℝ) ^ (C * (kk : ℝ)) := by
  have hkk : (0 : ℝ) ≤ (kk : ℝ) := Nat.cast_nonneg kk
  rw [← pow_mul, ← Real.rpow_natCast (nn : ℝ) (kk * (C₀ * E))]
  refine Real.rpow_le_rpow_of_exponent_le hn ?_
  push_cast at hC ⊢
  nlinarith

end Machine4.TB

namespace Machine4

open Machine4.TB

/-! ## The glue -/

open ReaderLat4B in
/-- Writer T: reader B's Theorem 1.3 from Anthropic's `easy_turing` on oracle Turing machines. -/
theorem thm13B_of_easy' (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log n)
        let γ : ℝ := C * Real.sqrt ((k : ℝ) * n) * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := (n : ℝ) ^ (C * k) * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((ndmin B ≤ (d : ℝ) ∨ γ * (d : ℝ) < ndmin B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (ndmin B ≤ (d : ℝ))) := by
  obtain ⟨k₀, Qs, hQfin, MA, C₀, hdec⟩ := heasy c
  have : Finite Qs := hQfin
  obtain ⟨f, g, M', a, E, hf, hg, ⟨cg, eg, hcg⟩, hmach⟩ := anth_to_otmB_enc MA
  refine ⟨max (max (C₀ : ℝ) ((C₀ * E : ℕ) : ℝ)) 1,
    lt_of_lt_of_le one_pos (le_max_right _ _), M', a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E,
    (eg * C₀ + 1) * E, ?_⟩
  intro n k m p q α2 B d O hn hq hk hm hp hα0 hα1 hkb hmb hpb hαb hmod hB hd hadv
  dsimp only
  -- Anthropic's numbers
  obtain ⟨x, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      ∃ x : QL.P04.End.Numbers, x.n = n ∧ x.q = q ∧ x.k = k ∧ x.m = m ∧ x.p = p ∧ x.a = α2 :=
    ⟨⟨n, q, k, m, p, α2, hq⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hxα : x.α = Real.sqrt (x.a : ℝ) := rfl
  have hα0' : 0 < Real.sqrt (x.a : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hα0)
  have hBasic : x.Basic :=
    { n := hn, k := hk, m := hm, p := hp, pos := hα0',
      lt := (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact_mod_cast hα1),
      modulus := hmod }
  have hBounded : x.Bounded c := ⟨hkb, hmb, hpb, hαb⟩
  -- reader B's oracle as Anthropic's test
  obtain ⟨𝒪, h𝒪⟩ : ∃ 𝒪 : x.Test,
      𝒪 = fun s => (Bridge4.testB (n' := x.k * x.n) (m := x.m) (q := x.q) O s).map some := ⟨_, rfl⟩
  have hGood : x.Good 𝒪 := by
    rw [h𝒪]
    unfold QL.P04.End.Numbers.Good
    rw [hxα]
    exact good_of_lweAdvantage _ hα0' O hadv
  have hcol : QL.Common.HasIndependentColumns (B : QL.RatMatrix x.n x.n) :=
    Matrix.linearIndependent_cols_of_det_ne_zero hB
  have h0 := hdec x hBasic hBounded
  unfold QL.P04.End.Numbers.TuringDecides at h0
  have hTests := h0 𝒪 (B : QL.RatMatrix x.n x.n) d hcol hd
  unfold QL.OracleTuring.Tests at hTests
  -- the input and its translation
  set w := encGap [x.n, x.k, x.m, x.p, x.q] [x.a, d] B with hw
  have hwb : Sym.blank ∉ w := blank_not_mem_encGap _ _ _
  have hL : 1 ≤ w.length := one_le_length_encGap _ _ _ _
  have hgx : g (bEnc w) = QL.bitsOf (x.data, (B : QL.RatMatrix x.n x.n), d) :=
    hg x.n x.q x.k x.m x.p x.a B d
  -- the time budget of Anthropic's machine
  set u : ℝ := (x.n : ℝ) ^ x.k with hu
  have h3n : (3 : ℝ) ≤ (x.n : ℝ) := by exact_mod_cast hn
  have h1n : (1 : ℝ) ≤ (x.n : ℝ) := by linarith
  have hu2 : (2 : ℝ) ≤ u := by
    have h : (x.n : ℝ) ^ 1 ≤ (x.n : ℝ) ^ x.k := pow_le_pow_right₀ h1n hk
    rw [pow_one] at h
    rw [hu]
    linarith
  set bs : ℕ := QL.bitSize (x.data, (B : QL.RatMatrix x.n x.n), d) with hbsdef
  set τ : ℕ := ⌈(u + (bs : ℝ) + 2) ^ C₀⌉₊ with hτdef
  have hbs0 : (0 : ℝ) ≤ (bs : ℝ) := Nat.cast_nonneg bs
  have hpow0 : (0 : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ := pow_nonneg (by linarith) _
  have hτge : (u + (bs : ℝ) + 2) ^ C₀ ≤ (τ : ℝ) := by rw [hτdef]; exact Nat.le_ceil _
  have hτle : (τ : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ + 1 := by
    rw [hτdef]
    exact (Nat.ceil_lt_add_one hpow0).le
  have hbsle : bs ≤ cg * (3 * w.length + 1) ^ eg := by
    have h := hcg (bEnc w)
    rw [hgx, length_bEnc] at h
    exact h
  have hRuns := hTests τ hτge
  -- the fuel
  have hV : u ^ (C₀ * E) ≤ (x.n : ℝ) ^ (max (max (C₀ : ℝ) ((C₀ * E : ℕ) : ℝ)) 1 * (x.k : ℝ)) := by
    rw [hu]
    exact pow_le_rpow h1n (le_max_of_le_left (le_max_right _ _))
  have hfuel := fuel_le (a := a) (E := E) hu2 hL hτle hbsle hV
  obtain ⟨hRun, hout⟩ := hmach w τ hwb (by rw [hgx]; exact hRuns.halts) _ hfuel
  refine ⟨hRun, ?_⟩
  obtain ⟨μ, hΦ, hμ⟩ := hRuns.output (Kof (ocomp (oA O) f)) (by rw [h𝒪]; exact obeysT x O f hf)
  obtain ⟨htrue, hfalse⟩ := hout O
  rw [hgx, hμ true] at htrue
  rw [hgx, hμ false] at hfalse
  -- correctness
  intro hgap
  by_cases hle : ndmin B ≤ (d : ℝ)
  · have hyes : QL.Euclid.minNormalizedDet (QL.Common.latticeOf (B : QL.RatMatrix x.n x.n)) ≤ (d : ℝ) := by
      rw [Bridge4.ndmin_B]; exact hle
    have hp := hΦ.1 hyes
    rw [prob_eq_apply] at hp
    unfold ReaderLat4B.pCorrect
    rw [if_pos hle, htrue]
    exact hp
  · have hgap' := hgap.resolve_left hle
    have hT0nn : (0 : ℝ) ≤ Real.log x.n + Real.sqrt ((x.k : ℝ) * Real.log x.n) := by
      have h1 : (0 : ℝ) ≤ Real.log x.n := Real.log_nonneg h1n
      have h2 := Real.sqrt_nonneg ((x.k : ℝ) * Real.log x.n)
      linarith
    have hno : (C₀ : ℝ) *
        x.factor (QL.P04.lnLead false x.n + Real.sqrt ((x.k : ℝ) * Real.log x.n)) * (d : ℝ)
        < QL.Euclid.minNormalizedDet (QL.Common.latticeOf (B : QL.RatMatrix x.n x.n)) := by
      rw [Bridge4.ndmin_B]
      refine lt_of_le_of_lt ?_ hgap'
      have hT0 : QL.P04.lnLead false x.n + Real.sqrt ((x.k : ℝ) * Real.log x.n)
          = Real.log x.n + Real.sqrt ((x.k : ℝ) * Real.log x.n) := rfl
      rw [hT0]
      unfold QL.P04.End.Numbers.factor
      rw [hxα]
      exact gap_le13 (le_max_of_le_left (le_max_left _ _)) hT0nn hα0' (by exact_mod_cast hd.le)
    have hp := hΦ.2 hno hGood
    rw [prob_eq_apply] at hp
    unfold ReaderLat4B.pCorrect
    rw [if_neg hle]
    exact le_trans hp hfalse

#print axioms Machine4.thm13B_of_easy'

example (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) :
    type_of% (@Machine4.thm13B_of_easy' heasy) = type_of% @ReaderLat4B.reading_thm_1_3 := rfl

end Machine4
