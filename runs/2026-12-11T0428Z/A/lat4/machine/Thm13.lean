import Machine4.DefsT13
import Machine4.Compose2
import Closure.Bridge4Lwe
import Closure.Bridge4Ndmin

/-!
# A5 paper 4: reader A's Theorem 1.3 from Anthropic's `easy_turing` (writer T13, glue; run 2026-12-11T0428Z)

`thm13A_of_easy'` has exactly the type of `Machine4.thm13A_of_easy` (checked by `rfl` in `Machine4.StubCheck13`),
i.e. reader A's Theorem 1.3 follows from `QL.P04.End.EasyTuringStmt` (the statement of Anthropic's
`easy_turing c false`).

The glue is that of `Machine4.Thm12` with three changes.  The quantity is the least normalized determinant:
`Bridge4.ndmin_A` identifies Anthropic's `minNormalizedDet (latticeOf Bᵃ)` with reader A's `ndmin B`.  The gap
factor needs no rearranging: Anthropic's `C₀ * x.factor (lnLead false n + √(k log n)) * d` is
`C₀ * (√(kn) · T₀ · (T₀/α)^(1/k)) * d` with `T₀ = log n + √(k log n) = T0_13 n k`, exactly reader A's factor with
`C₀` in place of `C`, so `C₀ ≤ C` suffices (`T13.gap_le`).  The time is `u = n^k`: Anthropic's machine halts within
`a (τ + |x| + 1)^E` steps with `τ ≈ (u + |x'| + 2)^C₀`, so within `u^(C₀E) · P(|x|) = n^(k C₀ E) · P(|x|)`
(`T13.time_arith`), and `n ≥ 3 ≥ 1` gives `n^(k C₀ E) ≤ n^(C k)` for `C ≥ C₀ E`.  Thus the one real
`C = max C₀ (C₀ E)` serves both the gap and the exponent of the time.

Helpers live in `Machine4.T13` so that this module and `Machine4.Thm12` may be imported together.
-/

noncomputable section

namespace Machine4.T13

open ReaderLat4A

/-! ## 1. Probabilities: the weight of one output -/

/-- `μ.prob {y} = μ y`. -/
theorem prob_singleton {γ : Type} (μ : PMF γ) (y : γ) : μ.prob {y} = (μ y).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton μ y)

/-- `μ.prob {o | o = y} = μ y` (the set is the singleton `{y}`). -/
theorem prob_eq_apply {γ : Type} (μ : PMF γ) (y : γ) : μ.prob {o | o = y} = (μ y).toReal :=
  congrArg ENNReal.toReal (PMF.toOuterMeasure_apply_singleton μ y)

/-- The weight of `some y` under `p.map some`. -/
theorem map_some_apply (p : PMF Bool) (y : Bool) : (p.map some) (some y) = p y := by
  rw [PMF.map_apply, tsum_eq_single y (fun b hb => by simp [Ne.symm hb])]
  simp

/-- A test that answers `some b` accepts as the test that answers `b`. -/
theorem bind_map_some_prob {X : Type} (ν : PMF X) (D : X → PMF Bool) :
    (ν.bind fun s => (D s).map some).prob {o | o = some true} = (ν.bind D).prob {true} := by
  rw [prob_eq_apply, prob_singleton, ← PMF.map_bind, map_some_apply]

/-! ## 2. The advantage of the frozen test -/

/-- Reader A's advantage hypothesis gives Anthropic's `Good` for the frozen test. -/
theorem good_of_lweAdvantage {n' m q p : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : StatelessOracle)
    (hadv : lweAdvantage n' m q α O ≥ 1 / (p : ℝ)) :
    1 / (p : ℝ) ≤ |QL.Common.RandomFunction.signedAdvantage
      (fun s => (Bridge4.testA (n' := n') (m := m) (q := q) O s).map some)
      (QL.Common.lweRounded n' m q α) (PMF.uniformOfFintype _)| := by
  have h := Bridge4.lwe_A (n' := n') (m := m) (q := q) α hα O
  unfold QL.Common.LWETest.advantage QL.Cryptography.testAdvantage QL.Cryptography.signedAdvantage
    QL.Cryptography.acceptProbability at h
  unfold QL.Common.RandomFunction.signedAdvantage QL.Common.RandomFunction.accepts
  rw [bind_map_some_prob, bind_map_some_prob, h]
  exact hadv

/-! ## 3. The oracle `Kof (ocomp O f)` obeys the spec of the frozen test (copied from the referee) -/

theorem obeysT (x : QL.P04.End.Numbers) (O : StatelessOracle) (f : List Bool → List Bool)
    (hf : ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = encSamples (fun i => ((fun j => (S.1 i j).val), (S.2 i).val))) :
    (Kof (ocomp O f)).Obeys QL.OracleTuring.testBits
      (QL.Common.RandomFunction.spec
        (fun s => (Bridge4.testA (n' := x.k * x.n) (m := x.m) (q := x.q) O s).map some : x.Test)) := by
  have hinj : Function.Injective (QL.bitsOf : Bool → List Bool) := by
    intro a b h; cases a <;> cases b <;> simp_all [QL.bitsOf, QL.Enc.enc, QL.BinaryTree.bit,
      QL.BinaryTree.prefixCode]
  constructor
  · intro l s a ha
    simp only [Kof, PMF.support_map, Set.mem_image] at ha
    obtain ⟨b, -, rfl⟩ := ha
    refine ⟨?_, Or.inr ⟨QL.enc b, rfl⟩⟩
    cases b <;> decide
  · intro l q
    refine ⟨_, rfl, fun y _ => ?_⟩
    simp only [Kof, ocomp, hf]
    rw [PMF.map_apply, PMF.map_apply]
    unfold Bridge4.testA Bridge4.clampP Machine4.clampP
    congr 1; ext b
    by_cases hb : b = y
    · subst hb; simp
    · have h1 : ¬ QL.bitsOf y = QL.bitsOf b := fun h => hb (hinj h).symm
      simp [hb, Ne.symm hb, h1]

/-! ## 4. The two numerical facts -/

/-- `C₀ · (√(kn) · T₀ · r) · d ≤ C · √(kn) · T₀ · r · d` after `C₀ ≤ C`: Anthropic's gap factor of Theorem 1.3
is reader A's, so one constant serves the gap and the time. -/
theorem gap_le {C₀ : ℕ} {C T₀ α dd : ℝ} {kk nn : ℕ} (hC : (C₀ : ℝ) ≤ C) (hT : 0 ≤ T₀) (hα : 0 < α)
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

/-- The time: `a (τ + |x| + 1)^E ≤ u^(C₀E) · P(|x|)` when `τ ≤ (u + bs + 2)^C₀ + 1`, `bs ≤ cg (|x|+1)^eg`
and `u ≥ 2`. -/
theorem time_arith {a E C₀ cg eg bs Len τ : ℕ} {u : ℝ} (hu : 2 ≤ u)
    (hτ : (τ : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ + 1) (hbs : bs ≤ cg * (Len + 1) ^ eg) :
    ((a * (τ + Len + 1) ^ E : ℕ) : ℝ)
      ≤ u ^ (C₀ * E) * ((a * ((cg * (Len + 1) ^ eg + 2) ^ C₀ + Len + 2) ^ E : ℕ) : ℝ) := by
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hb0 : (0 : ℝ) ≤ (bs : ℝ) := Nat.cast_nonneg bs
  have hL0 : (0 : ℝ) ≤ (Len : ℝ) := Nat.cast_nonneg Len
  have h1 : (1 : ℝ) ≤ u ^ C₀ := one_le_pow₀ hu1
  have hT : (bs : ℝ) ≤ (cg : ℝ) * ((Len : ℝ) + 1) ^ eg := by
    have h : ((bs : ℕ) : ℝ) ≤ ((cg * (Len + 1) ^ eg : ℕ) : ℝ) := Nat.cast_le.2 hbs
    push_cast at h
    exact h
  have hT0 : (0 : ℝ) ≤ (cg : ℝ) * ((Len : ℝ) + 1) ^ eg := by positivity
  have key : (τ : ℝ) + (Len : ℝ) + 1
      ≤ u ^ C₀ * (((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ + (Len : ℝ) + 2) := by
    have e1 : u + (bs : ℝ) + 2 ≤ u * ((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 1 by linarith) hT0]
    have e2 : (u + (bs : ℝ) + 2) ^ C₀ ≤ u ^ C₀ * ((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) e1 _
    have e3 : (Len : ℝ) + 2 ≤ u ^ C₀ * ((Len : ℝ) + 2) := le_mul_of_one_le_left (by linarith) h1
    have e4 : u ^ C₀ * (((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ + (Len : ℝ) + 2)
        = u ^ C₀ * ((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ + u ^ C₀ * ((Len : ℝ) + 2) := by ring
    rw [e4]
    linarith
  calc ((a * (τ + Len + 1) ^ E : ℕ) : ℝ) = (a : ℝ) * ((τ : ℝ) + (Len : ℝ) + 1) ^ E := by
        push_cast; ring
    _ ≤ (a : ℝ) * (u ^ C₀ * (((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ + (Len : ℝ) + 2)) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) key E) (Nat.cast_nonneg a)
    _ = u ^ (C₀ * E) *
          ((a : ℝ) * (((cg : ℝ) * ((Len : ℝ) + 1) ^ eg + 2) ^ C₀ + (Len : ℝ) + 2) ^ E) := by
        rw [mul_pow, ← pow_mul]; ring
    _ = u ^ (C₀ * E) * ((a * ((cg * (Len + 1) ^ eg + 2) ^ C₀ + Len + 2) ^ E : ℕ) : ℝ) := by
        push_cast; ring

/-- `n^(k · C₀E) ≤ n^(C k)` for `C ≥ C₀E` and `n ≥ 1`: the exponent of the time. -/
theorem pow_le_rpow {nn kk C₀ E : ℕ} {C : ℝ} (hn : (1 : ℝ) ≤ (nn : ℝ))
    (hC : ((C₀ * E : ℕ) : ℝ) ≤ C) :
    ((nn : ℝ) ^ kk) ^ (C₀ * E) ≤ (nn : ℝ) ^ (C * (kk : ℝ)) := by
  have hkk : (0 : ℝ) ≤ (kk : ℝ) := Nat.cast_nonneg kk
  rw [← pow_mul, ← Real.rpow_natCast (nn : ℝ) (kk * (C₀ * E))]
  refine Real.rpow_le_rpow_of_exponent_le hn ?_
  push_cast at hC ⊢
  nlinarith

end Machine4.T13

namespace Machine4

open ReaderLat4A
open Machine4.T13

/-! ## 5. The glue -/

open ReaderLat4A in
/-- Writer T13: reader A's Theorem 1.3 from Anthropic's `easy_turing` on oracle Turing machines. -/
theorem thm13A_of_easy' (heasy : ∀ c : ℝ, QL.P04.End.EasyTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ (C : ℝ) (P : Polynomial ℕ) (M : POTM),
      ∀ (n q k m p : ℕ) (α : ℝ) (a2 : ℚ),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α → α < 1 → ((a2 : ℚ) : ℝ) = α ^ 2 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / α ≤ (n : ℝ) ^ c → α * q ≥ (2 : ℝ) ^ ((n : ℝ) / 2) →
        ∀ B : Fin n → Fin n → ℚ, LinearIndependent ℚ B → ∀ d : ℚ, 0 < d →
        ∀ O : StatelessOracle, lweAdvantage (k * n) m q α O ≥ 1 / (p : ℝ) →
          ((ndmin B ≤ d ∨
              ndmin B > C * Real.sqrt ((k : ℝ) * n) * T0_13 n k *
                (T0_13 n k / α) ^ ((1 : ℝ) / k) * d) →
            correctProb M O (thmInput n q k m p a2 B d) (ndmin B) d ≥ 2 / 3) ∧
          RunsWithin M (thmInput n q k m p a2 B d)
            ((n : ℝ) ^ (C * k) * ((P.eval (thmInput n q k m p a2 B d).length : ℕ) : ℝ)) := by
  obtain ⟨k₀, Qs, hQfin, MA, C₀, hdec⟩ := heasy c
  haveI : Finite Qs := hQfin
  obtain ⟨f, g, M', a, E, hf, hg, ⟨cg, eg, hcg⟩, hmach⟩ := anth_to_potm_enc MA
  refine ⟨max (C₀ : ℝ) ((C₀ * E : ℕ) : ℝ),
      Polynomial.C a * ((Polynomial.C cg * (Polynomial.X + 1) ^ eg + 2) ^ C₀ + Polynomial.X + 2) ^ E,
      M', ?_⟩
  intro n q k m p α a2 hn hq hk hm hp hα0 hα1 ha2 hkb hmb hpb hαb hmod B hB d hd O hadv
  -- Anthropic's numbers
  obtain ⟨x, rfl, rfl, rfl, rfl, rfl, rfl⟩ :
      ∃ x : QL.P04.End.Numbers, x.n = n ∧ x.q = q ∧ x.k = k ∧ x.m = m ∧ x.p = p ∧ x.a = a2 :=
    ⟨⟨n, q, k, m, p, a2, hq⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hxα : x.α = α := by
    unfold QL.P04.End.Numbers.α
    rw [ha2, Real.sqrt_sq hα0.le]
  have hBasic : x.Basic :=
    { n := hn, k := hk, m := hm, p := hp, pos := hxα ▸ hα0, lt := hxα ▸ hα1,
      modulus := by rw [hxα]; exact hmod }
  have hBounded : x.Bounded c := ⟨hkb, hmb, hpb, by rw [hxα]; exact hαb⟩
  -- reader A's oracle as Anthropic's test
  obtain ⟨𝒪, h𝒪⟩ : ∃ 𝒪 : x.Test,
      𝒪 = fun s => (Bridge4.testA (n' := x.k * x.n) (m := x.m) (q := x.q) O s).map some := ⟨_, rfl⟩
  have hGood : x.Good 𝒪 := by
    rw [h𝒪]
    unfold QL.P04.End.Numbers.Good
    rw [hxα]
    exact good_of_lweAdvantage α hα0 O hadv
  have hcol : QL.Common.HasIndependentColumns (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n) := hB
  have h0 := hdec x hBasic hBounded
  unfold QL.P04.End.Numbers.TuringDecides at h0
  have hTests := h0 𝒪 (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n) d hcol hd
  unfold QL.OracleTuring.Tests at hTests
  -- the input and its translation
  have hgx : g (thmInput x.n x.q x.k x.m x.p x.a B d)
      = QL.bitsOf (x.data, (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n), d) :=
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
  set bs : ℕ := QL.bitSize (x.data, (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n), d) with hbsdef
  set τ : ℕ := ⌈(u + (bs : ℝ) + 2) ^ C₀⌉₊ with hτdef
  have hbs0 : (0 : ℝ) ≤ (bs : ℝ) := Nat.cast_nonneg bs
  have hpow0 : (0 : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ := pow_nonneg (by linarith) _
  have hτge : (u + (bs : ℝ) + 2) ^ C₀ ≤ (τ : ℝ) := by rw [hτdef]; exact Nat.le_ceil _
  have hRuns := hTests τ hτge
  obtain ⟨μ, hΦ, hμ⟩ := hRuns.output (Kof (ocomp O f)) (by rw [h𝒪]; exact obeysT x O f hf)
  obtain ⟨hout, hhalt⟩ :=
    hmach (thmInput x.n x.q x.k x.m x.p x.a B d) τ (by rw [hgx]; exact hRuns.halts)
  have htrue : outProb M' O (thmInput x.n x.q x.k x.m x.p x.a B d) true = (μ (some true)).toReal := by
    rw [(hout O).1, hgx, hμ true]
  have hfalse : (μ (some false)).toReal
      ≤ outProb M' O (thmInput x.n x.q x.k x.m x.p x.a B d) false := by
    have h := (hout O).2
    rw [hgx, hμ false] at h
    exact h
  constructor
  · -- correctness
    intro hgap
    by_cases hle : ndmin B ≤ (d : ℝ)
    · have hyes : QL.Euclid.minNormalizedDet
          (QL.Common.latticeOf (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n)) ≤ (d : ℝ) := by
        rw [Bridge4.ndmin_A]; exact hle
      have hp := hΦ.1 hyes
      rw [prob_eq_apply] at hp
      unfold ReaderLat4A.correctProb
      rw [if_pos hle, htrue]
      exact hp
    · have hgap' := hgap.resolve_left hle
      have hT0nn : (0 : ℝ) ≤ T0_13 x.n x.k := by
        unfold ReaderLat4A.T0_13
        have h1 : (0 : ℝ) ≤ Real.log x.n := Real.log_nonneg h1n
        have h2 := Real.sqrt_nonneg ((x.k : ℝ) * Real.log x.n)
        linarith
      have hno : (C₀ : ℝ) *
          x.factor (QL.P04.lnLead false x.n + Real.sqrt ((x.k : ℝ) * Real.log x.n)) * (d : ℝ)
          < QL.Euclid.minNormalizedDet
              (QL.Common.latticeOf (Matrix.of fun i j => B j i : QL.RatMatrix x.n x.n)) := by
        rw [Bridge4.ndmin_A]
        refine lt_of_le_of_lt ?_ hgap'
        have hT0 : QL.P04.lnLead false x.n +
            Real.sqrt ((x.k : ℝ) * Real.log x.n) = T0_13 x.n x.k := rfl
        rw [hT0]
        unfold QL.P04.End.Numbers.factor
        rw [hxα]
        exact gap_le (le_max_left _ _) hT0nn hα0 (by exact_mod_cast hd.le)
      have hp := hΦ.2 hno hGood
      rw [prob_eq_apply] at hp
      unfold ReaderLat4A.correctProb
      rw [if_neg hle]
      exact le_trans hp hfalse
  · -- time
    refine ⟨a * (τ + (thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ E, ?_, hhalt⟩
    have hPe : (Polynomial.C a *
          ((Polynomial.C cg * (Polynomial.X + 1) ^ eg + 2) ^ C₀ + Polynomial.X + 2) ^ E).eval
            (thmInput x.n x.q x.k x.m x.p x.a B d).length
        = a * ((cg * ((thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ eg + 2) ^ C₀
            + (thmInput x.n x.q x.k x.m x.p x.a B d).length + 2) ^ E := by
      simp
    rw [hPe]
    have hbsle : bs ≤ cg * ((thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ eg := by
      have h := hcg (thmInput x.n x.q x.k x.m x.p x.a B d)
      rw [hgx] at h
      exact h
    have hτle : (τ : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ + 1 := by
      rw [hτdef]
      exact (Nat.ceil_lt_add_one hpow0).le
    calc ((a * (τ + (thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ E : ℕ) : ℝ)
        ≤ u ^ (C₀ * E) *
            ((a * ((cg * ((thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ eg + 2) ^ C₀
              + (thmInput x.n x.q x.k x.m x.p x.a B d).length + 2) ^ E : ℕ) : ℝ) :=
          time_arith hu2 hτle hbsle
      _ ≤ (x.n : ℝ) ^ (max (C₀ : ℝ) ((C₀ * E : ℕ) : ℝ) * (x.k : ℝ)) *
            ((a * ((cg * ((thmInput x.n x.q x.k x.m x.p x.a B d).length + 1) ^ eg + 2) ^ C₀
              + (thmInput x.n x.q x.k x.m x.p x.a B d).length + 2) ^ E : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
          rw [hu]
          exact pow_le_rpow h1n (le_max_right _ _)


#print axioms Machine4.thm13A_of_easy'

end Machine4
