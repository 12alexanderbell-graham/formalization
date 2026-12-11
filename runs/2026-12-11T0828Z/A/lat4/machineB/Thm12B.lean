import Machine4.DefsT
import Machine4.DefsT13
import Machine4.BCompose
import Closure.Bridge4Lwe
import Closure.Bridge4Lambda

/-!
# A5 paper 4: reader B's Theorem 1.2 from Anthropic's `main_turing` (writer T, glue; run 2026-12-11T0828Z)

`thm12B_of_main'` has exactly the type of `Machine4.thm12B_of_main` (`BThmIface.lean`) and of
`ReaderLat4B.reading_thm_1_2` once `hmain` is supplied (checked by `rfl` at the end).

The glue (adapted from run 0428Z's `Thm12.lean` for reader A): Anthropic's machine `M` for the parameter `c` becomes
reader B's `OracleTM` by `anth_to_otmB_enc`, which also gives the translations `f` (queries) and `g` (input) and the
time constants `a`, `E`. Reader B's instance `(n, k, m, p, q, α², B, d)` becomes Anthropic's
`x = ⟨n, q, k, m, p, α², _⟩` with the basis `B` itself (reader B's columns are Anthropic's columns; `B.det ≠ 0`
gives `HasIndependentColumns B`) and the test `𝒪 = fun s => (Bridge4.testB O s).map some`; `Bridge4.lwe_B` turns
reader B's advantage hypothesis into `x.Good 𝒪`, `Bridge4.lambda1_B` identifies `λ₁`, and `√n · √(kn) = √k · n`
identifies the two gap factors. The one real `C = max (max C₀ (C₀ E)) 1 > 0` serves both the gap and the exponent
of the time; the polynomial is `a' |w|^e'` with `a' = a ((cg 4^eg + 2)^C₀ + 3)^E`, `e' = (eg C₀ + 1) E`
(valid as `|w| ≥ 1`), where `|g (bEnc w)| ≤ cg (3|w| + 1)^eg`.

The helpers (namespace `Machine4.TB`) are also used by `Machine4.Thm13B`.
-/

noncomputable section

namespace Machine4.TB

/-! ## 0. Reader B's words are blank-free -/

theorem blank_not_mem_encNat (n : ℕ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encNat n := by
  unfold ReaderLat4B.encNat
  split_ifs
  · simp
  · intro h
    obtain ⟨b, -, hb⟩ := List.mem_map.1 h
    cases b <;> simp at hb

theorem blank_not_mem_encNatS (n : ℕ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encNatS n := by
  unfold ReaderLat4B.encNatS
  simp only [List.mem_append, List.mem_singleton, not_or]
  exact ⟨blank_not_mem_encNat n, by decide⟩

theorem blank_not_mem_encRat (r : ℚ) : ReaderLat4B.Sym.blank ∉ ReaderLat4B.encRat r := by
  unfold ReaderLat4B.encRat ReaderLat4B.encInt
  have h1 := blank_not_mem_encNat r.num.natAbs
  have h2 := blank_not_mem_encNatS r.den
  split_ifs <;> simp [h1, h2]

theorem blank_not_mem_encSamples (m n' : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) :
    ReaderLat4B.Sym.blank ∉ ReaderLat4B.encSamples m n' A b := by
  unfold ReaderLat4B.encSamples
  simp only [List.mem_flatMap, List.mem_append, not_exists, not_and, not_or]
  intro i _
  exact ⟨fun j _ => blank_not_mem_encNatS _, blank_not_mem_encNatS _⟩

theorem blank_not_mem_encGap {n : ℕ} (hdr : List ℕ) (rats : List ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    ReaderLat4B.Sym.blank ∉ ReaderLat4B.encGap hdr rats B := by
  unfold ReaderLat4B.encGap
  simp only [List.mem_flatMap, List.mem_append, not_exists, not_and, not_or]
  exact ⟨⟨fun _ _ => blank_not_mem_encNatS _, fun _ _ => blank_not_mem_encRat _⟩,
    fun _ _ _ _ => blank_not_mem_encRat _⟩

theorem one_le_length_encGap {n : ℕ} (h : ℕ) (hdr : List ℕ) (rats : List ℚ) (B : Matrix (Fin n) (Fin n) ℚ) :
    1 ≤ (ReaderLat4B.encGap (h :: hdr) rats B).length := by
  simp only [ReaderLat4B.encGap, List.flatMap_cons, ReaderLat4B.encNatS, List.length_append,
    List.length_singleton]
  omega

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

/-- Reader B's advantage hypothesis gives Anthropic's `Good` for the frozen test. -/
theorem good_of_lweAdvantage {n' m q p : ℕ} [NeZero q] (α : ℝ) (hα : 0 < α) (O : ReaderLat4B.StatelessOracle)
    (hadv : 1 / (p : ℝ) ≤ ReaderLat4B.lweAdvantage O.acc n' m q α) :
    1 / (p : ℝ) ≤ |QL.Common.RandomFunction.signedAdvantage
      (fun s => (Bridge4.testB (n' := n') (m := m) (q := q) O s).map some)
      (QL.Common.lweRounded n' m q α) (PMF.uniformOfFintype _)| := by
  have h := Bridge4.lwe_B (n' := n') (m := m) (q := q) α hα O
  unfold QL.Common.LWETest.advantage QL.Cryptography.testAdvantage QL.Cryptography.signedAdvantage
    QL.Cryptography.acceptProbability at h
  unfold QL.Common.RandomFunction.signedAdvantage QL.Common.RandomFunction.accepts
  rw [bind_map_some_prob, bind_map_some_prob, h]
  exact hadv

/-! ## 3. The oracle `Kof (ocomp (oA O) f)` obeys the spec of the frozen test -/

theorem obeysT (x : QL.P04.End.Numbers) (O : ReaderLat4B.StatelessOracle) (f : List Bool → List Bool)
    (hf : ∀ (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n'),
        f (QL.bitsOf S) = bEnc (ReaderLat4B.encSamples m n' (fun i j => (S.1 i j).val) (fun i => (S.2 i).val))) :
    (Kof (ocomp (oA O) f)).Obeys QL.OracleTuring.testBits
      (QL.Common.RandomFunction.spec
        (fun s => (Bridge4.testB (n' := x.k * x.n) (m := x.m) (q := x.q) O s).map some : x.Test)) := by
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
    have hdec : ∀ S : QL.Common.Samples (ZMod x.q) (ZMod x.q) x.m (x.k * x.n),
        (oA O).prob (bEnc (ReaderLat4B.encSamples x.m (x.k * x.n) (fun i j => (S.1 i j).val)
          (fun i => (S.2 i).val))) =
        O.acc (ReaderLat4B.encSamples x.m (x.k * x.n) (fun i j => (S.1 i j).val) (fun i => (S.2 i).val)) :=
      fun S => congrArg O.acc (decB_bEnc _ (blank_not_mem_encSamples _ _ _ _))
    simp only [hdec]
    rw [PMF.map_apply, PMF.map_apply]
    unfold Bridge4.testB Bridge4.clampP Machine4.clampP
    congr 1; ext b
    by_cases hb : b = y
    · subst hb; simp
    · have h1 : ¬ QL.bitsOf y = QL.bitsOf b := fun h => hb (hinj h).symm
      simp [Ne.symm hb, h1]

/-! ## 4. The numerical facts -/

/-- `√n · (√(kn) · T₀ · r) ≤ √k · n · T₀ · r` after `C₀ ≤ C`: one constant for both gap factors. -/
theorem gap_le {C₀ : ℕ} {C T₀ α dd : ℝ} {kk nn : ℕ} (hC : (C₀ : ℝ) ≤ C) (hT : 0 ≤ T₀) (hα : 0 < α)
    (hdd : 0 ≤ dd) :
    (C₀ : ℝ) * Real.sqrt nn *
        (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ))) * dd
      ≤ C * Real.sqrt kk * (nn : ℝ) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd := by
  have hn0 : (0 : ℝ) ≤ (nn : ℝ) := Nat.cast_nonneg nn
  have hk0 : (0 : ℝ) ≤ (kk : ℝ) := Nat.cast_nonneg kk
  have hsq : Real.sqrt nn * Real.sqrt ((kk : ℝ) * (nn : ℝ)) = Real.sqrt kk * (nn : ℝ) := by
    rw [← Real.sqrt_mul hn0, show (nn : ℝ) * ((kk : ℝ) * (nn : ℝ)) = (kk : ℝ) * ((nn : ℝ) * (nn : ℝ)) by ring,
      Real.sqrt_mul hk0, Real.sqrt_mul_self hn0]
  have hr : (0 : ℝ) ≤ (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) :=
    Real.rpow_nonneg (div_nonneg hT hα.le) _
  have hW : (0 : ℝ) ≤ Real.sqrt kk * (nn : ℝ) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hn0) hT) hr) hdd
  calc (C₀ : ℝ) * Real.sqrt nn *
        (Real.sqrt ((kk : ℝ) * (nn : ℝ)) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ))) * dd
      = (C₀ : ℝ) * (Real.sqrt nn * Real.sqrt ((kk : ℝ) * (nn : ℝ))) *
          (T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd) := by ring
    _ = (C₀ : ℝ) * (Real.sqrt kk * (nn : ℝ) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd) := by
        rw [hsq]; ring
    _ ≤ C * (Real.sqrt kk * (nn : ℝ) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd) :=
        mul_le_mul_of_nonneg_right hC hW
    _ = C * Real.sqrt kk * (nn : ℝ) * T₀ * (T₀ / α) ^ ((1 : ℝ) / (kk : ℝ)) * dd := by ring

/-- The time: `a (τ + L + 1)^E ≤ u^(C₀E) · a ((G + 2)^C₀ + L + 2)^E` when `τ ≤ (u + bs + 2)^C₀ + 1`, `bs ≤ G`
and `u ≥ 2`. -/
theorem time_arith {a E C₀ G bs Len τ : ℕ} {u : ℝ} (hu : 2 ≤ u)
    (hτ : (τ : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ + 1) (hbs : bs ≤ G) :
    ((a * (τ + Len + 1) ^ E : ℕ) : ℝ)
      ≤ u ^ (C₀ * E) * ((a * ((G + 2) ^ C₀ + Len + 2) ^ E : ℕ) : ℝ) := by
  have hu1 : (1 : ℝ) ≤ u := by linarith
  have hb0 : (0 : ℝ) ≤ (bs : ℝ) := Nat.cast_nonneg bs
  have hL0 : (0 : ℝ) ≤ (Len : ℝ) := Nat.cast_nonneg Len
  have h1 : (1 : ℝ) ≤ u ^ C₀ := one_le_pow₀ hu1
  have hT : (bs : ℝ) ≤ (G : ℝ) := Nat.cast_le.2 hbs
  have hT0 : (0 : ℝ) ≤ (G : ℝ) := Nat.cast_nonneg G
  have key : (τ : ℝ) + (Len : ℝ) + 1 ≤ u ^ C₀ * (((G : ℝ) + 2) ^ C₀ + (Len : ℝ) + 2) := by
    have e1 : u + (bs : ℝ) + 2 ≤ u * ((G : ℝ) + 2) := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ u - 1 by linarith) hT0]
    have e2 : (u + (bs : ℝ) + 2) ^ C₀ ≤ u ^ C₀ * ((G : ℝ) + 2) ^ C₀ := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) e1 _
    have e3 : (Len : ℝ) + 2 ≤ u ^ C₀ * ((Len : ℝ) + 2) := le_mul_of_one_le_left (by linarith) h1
    have e4 : u ^ C₀ * (((G : ℝ) + 2) ^ C₀ + (Len : ℝ) + 2)
        = u ^ C₀ * ((G : ℝ) + 2) ^ C₀ + u ^ C₀ * ((Len : ℝ) + 2) := by ring
    rw [e4]
    linarith
  calc ((a * (τ + Len + 1) ^ E : ℕ) : ℝ) = (a : ℝ) * ((τ : ℝ) + (Len : ℝ) + 1) ^ E := by
        push_cast; ring
    _ ≤ (a : ℝ) * (u ^ C₀ * (((G : ℝ) + 2) ^ C₀ + (Len : ℝ) + 2)) ^ E :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) key E) (Nat.cast_nonneg a)
    _ = u ^ (C₀ * E) * ((a : ℝ) * (((G : ℝ) + 2) ^ C₀ + (Len : ℝ) + 2) ^ E) := by
        rw [mul_pow, ← pow_mul]; ring
    _ = u ^ (C₀ * E) * ((a * ((G + 2) ^ C₀ + Len + 2) ^ E : ℕ) : ℝ) := by
        push_cast; ring

/-- The polynomial part as `a' L^e'` (valid for `L ≥ 1`). -/
theorem poly_le {a E C₀ cg eg L : ℕ} (hL : 1 ≤ L) :
    a * ((cg * (3 * L + 1) ^ eg + 2) ^ C₀ + L + 2) ^ E
      ≤ a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E * L ^ ((eg * C₀ + 1) * E) := by
  have h1 : 3 * L + 1 ≤ 4 * L := by omega
  have hLe : 1 ≤ L ^ eg := Nat.one_le_pow _ _ hL
  have h2 : cg * (3 * L + 1) ^ eg + 2 ≤ (cg * 4 ^ eg + 2) * L ^ eg := by
    calc cg * (3 * L + 1) ^ eg + 2 ≤ cg * (4 * L) ^ eg + 2 * L ^ eg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)) (by omega)
      _ = (cg * 4 ^ eg + 2) * L ^ eg := by rw [mul_pow]; ring
  have h3 : (cg * (3 * L + 1) ^ eg + 2) ^ C₀ ≤ (cg * 4 ^ eg + 2) ^ C₀ * L ^ (eg * C₀) := by
    calc (cg * (3 * L + 1) ^ eg + 2) ^ C₀ ≤ ((cg * 4 ^ eg + 2) * L ^ eg) ^ C₀ := Nat.pow_le_pow_left h2 _
      _ = (cg * 4 ^ eg + 2) ^ C₀ * L ^ (eg * C₀) := by rw [mul_pow, ← pow_mul]
  have h4 : L ^ (eg * C₀) ≤ L ^ (eg * C₀ + 1) := Nat.pow_le_pow_right hL (by omega)
  have h5 : L ≤ L ^ (eg * C₀ + 1) := by
    calc L = L ^ 1 := (pow_one L).symm
      _ ≤ L ^ (eg * C₀ + 1) := Nat.pow_le_pow_right hL (by omega)
  have h6 : (cg * (3 * L + 1) ^ eg + 2) ^ C₀ + L + 2
      ≤ ((cg * 4 ^ eg + 2) ^ C₀ + 3) * L ^ (eg * C₀ + 1) := by
    have h7 := Nat.mul_le_mul_left ((cg * 4 ^ eg + 2) ^ C₀) h4
    have h8 : 1 ≤ L ^ (eg * C₀ + 1) := Nat.one_le_pow _ _ hL
    nlinarith
  calc a * ((cg * (3 * L + 1) ^ eg + 2) ^ C₀ + L + 2) ^ E
      ≤ a * (((cg * 4 ^ eg + 2) ^ C₀ + 3) * L ^ (eg * C₀ + 1)) ^ E :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h6 _)
    _ = a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E * L ^ ((eg * C₀ + 1) * E) := by
        rw [mul_pow, ← pow_mul]; ring

/-- `|bEnc w| = 3 |w|`. -/
theorem length_bEnc (w : List ReaderLat4B.Sym) : (bEnc w).length = 3 * w.length := by
  rw [bEnc, List.length_flatMap]
  have : ∀ s : ReaderLat4B.Sym, (cB s).length = 3 := fun s => by cases s <;> rfl
  simp [this, List.sum_replicate, mul_comm]

/-- The whole time bound: from the fuel `a (τ + |w| + 1)^E` of `anth_to_otmB_enc` to `⌊U^C · a' |w|^e'⌋₊`, for
any real `U ≥ 1` above `u^(C₀ E)`. -/
theorem fuel_le {a E C₀ cg eg bs L τ : ℕ} {u V : ℝ} (hu : 2 ≤ u) (hL : 1 ≤ L)
    (hτ : (τ : ℝ) ≤ (u + (bs : ℝ) + 2) ^ C₀ + 1) (hbs : bs ≤ cg * (3 * L + 1) ^ eg)
    (hV : u ^ (C₀ * E) ≤ V) :
    a * (τ + L + 1) ^ E ≤ ⌊V * (((a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E : ℕ) : ℝ) *
      (L : ℝ) ^ ((eg * C₀ + 1) * E))⌋₊ := by
  apply Nat.le_floor
  have hP := poly_le (a := a) (E := E) (C₀ := C₀) (cg := cg) (eg := eg) hL
  have hP' : ((a * ((cg * (3 * L + 1) ^ eg + 2) ^ C₀ + L + 2) ^ E : ℕ) : ℝ)
      ≤ ((a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E : ℕ) : ℝ) * (L : ℝ) ^ ((eg * C₀ + 1) * E) := by
    have := Nat.cast_le (α := ℝ) |>.2 hP
    push_cast at this ⊢
    exact this
  have hu0 : (0 : ℝ) ≤ u ^ (C₀ * E) := pow_nonneg (by linarith) _
  calc ((a * (τ + L + 1) ^ E : ℕ) : ℝ)
      ≤ u ^ (C₀ * E) * ((a * ((cg * (3 * L + 1) ^ eg + 2) ^ C₀ + L + 2) ^ E : ℕ) : ℝ) :=
        time_arith hu hτ hbs
    _ ≤ u ^ (C₀ * E) * (((a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E : ℕ) : ℝ) *
          (L : ℝ) ^ ((eg * C₀ + 1) * E)) := mul_le_mul_of_nonneg_left hP' hu0
    _ ≤ V * (((a * ((cg * 4 ^ eg + 2) ^ C₀ + 3) ^ E : ℕ) : ℝ) * (L : ℝ) ^ ((eg * C₀ + 1) * E)) :=
        mul_le_mul_of_nonneg_right hV (by positivity)

end Machine4.TB

namespace Machine4

open Machine4.TB

/-! ## 5. The glue -/

open ReaderLat4B in
/-- Writer T: reader B's Theorem 1.2 from Anthropic's main theorem on oracle Turing machines. -/
theorem thm12B_of_main' (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log (Real.log n))
        let γ : ℝ := C * Real.sqrt k * n * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := ((n : ℝ) * (Real.log n) ^ k) ^ C * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((lam1 B ≤ (d : ℝ) ∨ γ * (d : ℝ) < lam1 B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (lam1 B ≤ (d : ℝ))) := by
  obtain ⟨k₀, Qs, hQfin, MA, C₀, hdec⟩ := hmain c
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
  set u : ℝ := (x.n : ℝ) * Real.log x.n ^ x.k with hu
  have h3n : (3 : ℝ) ≤ (x.n : ℝ) := by exact_mod_cast hn
  have hlogn : 1 ≤ Real.log x.n := by
    have he : Real.exp 1 < 3 := by have := Real.exp_one_lt_d9; linarith
    have h1 : (1 : ℝ) < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; exact he
    exact le_trans h1.le (Real.log_le_log (by norm_num) h3n)
  have hu2 : (2 : ℝ) ≤ u := by
    have hpk : (1 : ℝ) ≤ Real.log x.n ^ x.k := one_le_pow₀ hlogn
    rw [hu]
    nlinarith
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
  have hV : u ^ (C₀ * E) ≤ u ^ (max (max (C₀ : ℝ) ((C₀ * E : ℕ) : ℝ)) 1) := by
    rw [← Real.rpow_natCast u (C₀ * E)]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith)
      (le_max_of_le_left (le_max_right _ _))
  have hfuel := fuel_le (a := a) (E := E) hu2 hL hτle hbsle hV
  obtain ⟨hRun, hout⟩ := hmach w τ hwb (by rw [hgx]; exact hRuns.halts) _ hfuel
  refine ⟨hRun, ?_⟩
  obtain ⟨μ, hΦ, hμ⟩ := hRuns.output (Kof (ocomp (oA O) f)) (by rw [h𝒪]; exact obeysT x O f hf)
  obtain ⟨htrue, hfalse⟩ := hout O
  rw [hgx, hμ true] at htrue
  rw [hgx, hμ false] at hfalse
  -- correctness
  intro hgap
  by_cases hle : lam1 B ≤ (d : ℝ)
  · have hyes : QL.Euclid.successiveMinimum
        (QL.Common.latticeOf (B : QL.RatMatrix x.n x.n)) 1 ≤ (d : ℝ) := by
      rw [Bridge4.lambda1_B]; exact hle
    have hp := hΦ.1 hyes
    rw [prob_eq_apply] at hp
    unfold ReaderLat4B.pCorrect
    rw [if_pos hle, htrue]
    exact hp
  · have hgap' := hgap.resolve_left hle
    have hT0nn : (0 : ℝ) ≤ Real.log x.n + Real.sqrt ((x.k : ℝ) * Real.log (Real.log x.n)) := by
      have := Real.sqrt_nonneg ((x.k : ℝ) * Real.log (Real.log x.n))
      linarith
    have hno : (C₀ : ℝ) * Real.sqrt x.n *
        x.factor (QL.P04.lnLead false x.n + Real.sqrt ((x.k : ℝ) * Real.log (Real.log x.n))) *
          (d : ℝ)
        < QL.Euclid.successiveMinimum (QL.Common.latticeOf (B : QL.RatMatrix x.n x.n)) 1 := by
      rw [Bridge4.lambda1_B]
      refine lt_of_le_of_lt ?_ hgap'
      have hT0 : QL.P04.lnLead false x.n + Real.sqrt ((x.k : ℝ) * Real.log (Real.log x.n))
          = Real.log x.n + Real.sqrt ((x.k : ℝ) * Real.log (Real.log x.n)) := rfl
      rw [hT0]
      unfold QL.P04.End.Numbers.factor
      rw [hxα]
      exact gap_le (le_max_of_le_left (le_max_left _ _)) hT0nn hα0' (by exact_mod_cast hd.le)
    have hp := hΦ.2 hno hGood
    rw [prob_eq_apply] at hp
    unfold ReaderLat4B.pCorrect
    rw [if_neg hle]
    exact le_trans hp hfalse

#print axioms Machine4.thm12B_of_main'

example (hmain : ∀ c : ℝ, QL.P04.End.MainTuringStmt c) :
    type_of% (@Machine4.thm12B_of_main' hmain) = type_of% @ReaderLat4B.reading_thm_1_2 := rfl

end Machine4
