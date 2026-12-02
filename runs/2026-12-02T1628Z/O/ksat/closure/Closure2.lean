import Readings.ksat
import ComparatorChallenges.SATVariance

/-!
# ksat (O114), closure 2 of 3: the variance of the hitting time

Imports only the challenge `SATVariance`; frozen theorem used: `OAI.RandomKSAT.variance_main`.
(Same clause-model bridge as `Closure.lean`.)

Pin note: at OpenAI's pin `Readings.lean` itself does not elaborate (reader A's
`MeasureTheory.Measure.uniformOfFinset` does not exist there); with a scratch copy of the readings that
defines it with the same body, all three closures compile at the pin as well as here.

Clause models (all bridged exactly, for every `n k m`, by `KsatBridge.ratio*_eq`, so the junk range
`n < k` and `m = 0` agree as well: all four give `1` for `m = 0` and `0/0 = 0` for `m > 0`, `n < k`):
* frozen / hub `KsatBridge.OC n k`: `Fin n → Option Bool` with exactly `k` `some`s;
* reader A `Σ s : {s // s.card = k}, (s → Bool)` (bijection `gA`, denominator `(2^k * C(n,k))^m` via
  `cardA`); reader B `k`-sets of literals on `k` distinct variables (bijection `gB`); reader C ordered
  `k`-tuples of literals on distinct variables (`gC`, every fibre has exactly `k!` elements, `gC_fiber`),
  each preserving satisfaction (`gA_sat`, `gB_sat`, `gC_sat`), so the counting ratios are equal
  (`ratio_eq_of_fiber`). `⌊c n⌋₊` is the same `Nat.floor` in all statements.

Measure-theoretic bridges, all proved here (no missing Mathlib bridge):
* frozen model: `Stream n k = ℕ → Clause n k` (reader A's clause type, definitionally),
  `streamLaw = Measure.infinitePi (uniformOn univ)`, `H = (firstFailure ·).toNat`, `T = (min … ⌊B n⌋₊).toNat`.
* law of the prefix (`infinitePi_prefix`, from `Measure.infinitePi_pi` on the disjoint singleton
  cylinders): `ℙ(F_m sat) = #{sat m-tuples} / N^m` (`prefix_prob_eq_ratio`), i.e. the readers' `P_n(m)`.
* `m < firstFailure ↔ F_m sat` (`lt_ff_iff`); first-moment bound `ℙ(F_m sat) ≤ 2^n (1-2^{-k})^m`
  (`prefix_le`, via `#{clauses violated by σ} = C(n,k)`); hence `H_n < ∞` a.s. (`ae_ff_ne_top`) and
  `H_n ∈ L^p` for every `p` (`memLp_H`). So the frozen `variance` is the true variance (no junk: the
  `toNat ⊤ = 0` value lives on a null set and `H_n ∈ L²`).
* tail sums (`integral_toNat`, `integral_toNat_sq`): `E H = Σ ℙ(H > m)`, `E H² = Σ (2m+1) ℙ(H > m)`,
  so `Var H = ` reader C's `varH` (`var_H_eq`, `varC_H`) and `Var T = ` reader C's finite-sum `varT`
  (`var_T_eq`, `varC_T`).
* reader A: `uniformOfFinset univ = uniformOn univ` (`clauseLawA_eq`), `hittingTime = firstFailure`
  (`hitting_eq`), so `variance Hr (seqLaw hn) = variance H (streamLaw n k)` (`varA_H`, `varA_T`).
* reader B: clause bijection `eB`, `(clauseSeq).map Φ = streamLaw` (`Measure.infinitePi_map_pi`,
  `clauseSeqB_map`); B's `ℕ`-valued `sInf` hitting time equals `(firstFailure ∘ Φ).toNat` EVERYWHERE
  (both give `0` when no prefix fails, `HB_eq`); B's `T = min H ⌊Bn⌋₊` differs from the frozen `T` only on
  the null set `{firstFailure = ⊤}` (`TB_ae`); `variance_map` transports.
* constants: frozen upper constants are only `≥ 0`; `frozen_pos` replaces `C` by `C + 1` (`n ℓ_k(n) ≥ 0`).
  Abstract `k = 3`: `ℓ_3(n) = 1 + log n ≤ 2 log n` for `n ≥ 3` (`log_ge_one`). `U_k` of B, C are the frozen
  `U_k` (`UB_eq`, `UC_eq`, `inv_pow`).
Links (all closed, form (a)):
* `ReaderA.reading_H_finite_moments`, `ReaderA.reading_variance_identity`, `ReaderB.readingIdentity`:
  proved outright (model facts; no frozen theorem is used: only the three standard axioms appear).
* `ReaderA.reading_variance_theorem` (incl. its a.s.-finite / `MemLp 2` conjunct),
  `ReaderA.reading_variance_abstract_k_ge_4`, `ReaderA.reading_variance_abstract_k_eq_3` ← `variance_main`.
* `ReaderB.readingVarianceTheorem` (incl. `MemLp 2`), `readingVarianceAbstractK4`, `readingVarianceAbstractK3`
  ← `variance_main`.
* `ReaderC.reading_variance_theorem`, `reading_variance_capped_upper`, `reading_variance_abstract_k4`,
  `reading_variance_abstract_k3`, `reading_variance_abstract_clipping` ← `variance_main`.
Gaps: none.
-/

/-! ## Bridge: the four clause models give the same satisfiability ratio (identical block in
`Closure.lean`, `Closure2.lean`, `Closure3.lean`; it refers to no frozen definition). -/

namespace KsatBridge

/-- The hub clause model, literally the frozen `FixedClauseThreshold.ProperClause`. -/
abbrev OC (n k : ℕ) :=
  { C : Fin n → Option Bool // (Finset.univ.filter fun i => (C i).isSome).card = k }

/-- Satisfaction in the hub model, literally the frozen `SatisfiesClause`. -/
def OSat {n k : ℕ} (σ : Fin n → Bool) (C : OC n k) : Prop := ∃ i : Fin n, C.val i = some (σ i)

/-- The counting ratio `#{satisfiable m-tuples} / #clauses ^ m` of a clause model. -/
noncomputable def ratio {n : ℕ} (α : Type*) (sat : (Fin n → Bool) → α → Prop) (m : ℕ) : ℝ :=
  (Nat.card {F : Fin m → α // ∃ σ : Fin n → Bool, ∀ j, sat σ (F j)} : ℝ) / (Nat.card α : ℝ) ^ m

/-- A satisfaction-preserving map all of whose fibres have the same positive size `d` (e.g.
`k!`-to-1) does not change the ratio. -/
theorem ratio_eq_of_fiber {n : ℕ} {α β : Type*} [Finite α] [Finite β]
    (satα : (Fin n → Bool) → α → Prop) (satβ : (Fin n → Bool) → β → Prop)
    (g : α → β) (hg : ∀ σ a, satα σ a ↔ satβ σ (g a)) (d : ℕ) (hd : d ≠ 0)
    (hfib : ∀ b, Nat.card {a // g a = b} = d) (m : ℕ) :
    ratio α satα m = ratio β satβ m := by
  classical
  haveI := Fintype.ofFinite β
  have hcard : Nat.card α = Nat.card β * d := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv g).symm, Nat.card_sigma]
    simp [hfib, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  set SA := {F : Fin m → α // ∃ σ : Fin n → Bool, ∀ j, satα σ (F j)}
  set SB := {F : Fin m → β // ∃ σ : Fin n → Bool, ∀ j, satβ σ (F j)}
  let φ : SA → SB := fun F => ⟨g ∘ F.1, by
    obtain ⟨σ, h⟩ := F.2; exact ⟨σ, fun j => (hg σ _).1 (h j)⟩⟩
  have hfibF : ∀ G : SB, Nat.card {F : SA // φ F = G} = d ^ m := by
    intro G
    have e1 : {F : SA // φ F = G} ≃ {F : Fin m → α // ∀ j, g (F j) = G.1 j} :=
      { toFun := fun F => ⟨F.1.1, fun j => congrFun (congrArg Subtype.val F.2) j⟩
        invFun := fun F => ⟨⟨F.1, by
            obtain ⟨σ, h⟩ := G.2
            exact ⟨σ, fun j => (hg σ _).2 (by rw [F.2 j]; exact h j)⟩⟩,
          Subtype.ext (funext F.2)⟩
        left_inv := fun F => rfl
        right_inv := fun F => rfl }
    rw [Nat.card_congr (e1.trans (Equiv.subtypePiEquivPi (p := fun j a => g a = G.1 j))), Nat.card_pi]
    simp [hfib]
  haveI : Finite SA := Subtype.finite
  haveI : Fintype SB := Fintype.ofFinite SB
  have hnum : Nat.card SA = Nat.card SB * d ^ m := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv φ).symm, Nat.card_sigma]
    simp [hfibF, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card]
  unfold ratio
  rw [hnum, hcard]
  push_cast
  have hd' : ((d : ℝ) ^ m) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd)
  rw [mul_pow, mul_div_mul_right _ _ hd']

/-- A bijective satisfaction-preserving map does not change the ratio. -/
theorem ratio_eq_of_bijective {n : ℕ} {α β : Type*} [Finite α] [Finite β]
    (satα : (Fin n → Bool) → α → Prop) (satβ : (Fin n → Bool) → β → Prop)
    (g : α → β) (hg : ∀ σ a, satα σ a ↔ satβ σ (g a)) (hbij : Function.Bijective g) (m : ℕ) :
    ratio α satα m = ratio β satβ m := by
  refine ratio_eq_of_fiber satα satβ g hg 1 one_ne_zero (fun b => ?_) m
  obtain ⟨a, ha⟩ := hbij.2 b
  exact Nat.card_eq_one_iff_unique.2
    ⟨⟨fun x y => Subtype.ext (hbij.1 (x.2.trans y.2.symm))⟩, ⟨⟨a, ha⟩⟩⟩

/-! ### Reader A's clauses `Σ s : {s // s.card = k}, (s → Bool)` -/

/-- Reader A's clause as a partial sign map. -/
def gA {n k : ℕ} (x : ReaderA.ProperClause n k) : OC n k :=
  ⟨fun i => if h : i ∈ x.1.1 then some (x.2 ⟨i, h⟩) else none, by
    have : (Finset.univ.filter fun i =>
        (if h : i ∈ x.1.1 then some (x.2 ⟨i, h⟩) else none : Option Bool).isSome) = x.1.1 := by
      ext i; by_cases h : i ∈ x.1.1 <;> simp [h]
    rw [this]; exact x.1.2⟩

theorem gA_bijective (n k : ℕ) : Function.Bijective (gA (n := n) (k := k)) := by
  constructor
  · rintro ⟨⟨s, hs⟩, f⟩ ⟨⟨t, ht⟩, f'⟩ h
    have h' := congrArg Subtype.val h
    have hst : s = t := by
      ext i
      have := congrFun h' i
      by_cases hi : i ∈ s <;> by_cases hi' : i ∈ t <;> simp [gA, hi, hi'] at this ⊢
    subst hst
    have : f = f' := by
      funext ⟨i, hi⟩
      have := congrFun h' i
      simpa [gA, hi] using this
    subst this; rfl
  · rintro ⟨C, hC⟩
    refine ⟨⟨⟨Finset.univ.filter fun i => (C i).isSome, hC⟩,
      fun v => (C v.1).get (Finset.mem_filter.1 v.2).2⟩, ?_⟩
    apply Subtype.ext; funext i
    simp only [gA]
    by_cases h : (C i).isSome = true
    · rw [dif_pos (by simpa using h)]; simp
    · rw [dif_neg (by simpa using h)]
      simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at h
      exact h.symm

theorem gA_sat {n k : ℕ} (σ : Fin n → Bool) (x : ReaderA.ProperClause n k) :
    ReaderA.ClauseSat σ x ↔ OSat σ (gA x) := by
  obtain ⟨⟨s, hs⟩, f⟩ := x
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v.1, by simp [gA, v.2, hv]⟩
  · rintro ⟨i, hi⟩
    by_cases h : i ∈ s
    · refine ⟨⟨i, h⟩, ?_⟩
      simp only [gA, dif_pos h, Option.some.injEq] at hi
      exact hi.symm
    · simp [gA, h] at hi

theorem cardA (n k : ℕ) : Nat.card (ReaderA.ProperClause n k) = 2 ^ k * Nat.choose n k := by
  classical
  show Nat.card (Σ s : {s : Finset (Fin n) // s.card = k}, (↥s.1 → Bool)) = _
  rw [Nat.card_sigma]
  have : ∀ s : {s : Finset (Fin n) // s.card = k}, Nat.card (↥s.1 → Bool) = 2 ^ k := by
    intro s; rw [Nat.card_fun]; simp [s.2]
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [Fintype.card_finset_len, Fintype.card_fin, mul_comm]

theorem ratioA (n k m : ℕ) :
    ReaderA.P k n m = ratio (ReaderA.ProperClause n k) ReaderA.ClauseSat m := by
  unfold ReaderA.P ratio
  rw [cardA]; rfl

/-! ### Reader B's clauses: `k`-sets of literals on `k` distinct variables -/

/-- Reader B's literal set as a partial sign map. -/
def gBf {n : ℕ} (s : Finset (Fin n × Bool)) (i : Fin n) : Option Bool :=
  if (i, true) ∈ s then some true else if (i, false) ∈ s then some false else none

theorem gBf_eq_some {n : ℕ} {s : Finset (Fin n × Bool)} (hs : Set.InjOn Prod.fst (↑s : Set (Fin n × Bool)))
    (i : Fin n) (b : Bool) : gBf s i = some b ↔ (i, b) ∈ s := by
  unfold gBf
  by_cases ht : (i, true) ∈ s
  · rw [if_pos ht]
    cases b
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff]
      intro hf
      have := hs ht hf rfl
      simp at this
    · simp [ht]
  · rw [if_neg ht]
    by_cases hf : (i, false) ∈ s
    · rw [if_pos hf]; cases b <;> simp_all
    · rw [if_neg hf]; cases b <;> simp_all

theorem injOn_of_B {n k : ℕ} (C : ReaderB.Clause n k) : Set.InjOn Prod.fst (↑C.1 : Set (Fin n × Bool)) := by
  classical
  exact Finset.card_image_iff.1 (C.2.2.trans C.2.1.symm)

/-- Reader B's clause as a partial sign map. -/
def gB {n k : ℕ} (C : ReaderB.Clause n k) : OC n k :=
  ⟨gBf C.1, by
    classical
    have : (Finset.univ.filter fun i => (gBf C.1 i).isSome) = C.1.image Prod.fst := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro h
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
        exact ⟨(i, b), (gBf_eq_some (injOn_of_B C) i b).1 hb, rfl⟩
      · rintro ⟨⟨j, b⟩, hjb, rfl⟩
        rw [(gBf_eq_some (injOn_of_B C) j b).2 hjb]; rfl
    rw [this]; exact C.2.2⟩

theorem gB_bijective (n k : ℕ) : Function.Bijective (gB (n := n) (k := k)) := by
  classical
  constructor
  · intro C D h
    have h' := congrArg Subtype.val h
    apply Subtype.ext
    ext ⟨i, b⟩
    rw [← gBf_eq_some (injOn_of_B C), ← gBf_eq_some (injOn_of_B D)]
    exact Iff.of_eq (congrArg (· = some b) (congrFun h' i))
  · rintro ⟨C, hC⟩
    set s : Finset (Fin n × Bool) := Finset.univ.filter fun l => C l.1 = some l.2 with hsdef
    have hinj : Set.InjOn Prod.fst (↑s : Set (Fin n × Bool)) := by
      rintro ⟨i, b⟩ hib ⟨j, c⟩ hjc (hij : i = j)
      subst hij
      simp only [hsdef, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hib hjc
      rw [hib] at hjc; cases hjc; rfl
    have himg : s.image Prod.fst = Finset.univ.filter fun i => (C i).isSome := by
      ext i
      simp only [hsdef, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, b⟩, hjb, rfl⟩; simp [hjb]
      · intro h
        obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 h
        exact ⟨(i, b), hb, rfl⟩
    have hcard : s.card = k := by
      rw [← Finset.card_image_of_injOn hinj, himg, hC]
    refine ⟨⟨s, hcard, by rw [himg, hC]⟩, ?_⟩
    apply Subtype.ext; funext i
    show gBf s i = C i
    cases h : C i with
    | none =>
      cases h' : gBf s i with
      | none => rfl
      | some b =>
        have := (gBf_eq_some hinj i b).1 h'
        simp [hsdef, h] at this
    | some b =>
      exact (gBf_eq_some hinj i b).2 (by simp [hsdef, h])

theorem gB_sat {n k : ℕ} (σ : Fin n → Bool) (C : ReaderB.Clause n k) :
    C.Holds σ ↔ OSat σ (gB C) := by
  constructor
  · rintro ⟨⟨i, b⟩, hl, hσ⟩
    refine ⟨i, ?_⟩
    show gBf C.1 i = some (σ i)
    rw [gBf_eq_some (injOn_of_B C)]
    simp only at hσ; rw [hσ]; exact hl
  · rintro ⟨i, hi⟩
    exact ⟨(i, σ i), (gBf_eq_some (injOn_of_B C) i (σ i)).1 hi, rfl⟩

theorem ratioB (n k m : ℕ) :
    ReaderB.P n k m = ratio (ReaderB.Clause n k) (fun σ C => C.Holds σ) m := by
  classical
  unfold ReaderB.P ratio
  rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
  rfl

/-! ### Reader C's clauses: ordered `k`-tuples of literals on distinct variables (`k!`-to-1) -/

/-- Reader C's literal tuple as a partial sign map. -/
def gCf {n k : ℕ} (c : Fin k → Fin n × Bool) (i : Fin n) : Option Bool :=
  if ∃ j, c j = (i, true) then some true else if ∃ j, c j = (i, false) then some false else none

theorem properC_inj {n k : ℕ} {c : Fin k → Fin n × Bool} (hc : c ∈ ReaderC.properClauses n k) :
    Function.Injective (fun j => (c j).1) := by
  intro i j h
  by_contra hij
  simp only [ReaderC.properClauses, Finset.mem_filter, Finset.mem_univ, true_and] at hc
  exact hc i j hij h

theorem gCf_eq_some {n k : ℕ} {c : Fin k → Fin n × Bool} (hc : c ∈ ReaderC.properClauses n k)
    (i : Fin n) (b : Bool) : gCf c i = some b ↔ ∃ j, c j = (i, b) := by
  have hinj := properC_inj hc
  unfold gCf
  by_cases ht : ∃ j, c j = (i, true)
  · rw [if_pos ht]
    cases b
    · simp only [Option.some.injEq, Bool.true_eq_false, false_iff, not_exists]
      intro j hj
      obtain ⟨j', hj'⟩ := ht
      have : j = j' := hinj (by simp [hj, hj'])
      subst this; rw [hj] at hj'; simp at hj'
    · simp [ht]
  · rw [if_neg ht]
    by_cases hf : ∃ j, c j = (i, false)
    · rw [if_pos hf]; cases b <;> simp_all
    · rw [if_neg hf]; cases b <;> simp_all

theorem gCf_isSome {n k : ℕ} {c : Fin k → Fin n × Bool} (hc : c ∈ ReaderC.properClauses n k)
    (i : Fin n) : (gCf c i).isSome ↔ ∃ j, (c j).1 = i := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨b, hb⟩
    obtain ⟨j, hj⟩ := (gCf_eq_some hc i b).1 hb
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(c j).2, (gCf_eq_some hc _ _).2 ⟨j, rfl⟩⟩

/-- Reader C's proper clause as a partial sign map. -/
def gC {n k : ℕ} (x : {c // c ∈ ReaderC.properClauses n k}) : OC n k :=
  ⟨gCf x.1, by
    classical
    have : (Finset.univ.filter fun i => (gCf x.1 i).isSome) =
        Finset.univ.image (fun j => (x.1 j).1) := by
      ext i; simp [gCf_isSome x.2]
    rw [this, Finset.card_image_of_injective _ (properC_inj x.2)]; simp⟩

theorem gC_sat {n k : ℕ} (σ : Fin n → Bool) (x : {c // c ∈ ReaderC.properClauses n k}) :
    ReaderC.ClauseSat σ x.1 ↔ OSat σ (gC x) := by
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨(x.1 j).1, ?_⟩
    show gCf x.1 _ = _
    rw [gCf_eq_some x.2]
    exact ⟨j, by rw [show σ (x.1 j).1 = (x.1 j).2 from hj]⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := (gCf_eq_some x.2 i (σ i)).1 hi
    exact ⟨j, by simp [ReaderC.LitTrue, hj]⟩

theorem gC_fiber {n k : ℕ} (C : OC n k) :
    Nat.card {x : {c // c ∈ ReaderC.properClauses n k} // gC x = C} = Nat.factorial k := by
  classical
  set S := {i : Fin n // (C.1 i).isSome = true}
  have hS : Fintype.card S = k := by
    rw [Fintype.card_subtype]; exact C.2
  have key : ∀ x : {c // c ∈ ReaderC.properClauses n k}, gC x = C →
      ∀ j, C.1 (x.1 j).1 = some (x.1 j).2 := by
    intro x hx j
    rw [← hx]; show gCf x.1 _ = _
    exact (gCf_eq_some x.2 _ _).2 ⟨j, rfl⟩
  let e : {x : {c // c ∈ ReaderC.properClauses n k} // gC x = C} ≃ (Fin k ↪ S) :=
    { toFun := fun x => ⟨fun j => ⟨(x.1.1 j).1, by rw [key x.1 x.2 j]; rfl⟩,
        fun i j h => properC_inj x.1.2 (congrArg Subtype.val h)⟩
      invFun := fun e => ⟨⟨fun j => ((e j).1, (C.1 (e j).1).get (e j).2), by
          simp only [ReaderC.properClauses, Finset.mem_filter, Finset.mem_univ, true_and]
          intro i j hij h
          exact hij (e.injective (Subtype.ext h))⟩, by
          have hmem : (fun j => ((e j).1, (C.1 (e j).1).get (e j).2)) ∈
              ReaderC.properClauses n k := by
            simp only [ReaderC.properClauses, Finset.mem_filter, Finset.mem_univ, true_and]
            intro i j hij h
            exact hij (e.injective (Subtype.ext h))
          have hsurj : Function.Surjective e := by
            have := (Fintype.bijective_iff_injective_and_card e).2
              ⟨e.injective, by rw [hS, Fintype.card_fin]⟩
            exact this.2
          apply Subtype.ext; funext i
          show gCf _ i = C.1 i
          cases h : C.1 i with
          | none =>
            cases h' : gCf (fun j => ((e j).1, (C.1 (e j).1).get (e j).2)) i with
            | none => rfl
            | some b =>
              obtain ⟨j, hj⟩ := (gCf_eq_some hmem i b).1 h'
              have h1 : (e j).1 = i := congrArg Prod.fst hj
              have h2 := (e j).2
              rw [h1, h] at h2; simp at h2
          | some b =>
            obtain ⟨j, hj⟩ := hsurj ⟨i, by simp [h]⟩
            rw [gCf_eq_some hmem]
            refine ⟨j, ?_⟩
            have h1 : (e j).1 = i := congrArg Subtype.val hj
            simp only [Prod.mk.injEq]
            refine ⟨h1, ?_⟩
            simp [h1, h]⟩
      left_inv := fun x => by
        apply Subtype.ext; apply Subtype.ext; funext j
        simp only
        have := key x.1 x.2 j
        ext
        · rfl
        · exact Option.some_injective _ ((Option.some_get _).trans this)
      right_inv := fun e => by ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_embedding_eq, hS,
    Fintype.card_fin, Nat.descFactorial_self]

theorem ratioC (n k m : ℕ) :
    ReaderC.Pn n k m = ratio {c // c ∈ ReaderC.properClauses n k}
      (fun σ x => ReaderC.ClauseSat σ x.1) m := by
  classical
  unfold ReaderC.Pn ratio
  congr 1
  · congr 1
    rw [← Nat.card_eq_finsetCard]
    refine Nat.card_congr
      { toFun := fun G => ⟨fun j => ⟨G.1 j, Fintype.mem_piFinset.1 (Finset.mem_filter.1 G.2).1 j⟩,
          (Finset.mem_filter.1 G.2).2⟩
        invFun := fun F => ⟨fun j => (F.1 j).1, Finset.mem_filter.2
          ⟨Fintype.mem_piFinset.2 fun j => (F.1 j).2, F.2⟩⟩
        left_inv := fun G => rfl
        right_inv := fun F => rfl }
  · rw [Nat.card_eq_finsetCard]

/-- The three readers' counting probabilities agree with the hub ratio, for all `n k m`
(including the junk range `n < k`). -/
theorem ratioA_eq (n k m : ℕ) : ReaderA.P k n m = ratio (OC n k) OSat m := by
  rw [ratioA]
  exact ratio_eq_of_bijective _ _ gA gA_sat (gA_bijective n k) m

theorem ratioB_eq (n k m : ℕ) : ReaderB.P n k m = ratio (OC n k) OSat m := by
  rw [ratioB]
  exact ratio_eq_of_bijective _ _ gB gB_sat (gB_bijective n k) m

theorem ratioC_eq (n k m : ℕ) : ReaderC.Pn n k m = ratio (OC n k) OSat m := by
  rw [ratioC]
  exact ratio_eq_of_fiber _ _ gC gC_sat (Nat.factorial k) (Nat.factorial_ne_zero k) gC_fiber m

end KsatBridge


/-! ## The frozen hitting-time model: prefixes, the first failure, measurability -/

namespace KsatClosure2

open MeasureTheory ProbabilityTheory Filter Topology KsatBridge
open scoped ENNReal

open OAI.RandomKSAT (Clause Stream streamLaw clauseLaw PrefixSAT firstFailure Satisfies)

variable {n k : ℕ}

theorem prefix_zero (ω : Stream n k) : PrefixSAT ω 0 :=
  ⟨fun _ => true, fun i hi => absurd hi (Nat.not_lt_zero i)⟩

theorem prefix_mono {ω : Stream n k} {m i : ℕ} (h : PrefixSAT ω m) (hi : i ≤ m) :
    PrefixSAT ω i := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun j hj => ha j (lt_of_lt_of_le hj hi)⟩

theorem lt_ff_iff (ω : Stream n k) (m : ℕ) : (m : ℕ∞) < firstFailure ω ↔ PrefixSAT ω m := by
  unfold firstFailure
  constructor
  · intro h
    by_contra hm
    exact absurd (sInf_le (Set.mem_image_of_mem (fun m : ℕ => (m : ℕ∞))
      (show m ∈ {m | ¬ PrefixSAT ω m} from hm))) (not_le.2 h)
  · intro hm
    have : ((m + 1 : ℕ) : ℕ∞) ≤ sInf ((fun m : ℕ => (m : ℕ∞)) '' {m | ¬ PrefixSAT ω m}) := by
      apply le_sInf
      rintro _ ⟨j, hj, rfl⟩
      have : m < j := by
        by_contra hjm
        exact hj (prefix_mono hm (not_lt.1 hjm))
      show ((m + 1 : ℕ) : ℕ∞) ≤ (j : ℕ∞)
      exact_mod_cast Nat.succ_le_of_lt this
    exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self m) this

theorem ff_eq_top_iff (ω : Stream n k) : firstFailure ω = ⊤ ↔ ∀ m, PrefixSAT ω m := by
  constructor
  · intro h m
    rw [← lt_ff_iff, h]
    exact ENat.coe_lt_top m
  · intro h
    unfold firstFailure
    have : {m | ¬ PrefixSAT ω m} = ∅ := by
      ext m; simp [h m]
    rw [this, Set.image_empty, sInf_empty]

theorem enat_eq_of_lt_iff {a b : ℕ∞} (h : ∀ m : ℕ, (m : ℕ∞) < a ↔ (m : ℕ∞) < b) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe j => exact absurd ((h j).1 (ENat.coe_lt_top j)) (lt_irrefl _)
  | coe i =>
    induction b using ENat.recTopCoe with
    | top => exact absurd ((h i).2 (ENat.coe_lt_top i)) (lt_irrefl _)
    | coe j =>
      suffices i = j by rw [this]
      rcases lt_trichotomy i j with hij | hij | hij
      · exact absurd ((h i).2 (by exact_mod_cast hij)) (lt_irrefl _)
      · exact hij
      · exact absurd ((h j).1 (by exact_mod_cast hij)) (lt_irrefl _)

theorem measurableSet_prefix (m : ℕ) : MeasurableSet {ω : Stream n k | PrefixSAT ω m} := by
  have : {ω : Stream n k | PrefixSAT ω m} =
      ⋃ a : Fin n → Bool, ⋂ i : ℕ, ⋂ (_ : i < m),
        (fun ω : Stream n k => ω i) ⁻¹' {c : Clause n k | Satisfies c a} := by
    ext ω; simp [PrefixSAT]
  rw [this]
  exact MeasurableSet.iUnion fun a => MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    measurable_pi_apply i (MeasurableSpace.measurableSet_top)

theorem measurable_ff : Measurable (firstFailure : Stream n k → ℕ∞) := by
  refine measurable_to_countable' fun x => ?_
  have : firstFailure ⁻¹' {x} =
      ⋂ m : ℕ, {ω : Stream n k | PrefixSAT ω m ↔ (m : ℕ∞) < x} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_setOf_eq]
    constructor
    · rintro rfl m; exact (lt_ff_iff ω m).symm
    · intro h; exact enat_eq_of_lt_iff fun m => (lt_ff_iff ω m).trans (h m)
  rw [this]
  refine MeasurableSet.iInter fun m => ?_
  by_cases hm : (m : ℕ∞) < x
  · simpa [hm] using measurableSet_prefix (n := n) (k := k) m
  · have := (measurableSet_prefix (n := n) (k := k) m).compl
    convert this using 1
    ext ω; simp [hm]

/-! ## Uniform clause laws and cylinder probabilities -/

section Cyl

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Fintype α]

theorem measure_eq_card (ν : Measure α) (hν : ∀ c, ν {c} = (Fintype.card α : ℝ≥0∞)⁻¹)
    (t : Set α) : ν t = Nat.card t * (Fintype.card α : ℝ≥0∞)⁻¹ := by
  classical
  conv_lhs => rw [← Set.coe_toFinset t, ← sum_measure_singleton]
  simp only [hν, Finset.sum_const, nsmul_eq_mul]
  rw [Nat.card_eq_card_toFinset]

theorem infinitePi_prefix (ν : Measure α) [IsProbabilityMeasure ν]
    (hν : ∀ c, ν {c} = (Fintype.card α : ℝ≥0∞)⁻¹) (m : ℕ) (S : Set (Fin m → α)) :
    Measure.infinitePi (fun _ : ℕ => ν) {ω | (fun j : Fin m => ω j) ∈ S} =
      Nat.card S * ((Fintype.card α : ℝ≥0∞)⁻¹) ^ m := by
  classical
  let cyl : (Fin m → α) → Set (ℕ → α) := fun F =>
    Set.pi (↑(Finset.range m)) (fun i => if h : i < m then {F ⟨i, h⟩} else Set.univ)
  have hset : {ω : ℕ → α | (fun j : Fin m => ω j) ∈ S} = ⋃ F ∈ S.toFinset, cyl F := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_toFinset, exists_prop, cyl,
      Set.mem_pi, Finset.coe_range, Set.mem_Iio]
    constructor
    · intro h
      refine ⟨_, h, fun i hi => ?_⟩
      rw [dif_pos hi]; rfl
    · rintro ⟨F, hF, hω⟩
      have : (fun j : Fin m => ω j) = F := by
        funext j
        have := hω j.1 j.2
        rw [dif_pos j.2] at this
        exact this
      rw [this]; exact hF
  have hmeas : ∀ F, Measure.infinitePi (fun _ : ℕ => ν) (cyl F) =
      ((Fintype.card α : ℝ≥0∞)⁻¹) ^ m := by
    intro F
    rw [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite _).measurableSet)]
    rw [Finset.prod_congr rfl (g := fun _ => (Fintype.card α : ℝ≥0∞)⁻¹)]
    · simp
    · intro i hi
      rw [Finset.mem_range] at hi
      simp only [dif_pos hi]
      exact hν _
  rw [hset, measure_biUnion_finset]
  · simp only [hmeas, Finset.sum_const, nsmul_eq_mul, Set.toFinset_card,
      Nat.card_eq_fintype_card]
  · intro F _ G _ hFG
    rw [Function.onFun, Set.disjoint_left]
    intro ω hF hG
    apply hFG
    funext j
    have h1 := hF j.1 (by simp [j.2])
    have h2 := hG j.1 (by simp [j.2])
    simp only [dif_pos j.2, Set.mem_singleton_iff] at h1 h2
    rw [← h1, ← h2]
  · intro F _
    exact MeasurableSet.pi (Set.to_countable _) fun i _ => (Set.toFinite _).measurableSet

end Cyl

theorem card_clause (n k : ℕ) : Fintype.card (Clause n k) = 2 ^ k * Nat.choose n k := by
  rw [Fintype.card_eq_nat_card]; exact cardA n k

theorem clause_nonempty (hk : k ≤ n) : Nonempty (Clause n k) := ReaderA.properClause_nonempty hk

theorem clauseLaw_singleton (c : Clause n k) :
    clauseLaw n k {c} = (Fintype.card (Clause n k) : ℝ≥0∞)⁻¹ := by
  unfold OAI.RandomKSAT.clauseLaw
  rw [uniformOn_univ, Measure.count_singleton, one_div]

theorem clauseLaw_prob (hk : k ≤ n) : IsProbabilityMeasure (clauseLaw n k) := by
  haveI := clause_nonempty hk
  unfold OAI.RandomKSAT.clauseLaw
  infer_instance

end KsatClosure2

/-! ## Prefix probabilities: the law of `(C_1, …, C_m)` under `Measure.infinitePi` is uniform -/

namespace KsatClosure2

open MeasureTheory ProbabilityTheory Filter Topology KsatBridge
open scoped ENNReal

open OAI.RandomKSAT (Clause Stream streamLaw clauseLaw PrefixSAT firstFailure Satisfies)

variable {n k : ℕ}

theorem prefix_measure (hk : k ≤ n) (m : ℕ) :
    streamLaw n k {ω | PrefixSAT ω m} =
      Nat.card {F : Fin m → Clause n k // ∃ σ : Fin n → Bool, ∀ j, Satisfies (F j) σ} *
        ((Fintype.card (Clause n k) : ℝ≥0∞)⁻¹) ^ m := by
  haveI := clauseLaw_prob hk
  have hset : {ω : Stream n k | PrefixSAT ω m} =
      {ω | (fun j : Fin m => ω j) ∈ {F : Fin m → Clause n k |
        ∃ σ : Fin n → Bool, ∀ j, Satisfies (F j) σ}} := by
    ext ω
    simp only [Set.mem_setOf_eq, PrefixSAT]
    constructor
    · rintro ⟨a, ha⟩; exact ⟨a, fun j => ha j.1 j.2⟩
    · rintro ⟨a, ha⟩; exact ⟨a, fun j hj => ha ⟨j, hj⟩⟩
  rw [hset]
  unfold OAI.RandomKSAT.streamLaw
  rw [infinitePi_prefix (clauseLaw n k) clauseLaw_singleton m]
  rfl

/-- `P_n(m)` of the frozen variance model: the probability that `F_m` is satisfiable. -/
theorem prefix_prob_eq_ratio (hk : k ≤ n) (m : ℕ) :
    (streamLaw n k {ω | PrefixSAT ω m}).toReal = ratio (OC n k) OSat m := by
  rw [prefix_measure hk m]
  have h1 : ratio (Clause n k) (fun σ c => Satisfies c σ) m = ratio (OC n k) OSat m :=
    ratio_eq_of_bijective _ _ gA (fun σ c => gA_sat σ c) (gA_bijective n k) m
  rw [← h1]
  unfold ratio
  rw [Nat.card_eq_fintype_card (α := Clause n k)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    div_eq_mul_inv, inv_pow]

theorem prefix_prob_A (hk : k ≤ n) (m : ℕ) :
    (streamLaw n k {ω | PrefixSAT ω m}).toReal = ReaderA.P k n m := by
  rw [prefix_prob_eq_ratio hk, ratioA_eq]

/-! ## The first-moment tail bound `ℙ(F_m sat) ≤ 2^n (1 - 2^{-k})^m` and `H_n < ∞` a.s. -/

/-- The clauses violated by `a`: one per variable set (all signs opposite to `a`). -/
theorem card_unsat (a : Fin n → Bool) :
    Nat.card {c : Clause n k | ¬ Satisfies c a} = Nat.choose n k := by
  classical
  have e : {c : Clause n k | ¬ Satisfies c a} ≃ {s : Finset (Fin n) // s.card = k} :=
    { toFun := fun c => c.1.1
      invFun := fun s => ⟨⟨s, fun v => !(a v.1)⟩, by
        rintro ⟨v, hv⟩
        simp at hv⟩
      left_inv := by
        rintro ⟨⟨s, f⟩, hc⟩
        apply Subtype.ext
        simp only
        have : (fun v => !(a v.1)) = f := by
          funext v
          have hv : ¬ a v.1 = f v := fun h => hc ⟨v, h⟩
          cases h : a v.1 <;> cases h' : f v <;> simp_all
        rw [this]
      right_inv := fun s => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_finset_len, Fintype.card_fin]

theorem clauseLaw_sat (hk : k ≤ n) (a : Fin n → Bool) :
    clauseLaw n k {c : Clause n k | Satisfies c a} = 1 - ((2 : ℝ≥0∞) ^ k)⁻¹ := by
  haveI := clauseLaw_prob hk
  have hC : Nat.choose n k ≠ 0 := (Nat.choose_pos hk).ne'
  have hcompl : {c : Clause n k | Satisfies c a} = {c : Clause n k | ¬ Satisfies c a}ᶜ := by
    ext c; simp
  rw [hcompl, prob_compl_eq_one_sub (Set.toFinite _).measurableSet,
    measure_eq_card _ clauseLaw_singleton, card_unsat, card_clause]
  congr 1
  push_cast
  rw [ENNReal.mul_inv (Or.inr (by simp)) (Or.inl (by simp)), mul_comm, mul_assoc,
    ENNReal.inv_mul_cancel (by exact_mod_cast hC) (by simp), mul_one]

theorem prefix_le (hk : k ≤ n) (m : ℕ) :
    streamLaw n k {ω | PrefixSAT ω m} ≤ 2 ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m := by
  haveI := clauseLaw_prob hk
  have hsub : {ω : Stream n k | PrefixSAT ω m} ⊆
      ⋃ a : Fin n → Bool, Set.pi (↑(Finset.range m)) (fun _ => {c : Clause n k | Satisfies c a}) := by
    rintro ω ⟨a, ha⟩
    simp only [Set.mem_iUnion, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_setOf_eq]
    exact ⟨a, ha⟩
  refine (measure_mono hsub).trans ((measure_iUnion_fintype_le _ _).trans (le_of_eq ?_))
  unfold OAI.RandomKSAT.streamLaw
  simp only [Measure.infinitePi_pi _ (fun i _ => (Set.toFinite _).measurableSet),
    clauseLaw_sat hk, Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast; rfl

theorem ff_top_null (hk : k ≤ n) :
    streamLaw n k {ω | firstFailure ω = ⊤} = 0 := by
  have hr : (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) < 1 := by
    apply ENNReal.sub_lt_self (by simp) (by simp)
    simp
  have ht : Tendsto (fun m : ℕ => (2 : ℝ≥0∞) ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m) atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = 2 ^ n * 0 by simp]
    exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr (by simp))
  refine le_antisymm (ge_of_tendsto' ht fun m => ?_) bot_le
  refine (measure_mono fun ω hω => ?_).trans (prefix_le hk m)
  exact (ff_eq_top_iff ω).1 hω m

theorem ae_ff_ne_top (hk : k ≤ n) :
    ∀ᵐ ω ∂(streamLaw n k), firstFailure ω ≠ ⊤ := by
  rw [ae_iff]
  simpa using ff_top_null hk

/-- The real tail bound. -/
theorem prefix_le_real (hk : k ≤ n) (m : ℕ) :
    (streamLaw n k {ω | PrefixSAT ω m}).toReal ≤ (2 : ℝ) ^ n * (1 - ((2 : ℝ) ^ k)⁻¹) ^ m := by
  have hle : ((2 : ℝ≥0∞) ^ k)⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (one_le_pow₀ (by norm_num))
  have hfin : (2 : ℝ≥0∞) ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m ≠ ⊤ := by
    apply ENNReal.mul_ne_top (by simp)
    exact ENNReal.pow_ne_top (ENNReal.sub_ne_top ENNReal.one_ne_top)
  refine (ENNReal.toReal_mono hfin (prefix_le hk m)).trans (le_of_eq ?_)
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hle ENNReal.one_ne_top, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp

end KsatClosure2

/-! ## Moments of `H_n` and the tail-sum formulas for `E H`, `E H²`, `E T`, `E T²` -/

namespace KsatClosure2

open MeasureTheory ProbabilityTheory Filter Topology KsatBridge
open scoped ENNReal

open OAI.RandomKSAT (Clause Stream streamLaw clauseLaw PrefixSAT firstFailure Satisfies)

variable {n k : ℕ}

theorem streamLaw_prob (hk : k ≤ n) : IsProbabilityMeasure (streamLaw n k) := by
  haveI := clauseLaw_prob hk
  unfold OAI.RandomKSAT.streamLaw
  infer_instance

theorem measurable_H : Measurable (OAI.RandomKSAT.H : Stream n k → ℝ) :=
  (Measurable.of_discrete (f := fun x : ℕ∞ => (x.toNat : ℝ))).comp measurable_ff

theorem measurable_T (B : ℝ) : Measurable (OAI.RandomKSAT.T B : Stream n k → ℝ) :=
  (Measurable.of_discrete
    (f := fun x : ℕ∞ => ((min x (OAI.RandomKSAT.cap n B : ℕ∞)).toNat : ℝ))).comp measurable_ff

theorem tsum_poly_geom_lt_top (n p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ p * (2 ^ n * (ENNReal.ofReal r) ^ m) < ⊤ := by
  have hr := hr0.ne'
  have hs : Summable (fun m : ℕ => ((m : ℝ) + 1) ^ p * (2 ^ n * r ^ m)) := by
    have h0 := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) p (r := r)
      (by rw [Real.norm_eq_abs, abs_of_pos hr0]; exact hr1)
    have h1 := (((summable_nat_add_iff 1).2 h0).div_const r).mul_left ((2 : ℝ) ^ n)
    refine h1.congr fun m => ?_
    push_cast
    field_simp
    ring
  have heq : ∀ m : ℕ, ((m : ℝ≥0∞) + 1) ^ p * (2 ^ n * (ENNReal.ofReal r) ^ m) =
      ENNReal.ofReal (((m : ℝ) + 1) ^ p * (2 ^ n * r ^ m)) := by
    intro m
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hr0.le, ENNReal.ofReal_pow (by norm_num),
      ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hs]
  exact ENNReal.ofReal_lt_top

theorem one_sub_eq_ofReal (k : ℕ) :
    (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) = ENNReal.ofReal (1 - ((2 : ℝ) ^ k)⁻¹) := by
  rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

theorem prefix_of_lt_toNat {ω : Stream n k} {m : ℕ} (h : m < (firstFailure ω).toNat) :
    PrefixSAT ω m := by
  rw [← lt_ff_iff]
  have hne : firstFailure ω ≠ ⊤ := by
    intro h'; rw [h'] at h; simp at h
  rw [← ENat.coe_toNat hne]
  exact_mod_cast h

/-- All moments of `H_n` are finite (for `1 ≤ k ≤ n`). -/
theorem memLp_H (hk1 : 1 ≤ k) (hk : k ≤ n) (p : ℕ) :
    MemLp (OAI.RandomKSAT.H : Stream n k → ℝ) p (streamLaw n k) := by
  haveI := clauseLaw_prob hk
  have hm := measurable_H (n := n) (k := k)
  rcases p with _ | p
  · simpa using (memLp_zero_iff_aestronglyMeasurable.2 hm.aestronglyMeasurable :
      MemLp (OAI.RandomKSAT.H : Stream n k → ℝ) 0 (streamLaw n k))
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp)
    hm.aestronglyMeasurable]
  have hexp : (((p + 1 : ℕ) : ℝ≥0∞)).toReal = ((p + 1 : ℕ) : ℝ) := ENNReal.toReal_natCast _
  simp only [hexp, ENNReal.rpow_natCast]
  have hpt : ∀ ω : Stream n k, ‖OAI.RandomKSAT.H ω‖ₑ ^ (p + 1) ≤
      ∑' m : ℕ, {ω' : Stream n k | m < (firstFailure ω').toNat}.indicator
        (fun _ => ((m : ℝ≥0∞) + 1) ^ (p + 1)) ω := by
    intro ω
    have h1 : ‖OAI.RandomKSAT.H ω‖ₑ = ((firstFailure ω).toNat : ℝ≥0∞) := by
      simp [OAI.RandomKSAT.H]
    rw [h1]
    rcases Nat.eq_zero_or_pos (firstFailure ω).toNat with hj | hj
    · rw [hj]; simp
    · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_lt hj
      refine le_trans (le_of_eq ?_) (ENNReal.le_tsum i)
      rw [Set.indicator_of_mem (by simp only [Set.mem_setOf_eq]; omega), hi]
      push_cast; ring
  have hmeasS : ∀ m : ℕ, MeasurableSet {ω' : Stream n k | m < (firstFailure ω').toNat} :=
    fun m => measurable_ff (MeasurableSet.of_discrete (s := {x : ℕ∞ | m < x.toNat}))
  calc ∫⁻ ω, ‖OAI.RandomKSAT.H ω‖ₑ ^ (p + 1) ∂(streamLaw n k)
      ≤ ∫⁻ ω, ∑' m : ℕ, {ω' : Stream n k | m < (firstFailure ω').toNat}.indicator
        (fun _ => ((m : ℝ≥0∞) + 1) ^ (p + 1)) ω ∂(streamLaw n k) := lintegral_mono hpt
    _ = ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ (p + 1) *
          streamLaw n k {ω' : Stream n k | m < (firstFailure ω').toNat} := by
        rw [lintegral_tsum (fun m => (measurable_const.indicator (hmeasS m)).aemeasurable)]
        congr 1; funext m
        rw [lintegral_indicator_const (hmeasS m)]
    _ ≤ ∑' m : ℕ, ((m : ℝ≥0∞) + 1) ^ (p + 1) * (2 ^ n * (1 - ((2 : ℝ≥0∞) ^ k)⁻¹) ^ m) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        gcongr
        exact (measure_mono fun ω hω => prefix_of_lt_toNat hω).trans (prefix_le hk m)
    _ < ⊤ := by
        rw [one_sub_eq_ofReal]
        refine tsum_poly_geom_lt_top n (p + 1) (by
          have : ((2 : ℝ) ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
          linarith) (by
          have : 0 < ((2 : ℝ) ^ k)⁻¹ := by positivity
          linarith)

section Tail

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

theorem nat_eq_tsum (j : ℕ) : (j : ℝ≥0∞) = ∑' m : ℕ, if m < j then (1 : ℝ≥0∞) else 0 := by
  rw [tsum_eq_sum (s := Finset.range j) (fun m hm => by
    rw [Finset.mem_range] at hm; simp [hm])]
  rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.1 hm))]
  simp

theorem sum_odd (j : ℕ) : ∑ m ∈ Finset.range j, (2 * m + 1) = j ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih]; ring

theorem nat_sq_eq_tsum (j : ℕ) :
    (j : ℝ≥0∞) ^ 2 = ∑' m : ℕ, if m < j then (2 * (m : ℝ≥0∞) + 1) else 0 := by
  rw [tsum_eq_sum (s := Finset.range j) (fun m hm => by
    rw [Finset.mem_range] at hm; simp [hm])]
  rw [Finset.sum_congr rfl (fun m hm => if_pos (Finset.mem_range.1 hm))]
  rw [← Nat.cast_pow, ← sum_odd j]
  push_cast; rfl

theorem integral_toNat (X : Ω → ℕ∞) (hX : Measurable X) (hfin : ∀ᵐ ω ∂μ, X ω ≠ ⊤) :
    ∫ ω, ((X ω).toNat : ℝ) ∂μ = ∑' m : ℕ, (μ {ω | (m : ℕ∞) < X ω}).toReal := by
  have hmeasS : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < X ω} :=
    fun m => hX (MeasurableSet.of_discrete (s := {x : ℕ∞ | (m : ℕ∞) < x}))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => ((X ω).toNat : ℝ))
    (Eventually.of_forall fun ω => by positivity)
    ((Measurable.of_discrete (f := fun x : ℕ∞ => (x.toNat : ℝ))).comp hX).aestronglyMeasurable]
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal ((X ω).toNat : ℝ) =
      ∑' m : ℕ, {ω | (m : ℕ∞) < X ω}.indicator (fun _ => (1 : ℝ≥0∞)) ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hω
    rw [ENNReal.ofReal_natCast, ← hj, ENat.toNat_coe, nat_eq_tsum]
    congr 1; funext m
    simp only [Set.indicator, Set.mem_setOf_eq, ← hj, Nat.cast_lt]
  rw [lintegral_congr_ae hpt,
    lintegral_tsum (fun m => (measurable_const.indicator (hmeasS m)).aemeasurable),
    ENNReal.tsum_toReal_eq (fun m => by rw [lintegral_indicator_const (hmeasS m)]; simp)]
  congr 1; funext m
  rw [lintegral_indicator_const (hmeasS m), one_mul]

theorem integral_toNat_sq (X : Ω → ℕ∞) (hX : Measurable X) (hfin : ∀ᵐ ω ∂μ, X ω ≠ ⊤) :
    ∫ ω, ((X ω).toNat : ℝ) ^ 2 ∂μ =
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * (μ {ω | (m : ℕ∞) < X ω}).toReal := by
  have hmeasS : ∀ m : ℕ, MeasurableSet {ω | (m : ℕ∞) < X ω} :=
    fun m => hX (MeasurableSet.of_discrete (s := {x : ℕ∞ | (m : ℕ∞) < x}))
  rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω => ((X ω).toNat : ℝ) ^ 2)
    (Eventually.of_forall fun ω => by positivity)
    ((Measurable.of_discrete (f := fun x : ℕ∞ => (x.toNat : ℝ) ^ 2)).comp hX).aestronglyMeasurable]
  have hpt : ∀ᵐ ω ∂μ, ENNReal.ofReal (((X ω).toNat : ℝ) ^ 2) =
      ∑' m : ℕ, {ω | (m : ℕ∞) < X ω}.indicator (fun _ => (2 * (m : ℝ≥0∞) + 1)) ω := by
    filter_upwards [hfin] with ω hω
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hω
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, ← hj, ENat.toNat_coe,
      nat_sq_eq_tsum]
    congr 1; funext m
    simp only [Set.indicator, Set.mem_setOf_eq, ← hj, Nat.cast_lt]
  rw [lintegral_congr_ae hpt,
    lintegral_tsum (fun m => (measurable_const.indicator (hmeasS m)).aemeasurable),
    ENNReal.tsum_toReal_eq (fun m => by
      rw [lintegral_indicator_const (hmeasS m)]
      exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (by simp),
        by simp⟩) (measure_ne_top _ _))]
  congr 1; funext m
  rw [lintegral_indicator_const (hmeasS m), ENNReal.toReal_mul]
  congr 1 <;> simp

end Tail

/-- `Var(H_n)` as the readers' tail sums, for `1 ≤ k ≤ n`. -/
theorem var_H_eq (hk1 : 1 ≤ k) (hk : k ≤ n) :
    variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k) =
      ∑' m : ℕ, (2 * (m : ℝ) + 1) * (streamLaw n k {ω | PrefixSAT ω m}).toReal -
        (∑' m : ℕ, (streamLaw n k {ω | PrefixSAT ω m}).toReal) ^ 2 := by
  haveI := streamLaw_prob hk
  rw [variance_eq_sub (by simpa using memLp_H hk1 hk 2)]
  have h1 := integral_toNat (streamLaw n k) firstFailure measurable_ff (ae_ff_ne_top hk)
  have h2 := integral_toNat_sq (streamLaw n k) firstFailure measurable_ff (ae_ff_ne_top hk)
  simp only [lt_ff_iff] at h1 h2
  rw [← h1, ← h2]
  rfl

/-- `Var(T_{n,B})` as the readers' finite tail sums, for `k ≤ n`. -/
theorem var_T_eq (hk : k ≤ n) (B : ℝ) :
    variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k) =
      ∑ m ∈ Finset.range ⌊B * (n : ℝ)⌋₊,
          (2 * (m : ℝ) + 1) * (streamLaw n k {ω | PrefixSAT ω m}).toReal -
        (∑ m ∈ Finset.range ⌊B * (n : ℝ)⌋₊, (streamLaw n k {ω | PrefixSAT ω m}).toReal) ^ 2 := by
  haveI := streamLaw_prob hk
  set c := ⌊B * (n : ℝ)⌋₊ with hc
  set X : Stream n k → ℕ∞ := fun ω => min (firstFailure ω) (c : ℕ∞)
  have hX : Measurable X := (Measurable.of_discrete
    (f := fun x : ℕ∞ => min x (c : ℕ∞))).comp measurable_ff
  have hfin : ∀ᵐ ω ∂(streamLaw n k), X ω ≠ ⊤ :=
    Eventually.of_forall fun ω => ne_top_of_le_ne_top (ENat.coe_ne_top c) (min_le_right _ _)
  have hbd : ∀ ω : Stream n k, ‖OAI.RandomKSAT.T B ω‖ ≤ c := by
    intro ω
    simp only [OAI.RandomKSAT.T, OAI.RandomKSAT.cap, Real.norm_eq_abs, Nat.abs_cast]
    rw [← hc]
    exact_mod_cast ENat.toNat_le_of_le_coe (min_le_right _ _)
  have hmem : MemLp (OAI.RandomKSAT.T B : Stream n k → ℝ) 2 (streamLaw n k) :=
    MemLp.of_bound (measurable_T B).aestronglyMeasurable c (Eventually.of_forall hbd)
  rw [variance_eq_sub hmem]
  have h1 := integral_toNat (streamLaw n k) X hX hfin
  have h2 := integral_toNat_sq (streamLaw n k) X hX hfin
  have hset : ∀ m : ℕ, {ω | (m : ℕ∞) < X ω} =
      if m < c then {ω | PrefixSAT ω m} else ∅ := by
    intro m
    ext ω
    simp only [X, lt_min_iff, lt_ff_iff, Nat.cast_lt, Set.mem_setOf_eq]
    split_ifs with h <;> simp [h]
  have hsum : ∀ f : ℕ → ℝ, (∀ m, f m = if m < c then f m else 0) →
      ∑' m, f m = ∑ m ∈ Finset.range c, f m := by
    intro f hf
    exact tsum_eq_sum (fun m hm => by
      rw [hf m, if_neg (by simpa using hm)])
  rw [hsum _ (fun m => by split_ifs with h <;> simp [hset m, h])] at h1
  rw [hsum _ (fun m => by split_ifs with h <;> simp [hset m, h])] at h2
  rw [Finset.sum_congr rfl (fun m hm => by rw [hset m, if_pos (Finset.mem_range.1 hm)])] at h1 h2
  rw [← h1, ← h2]
  rfl

end KsatClosure2

/-! ## The readers' models of the hitting time vs the frozen one -/

namespace KsatClosure2

open MeasureTheory ProbabilityTheory Filter Topology KsatBridge
open scoped ENNReal

open OAI.RandomKSAT (Clause Stream streamLaw clauseLaw PrefixSAT firstFailure Satisfies)

variable {n k : ℕ}

/-! ### Reader A: same clause type, `uniformOfFinset`, `H_n` as an `iInf` in `ℕ∞` -/

theorem hitting_eq (ω : ℕ → ReaderA.ProperClause n k) :
    ReaderA.hittingTime ω = firstFailure ω := by
  unfold ReaderA.hittingTime OAI.RandomKSAT.firstFailure
  rw [sInf_image]
  have : {m : ℕ | 1 ≤ m ∧ ¬ ReaderA.PrefixSat ω m} = {m | ¬ PrefixSAT ω m} := by
    ext m
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h
      refine ⟨Nat.one_le_iff_ne_zero.2 ?_, h⟩
      rintro rfl
      exact h (prefix_zero ω)
  rw [this]

theorem clauseLawA_eq (hn : k ≤ n) :
    ReaderA.clauseLaw hn = (clauseLaw n k : Measure (Clause n k)) := by
  refine Measure.ext_iff_singleton.2 fun c => ?_
  refine Eq.trans ?_ (clauseLaw_singleton (n := n) (k := k) c).symm
  unfold ReaderA.clauseLaw
  rw [Measure.uniformOfFinset, Measure.coe_finset_sum, Finset.sum_apply,
    Finset.sum_eq_single_of_mem c (Finset.mem_univ c)]
  · rw [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_singleton c), smul_eq_mul,
      mul_one, Finset.card_univ, Fintype.card_eq_nat_card, Fintype.card_eq_nat_card]
    rfl
  · intro b _ hb
    rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton c),
      Set.indicator_of_notMem (by simpa using hb), smul_zero]

theorem seqLaw_eq (hn : k ≤ n) : ReaderA.seqLaw hn = (streamLaw n k : Measure (Stream n k)) := by
  unfold ReaderA.seqLaw OAI.RandomKSAT.streamLaw
  rw [clauseLawA_eq hn]
  rfl

theorem HrA_eq :
    (fun ω : ℕ → ReaderA.ProperClause n k => ReaderA.Hr ω) =
      (OAI.RandomKSAT.H : Stream n k → ℝ) := by
  funext ω
  simp only [ReaderA.Hr, hitting_eq]
  rfl

theorem TrA_eq (B : ℝ) :
    (fun ω : ℕ → ReaderA.ProperClause n k => ReaderA.Tr B ω) =
      (OAI.RandomKSAT.T B : Stream n k → ℝ) := by
  funext ω
  simp only [ReaderA.Tr, ReaderA.cappedTime, hitting_eq]
  rfl

theorem varA_H (hn : k ≤ n) :
    variance (fun ω => ReaderA.Hr ω) (ReaderA.seqLaw hn) =
      variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k) := by
  rw [seqLaw_eq hn, HrA_eq]
  rfl

theorem varA_T (hn : k ≤ n) (B : ℝ) :
    variance (fun ω => ReaderA.Tr B ω) (ReaderA.seqLaw hn) =
      variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k) := by
  rw [seqLaw_eq hn, TrA_eq]
  rfl

/-! ### Reader B: literal-set clauses, `card⁻¹ • count`, `H_n` as `sInf` in `ℕ` -/

/-- Reader B's clauses are in bijection with the frozen ones, preserving satisfaction. -/
noncomputable def eB (n k : ℕ) : ReaderB.Clause n k ≃ Clause n k :=
  (Equiv.ofBijective gB (gB_bijective n k)).trans
    (Equiv.ofBijective (gA (n := n) (k := k)) (gA_bijective n k)).symm

theorem eB_sat (a : Fin n → Bool) (C : ReaderB.Clause n k) :
    Satisfies (eB n k C) a ↔ C.Holds a := by
  have key : gA (eB n k C) = gB C :=
    (Equiv.ofBijective (gA (n := n) (k := k)) (gA_bijective n k)).apply_symm_apply (gB C)
  rw [gB_sat]
  have := gA_sat a (eB n k C)
  rw [key] at this
  exact this

/-- The clause-wise transport of a reader-B clause sequence. -/
noncomputable def Φ (n k : ℕ) (ω : ℕ → ReaderB.Clause n k) : Stream n k := fun i => eB n k (ω i)

theorem measurable_eB : Measurable (eB n k) := measurable_from_top

theorem measurable_Φ : Measurable (Φ n k) :=
  measurable_pi_iff.2 fun i => (measurable_eB (n := n) (k := k)).comp (measurable_pi_apply i)

theorem clauseLawB_prob (hk : k ≤ n) : IsProbabilityMeasure (ReaderB.clauseLaw n k) := by
  haveI : Nonempty (ReaderB.Clause n k) := ⟨(eB n k).symm (clause_nonempty hk).some⟩
  constructor
  unfold ReaderB.clauseLaw
  rw [Measure.smul_apply, Measure.count_univ, smul_eq_mul, ENat.card_eq_coe_fintype_card]
  simp only [ENat.toENNReal_coe]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem clauseSeqB_map (hk : k ≤ n) :
    (ReaderB.clauseSeq n k).map (Φ n k) = streamLaw n k := by
  haveI := clauseLawB_prob hk
  unfold ReaderB.clauseSeq OAI.RandomKSAT.streamLaw
  rw [show Φ n k = fun ω i => eB n k (ω i) from rfl,
    Measure.infinitePi_map_pi _ (fun _ => measurable_eB)]
  congr 1
  funext _
  rw [Measure.ext_iff_singleton]
  intro c
  rw [Measure.map_apply measurable_eB (measurableSet_singleton c), clauseLaw_singleton]
  have : eB n k ⁻¹' {c} = {(eB n k).symm c} := by
    ext x; simp [Equiv.eq_symm_apply]
  rw [this]
  unfold ReaderB.clauseLaw
  rw [Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
    Fintype.card_congr (eB n k)]

theorem sInf_toNat (S : Set ℕ) : (sInf ((fun m : ℕ => (m : ℕ∞)) '' S)).toNat = sInf S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  · have hmem := Nat.sInf_mem hS
    have : sInf ((fun m : ℕ => (m : ℕ∞)) '' S) = ((sInf S : ℕ) : ℕ∞) := by
      apply le_antisymm (sInf_le (Set.mem_image_of_mem (fun m : ℕ => (m : ℕ∞)) hmem))
      apply le_sInf
      rintro _ ⟨j, hj, rfl⟩
      show ((sInf S : ℕ) : ℕ∞) ≤ (j : ℕ∞)
      exact_mod_cast Nat.sInf_le hj
    rw [this, ENat.toNat_coe]

theorem satPrefixB_iff (ω : ℕ → ReaderB.Clause n k) (m : ℕ) :
    ReaderB.SatPrefix ω m ↔ PrefixSAT (Φ n k ω) m := by
  constructor
  · rintro ⟨a, ha⟩; exact ⟨a, fun j hj => (eB_sat a (ω j)).2 (ha j hj)⟩
  · rintro ⟨a, ha⟩; exact ⟨a, fun j hj => (eB_sat a (ω j)).1 (ha j hj)⟩

theorem HB_eq (ω : ℕ → ReaderB.Clause n k) :
    ReaderB.H n k ω = (firstFailure (Φ n k ω)).toNat := by
  unfold ReaderB.H OAI.RandomKSAT.firstFailure
  rw [sInf_toNat]
  congr 1
  ext m
  simp only [Set.mem_setOf_eq, satPrefixB_iff]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨Nat.one_le_iff_ne_zero.2 ?_, h⟩
    rintro rfl
    exact h (prefix_zero _)

theorem ae_ffB (hk : k ≤ n) :
    ∀ᵐ ω ∂(ReaderB.clauseSeq n k), firstFailure (Φ n k ω) ≠ ⊤ := by
  have := ae_ff_ne_top hk
  rw [← clauseSeqB_map hk] at this
  exact ae_of_ae_map measurable_Φ.aemeasurable this

theorem TB_ae (hk : k ≤ n) (B : ℝ) :
    (fun ω => (ReaderB.T n k B ω : ℝ)) =ᵐ[ReaderB.clauseSeq n k]
      ((OAI.RandomKSAT.T B : Stream n k → ℝ) ∘ Φ n k) := by
  filter_upwards [ae_ffB hk] with ω hω
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hω
  simp only [ReaderB.T, Function.comp, OAI.RandomKSAT.T, OAI.RandomKSAT.cap, HB_eq, ← hj,
    ENat.toNat_coe]
  rcases le_total j ⌊B * (n : ℝ)⌋₊ with h | h
  · rw [min_eq_left h, min_eq_left (by exact_mod_cast h), ENat.toNat_coe]
  · rw [min_eq_right h, min_eq_right (by exact_mod_cast h), ENat.toNat_coe]

theorem varB_H (hk : k ≤ n) :
    ReaderB.varH n k = variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k) := by
  unfold ReaderB.varH
  rw [← clauseSeqB_map hk, variance_map measurable_H.aemeasurable measurable_Φ.aemeasurable]
  congr 1
  funext ω
  simp [HB_eq, OAI.RandomKSAT.H]

theorem varB_T (hk : k ≤ n) (B : ℝ) :
    ReaderB.varT n k B = variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k) := by
  unfold ReaderB.varT
  rw [variance_congr (TB_ae hk B), ← clauseSeqB_map hk,
    variance_map (measurable_T B).aemeasurable measurable_Φ.aemeasurable]

theorem memLpB_H (hk1 : 1 ≤ k) (hk : k ≤ n) :
    MemLp (fun ω => (ReaderB.H n k ω : ℝ)) 2 (ReaderB.clauseSeq n k) := by
  have hfun : (fun ω => (ReaderB.H n k ω : ℝ)) = (OAI.RandomKSAT.H : Stream n k → ℝ) ∘ Φ n k := by
    funext ω; simp [HB_eq, OAI.RandomKSAT.H]
  rw [hfun]
  refine (memLp_map_measure_iff ?_ measurable_Φ.aemeasurable).1 ?_
  · rw [clauseSeqB_map hk]; exact measurable_H.aestronglyMeasurable
  · rw [clauseSeqB_map hk]; simpa using memLp_H hk1 hk 2

theorem toNat_set_ae (hk : k ≤ n) (m : ℕ) :
    streamLaw n k {ω : Stream n k | m < (firstFailure ω).toNat} =
      streamLaw n k {ω | PrefixSAT ω m} := by
  refine measure_congr ?_
  filter_upwards [ae_ff_ne_top hk] with ω hω
  obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.1 hω
  show (m < (firstFailure ω).toNat) = PrefixSAT ω m
  rw [← lt_ff_iff, ← hj, ENat.toNat_coe]
  exact propext (by exact_mod_cast Iff.rfl)

/-! ### Reader C: tail-sum moments of the counting probabilities -/

theorem PnC_eq (hk : k ≤ n) (m : ℕ) :
    ReaderC.Pn n k m = (streamLaw n k {ω | PrefixSAT ω m}).toReal := by
  rw [ratioC_eq, prefix_prob_eq_ratio hk]

theorem varC_H (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ReaderC.varH n k = variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k) := by
  rw [var_H_eq hk1 hk]
  unfold ReaderC.varH ReaderC.secondMomentH ReaderC.meanH
  simp only [PnC_eq hk]

theorem varC_T (hk : k ≤ n) (B : ℝ) :
    ReaderC.varT n k B = variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k) := by
  rw [var_T_eq hk]
  unfold ReaderC.varT
  simp only [PnC_eq hk]

end KsatClosure2

/-! ## The frozen variance theorem with positive constants, and the closures -/

namespace KsatClosure2

open MeasureTheory ProbabilityTheory Filter Topology KsatBridge
open scoped ENNReal

open OAI.RandomKSAT (Clause Stream streamLaw clauseLaw PrefixSAT firstFailure Satisfies)

theorem ell_nonneg (k : ℕ) {n : ℕ} (hn : 1 ≤ n) : 0 ≤ OAI.RandomKSAT.ell k n := by
  unfold OAI.RandomKSAT.ell
  split_ifs
  · apply Real.log_nonneg
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · exact zero_le_one

theorem ell_ge4 {k : ℕ} (hk : 4 ≤ k) (n : ℕ) : OAI.RandomKSAT.ell k n = 1 := by
  unfold OAI.RandomKSAT.ell; rw [if_neg (by omega)]

theorem ell_3 {n : ℕ} (hn : 1 ≤ n) : OAI.RandomKSAT.ell 3 n = 1 + Real.log n := by
  unfold OAI.RandomKSAT.ell
  rw [if_pos rfl, Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]

theorem log_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ Real.log n := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- `variance_main`, with the nonnegative upper constants made positive. -/
theorem frozen_pos (k : ℕ) (hk : 3 ≤ k) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      (∀ n : ℕ, k ≤ n → variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k) ≤
        C * n * OAI.RandomKSAT.ell k n) ∧
      (∃ N : ℕ, ∀ n : ℕ, N ≤ n → k ≤ n →
        c * n ≤ variance (OAI.RandomKSAT.H : Stream n k → ℝ) (streamLaw n k)) ∧
      (∀ B : ℝ, 0 < B → ∃ C' : ℝ, 0 < C' ∧ ∀ n : ℕ, k ≤ n →
        variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k) ≤
          C' * n * OAI.RandomKSAT.ell k n) ∧
      (∀ B : ℝ, OAI.RandomKSAT.U k < B → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k ≤ n →
        c * n ≤ variance (OAI.RandomKSAT.T B : Stream n k → ℝ) (streamLaw n k)) := by
  obtain ⟨⟨C, hC0, hC⟩, hT, ⟨c, hc0, hN, hTlow⟩⟩ := OAI.RandomKSAT.variance_main k hk
  have bump : ∀ (C V : ℝ) (n : ℕ), 0 ≤ C → k ≤ n → V ≤ C * n * OAI.RandomKSAT.ell k n →
      V ≤ (C + 1) * n * OAI.RandomKSAT.ell k n := by
    intro C V n hC0 hn h
    have := mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (ell_nonneg k (n := n) (by omega))
    nlinarith
  refine ⟨C + 1, c, by linarith, hc0, fun n hn => bump C _ n hC0 hn (hC n hn), hN,
    fun B hB => ?_, hTlow⟩
  obtain ⟨C', hC'0, hC'⟩ := hT B hB
  exact ⟨C' + 1, by linarith, fun n hn => bump C' _ n hC'0 hn (hC' n hn)⟩

/-! ### Reader A -/

theorem measA {n k : ℕ} (hn : k ≤ n) (s : Set (ℕ → ReaderA.ProperClause n k)) :
    ReaderA.seqLaw hn s = streamLaw n k s := by
  rw [seqLaw_eq hn]; rfl

theorem setA {n k : ℕ} (m : ℕ) :
    {ω : ℕ → ReaderA.ProperClause n k | (m : ℕ∞) < ReaderA.hittingTime ω} =
      {ω : Stream n k | PrefixSAT ω m} := by
  ext ω
  simp only [Set.mem_setOf_eq, hitting_eq]
  exact lt_ff_iff ω m

theorem closure_A_H_finite_moments : type_of% @ReaderA.reading_H_finite_moments := by
  intro k hk n hn
  refine ⟨fun m => ?_, ?_, fun p => ?_⟩
  · rw [measA hn, setA]
    exact prefix_le_real hn m
  · rw [ae_iff, measA hn]
    have : {ω : ℕ → ReaderA.ProperClause n k | ¬ ReaderA.hittingTime ω ≠ ⊤} =
        {ω : Stream n k | firstFailure ω = ⊤} := by
      ext ω; simp only [Set.mem_setOf_eq, hitting_eq, not_not]; exact Iff.rfl
    rw [this]
    exact ff_top_null hn
  · rw [seqLaw_eq hn, HrA_eq]
    exact memLp_H (by omega) hn p

theorem closure_A_variance_identity : type_of% @ReaderA.reading_variance_identity := by
  intro k hk n hn m
  have hset : {ω : ℕ → ReaderA.ProperClause n k | ReaderA.PrefixSat ω m} =
      {ω | (m : ℕ∞) < ReaderA.hittingTime ω} := by
    rw [setA]; rfl
  refine ⟨by rw [hset], ?_⟩
  rw [measA hn]
  exact prefix_prob_A hn m

theorem closure_A_variance_theorem : type_of% @ReaderA.reading_variance_theorem := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, hTup, hTlow⟩ := frozen_pos k hk
  refine ⟨fun n hn => ⟨?_, ?_⟩, C, c, hC, hc, fun n hn => ?_, ⟨N, fun n hn hNn => ?_⟩,
    fun B hB => ?_, fun B hB => ?_⟩
  · exact (closure_A_H_finite_moments k hk n hn).2.1
  · simpa using (closure_A_H_finite_moments k hk n hn).2.2 2
  · rw [varA_H hn]; exact hup n hn
  · rw [varA_H hn]; exact hN n hNn hn
  · obtain ⟨C', -, hC'⟩ := hTup B hB
    exact ⟨C', fun n hn => by rw [varA_T hn]; exact hC' n hn⟩
  · obtain ⟨N', hN'⟩ := hTlow B hB
    exact ⟨N', fun n hn hNn => by rw [varA_T hn]; exact hN' n hNn hn⟩

theorem closure_A_variance_abstract_k_ge_4 :
    type_of% @ReaderA.reading_variance_abstract_k_ge_4 := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos k (by omega)
  refine ⟨c, C, hc, hC, N, fun n hn hNn => ⟨?_, ?_⟩⟩
  · rw [varA_H hn]; exact hN n hNn hn
  · rw [varA_H hn]
    have := hup n hn
    rwa [ell_ge4 hk, mul_one] at this

theorem closure_A_variance_abstract_k_eq_3 :
    type_of% @ReaderA.reading_variance_abstract_k_eq_3 := by
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos 3 le_rfl
  refine ⟨c, 2 * C, hc, by linarith, N, fun n hn hNn => ⟨?_, ?_⟩⟩
  · rw [varA_H hn]; exact hN n hNn hn
  · rw [varA_H hn]
    have h := hup n hn
    rw [ell_3 (by omega)] at h
    have hl := log_ge_one hn
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 hC.le]

/-! ### Reader B -/

theorem UB_eq (k : ℕ) : ReaderB.U k = OAI.RandomKSAT.U k := by
  unfold ReaderB.U OAI.RandomKSAT.U; rw [inv_pow]

theorem closure_B_Identity : type_of% @ReaderB.readingIdentity := by
  intro n k m hk hn
  have hS : MeasurableSet {ω : Stream n k | m < (firstFailure ω).toNat} :=
    measurable_ff (MeasurableSet.of_discrete (s := {x : ℕ∞ | m < x.toNat}))
  have hpre : {ω : ℕ → ReaderB.Clause n k | m < ReaderB.H n k ω} =
      Φ n k ⁻¹' {ω : Stream n k | m < (firstFailure ω).toNat} := by
    ext ω; simp [HB_eq]
  rw [hpre, ← Measure.map_apply measurable_Φ hS, clauseSeqB_map hn, toNat_set_ae hn,
    prefix_prob_eq_ratio hn, ratioB_eq]

theorem closure_B_VarianceTheorem : type_of% @ReaderB.readingVarianceTheorem := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, hTup, hTlow⟩ := frozen_pos k hk
  refine ⟨C, c, hC, hc, fun n hn => memLpB_H (by omega) hn, fun n hn => ?_,
    ⟨max N k, fun n hn => ?_⟩, fun B hB => ?_, fun B hB => ?_⟩
  · rw [varB_H hn]; exact hup n hn
  · rw [varB_H (le_of_max_le_right hn)]
    exact hN n (le_of_max_le_left hn) (le_of_max_le_right hn)
  · obtain ⟨C', -, hC'⟩ := hTup B hB
    exact ⟨C', fun n hn => by rw [varB_T hn]; exact hC' n hn⟩
  · rw [UB_eq] at hB
    obtain ⟨N', hN'⟩ := hTlow B hB
    exact ⟨max N' k, fun n hn => by
      rw [varB_T (le_of_max_le_right hn)]
      exact hN' n (le_of_max_le_left hn) (le_of_max_le_right hn)⟩

theorem closure_B_VarianceAbstractK4 : type_of% @ReaderB.readingVarianceAbstractK4 := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos k (by omega)
  refine ⟨c, C, hc, hC, max N k, fun n hn => ⟨?_, ?_⟩⟩
  · rw [varB_H (le_of_max_le_right hn)]
    exact hN n (le_of_max_le_left hn) (le_of_max_le_right hn)
  · rw [varB_H (le_of_max_le_right hn)]
    have := hup n (le_of_max_le_right hn)
    rwa [ell_ge4 hk, mul_one] at this

theorem closure_B_VarianceAbstractK3 : type_of% @ReaderB.readingVarianceAbstractK3 := by
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos 3 le_rfl
  refine ⟨c, 2 * C, hc, by linarith, max N 3, le_trans (by norm_num) (le_max_right N 3),
    fun n hn => ⟨?_, ?_⟩⟩
  · rw [varB_H (le_of_max_le_right hn)]
    exact hN n (le_of_max_le_left hn) (le_of_max_le_right hn)
  · have hn3 : 3 ≤ n := le_of_max_le_right hn
    rw [varB_H hn3]
    have h := hup n hn3
    rw [ell_3 (by omega)] at h
    have hl := log_ge_one hn3
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 hC.le]

/-! ### Reader C -/

theorem UC_eq (k : ℕ) : ReaderC.U k = OAI.RandomKSAT.U k := by
  unfold ReaderC.U OAI.RandomKSAT.U; rw [one_div, inv_pow]

theorem closure_C_variance_theorem : type_of% @ReaderC.reading_variance_theorem := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, hTlow⟩ := frozen_pos k hk
  refine ⟨C, c, hC, hc, fun n hn => ?_, ?_, fun B hB => ?_⟩
  · rw [varC_H (by omega) hn]; exact hup n hn
  · filter_upwards [eventually_ge_atTop (max N k)] with n hn
    rw [varC_H (by omega) (le_of_max_le_right hn)]
    exact hN n (le_of_max_le_left hn) (le_of_max_le_right hn)
  · rw [UC_eq] at hB
    obtain ⟨N', hN'⟩ := hTlow B hB
    filter_upwards [eventually_ge_atTop (max N' k)] with n hn
    rw [varC_T (le_of_max_le_right hn)]
    exact hN' n (le_of_max_le_left hn) (le_of_max_le_right hn)

theorem closure_C_variance_capped_upper : type_of% @ReaderC.reading_variance_capped_upper := by
  intro k hk B hB
  obtain ⟨-, -, -, -, -, -, hTup, -⟩ := frozen_pos k hk
  obtain ⟨C', hC'0, hC'⟩ := hTup B hB
  exact ⟨C', hC'0, fun n hn => by rw [varC_T hn]; exact hC' n hn⟩

theorem closure_C_variance_abstract_k4 : type_of% @ReaderC.reading_variance_abstract_k4 := by
  intro k hk
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos k (by omega)
  refine ⟨c, C, hc, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max N k)] with n hn
  have hnk : k ≤ n := le_of_max_le_right hn
  rw [varC_H (by omega) hnk]
  refine ⟨hN n (le_of_max_le_left hn) hnk, ?_⟩
  have := hup n hnk
  rwa [ell_ge4 hk, mul_one] at this

theorem closure_C_variance_abstract_k3 : type_of% @ReaderC.reading_variance_abstract_k3 := by
  obtain ⟨C, c, hC, hc, hup, ⟨N, hN⟩, -, -⟩ := frozen_pos 3 le_rfl
  refine ⟨c, 2 * C, hc, by linarith, ?_⟩
  filter_upwards [eventually_ge_atTop (max N 3)] with n hn
  have hn3 : 3 ≤ n := le_of_max_le_right hn
  rw [varC_H (by omega) hn3]
  refine ⟨hN n (le_of_max_le_left hn) hn3, ?_⟩
  have h := hup n hn3
  rw [ell_3 (by omega)] at h
  have hl := log_ge_one hn3
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_nonneg hn0 hC.le]

theorem closure_C_variance_abstract_clipping :
    type_of% @ReaderC.reading_variance_abstract_clipping := by
  intro k hk B hB
  exact closure_C_variance_capped_upper k hk B hB

end KsatClosure2

#print axioms KsatClosure2.closure_A_H_finite_moments
#print axioms KsatClosure2.closure_A_variance_identity
#print axioms KsatClosure2.closure_A_variance_theorem
#print axioms KsatClosure2.closure_A_variance_abstract_k_ge_4
#print axioms KsatClosure2.closure_A_variance_abstract_k_eq_3
#print axioms KsatClosure2.closure_B_Identity
#print axioms KsatClosure2.closure_B_VarianceTheorem
#print axioms KsatClosure2.closure_B_VarianceAbstractK4
#print axioms KsatClosure2.closure_B_VarianceAbstractK3
#print axioms KsatClosure2.closure_C_variance_theorem
#print axioms KsatClosure2.closure_C_variance_capped_upper
#print axioms KsatClosure2.closure_C_variance_abstract_k4
#print axioms KsatClosure2.closure_C_variance_abstract_k3
#print axioms KsatClosure2.closure_C_variance_abstract_clipping
