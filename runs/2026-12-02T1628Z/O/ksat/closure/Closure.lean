import Readings.ksat
import ComparatorChallenges.FixedClauseThreshold

/-!
# ksat (O114), closure 1 of 3: the limiting threshold for every `k ≥ 3`

Imports only the challenge `FixedClauseThreshold`; frozen theorem used: `OAI.FixedClauseThreshold.main`.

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

Links (all closed, form (a)):
* `ReaderA.reading_threshold_theorem`, `ReaderA.reading_threshold_abstract` ← `main` + `PA`.
* `ReaderB.readingThresholdTheorem` ← `main` + `PB`; `ReaderB.readingThresholdAbstract` (`∃!`) ← the
  same + `threshold_unique` (two strict-side thresholds coincide).
* `ReaderC.reading_threshold_theorem`, `ReaderC.reading_threshold_abstract` ← `main` + `PC`.
The readers' `k = 3` threshold sentences of the computing paper are closed in `Closure3.lean`
(from `Computability.main`). Gaps: none.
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


/-! ## The frozen probability is the hub ratio -/

namespace KsatClosure1

open Filter Topology KsatBridge

theorem frozen_eq_ratio (n k m : ℕ) :
    OAI.FixedClauseThreshold.properSATProbability n k m = ratio (OC n k) OSat m := by
  classical
  unfold OAI.FixedClauseThreshold.properSATProbability ratio
  have h1 : (Fintype.card (OAI.FixedClauseThreshold.Formula n k m) : ℝ) =
      (Nat.card (OC n k) : ℝ) ^ m := by
    rw [Fintype.card_eq_nat_card, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin m),
      Fintype.card_fin]
    push_cast; rfl
  rw [h1, Fintype.card_eq_nat_card]; rfl

theorem PA (n k m : ℕ) : ReaderA.P k n m = OAI.FixedClauseThreshold.properSATProbability n k m := by
  rw [frozen_eq_ratio, ratioA_eq]

theorem PB (n k m : ℕ) : ReaderB.P n k m = OAI.FixedClauseThreshold.properSATProbability n k m := by
  rw [frozen_eq_ratio, ratioB_eq]

theorem PC (n k m : ℕ) : ReaderC.Pn n k m = OAI.FixedClauseThreshold.properSATProbability n k m := by
  rw [frozen_eq_ratio, ratioC_eq]

/-- Two strict-side thresholds of one sequence family coincide. -/
theorem threshold_unique (f : ℕ → ℕ → ℝ) {α β : ℝ} (hα : 0 < α)
    (h1 : ∀ c : ℝ, 0 ≤ c → c < β → Tendsto (fun n : ℕ => f n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 1))
    (h0 : ∀ c : ℝ, α < c → Tendsto (fun n : ℕ => f n ⌊c * (n : ℝ)⌋₊) atTop (𝓝 0)) :
    β ≤ α := by
  by_contra h
  rw [not_le] at h
  have hc1 := h1 ((α + β) / 2) (by linarith) (by linarith)
  have hc0 := h0 ((α + β) / 2) (by linarith)
  exact one_ne_zero (tendsto_nhds_unique hc1 hc0)

/-! ## Reader A -/

theorem closure_A_threshold_theorem : type_of% @ReaderA.reading_threshold_theorem := by
  intro k hk
  obtain ⟨α, hα, h1, h0⟩ := OAI.FixedClauseThreshold.main k hk
  refine ⟨α, hα, fun c hc hcα => ?_, fun c hc => ?_⟩
  · simpa only [PA] using h1 c hc hcα
  · simpa only [PA] using h0 c hc

theorem closure_A_threshold_abstract : type_of% @ReaderA.reading_threshold_abstract := by
  intro k hk
  obtain ⟨α, hα, h1, h0⟩ := closure_A_threshold_theorem k hk
  exact ⟨α, hα, h1, h0⟩

/-! ## Reader B -/

theorem closure_B_ThresholdTheorem : type_of% @ReaderB.readingThresholdTheorem := by
  intro k hk
  obtain ⟨α, hα, h1, h0⟩ := OAI.FixedClauseThreshold.main k hk
  refine ⟨α, hα, fun c hc => ⟨fun hcα => ?_, fun hcα => ?_⟩⟩
  · simpa only [PB] using h1 c hc hcα
  · simpa only [PB] using h0 c hcα

theorem closure_B_ThresholdAbstract : type_of% @ReaderB.readingThresholdAbstract := by
  intro k hk
  obtain ⟨α, hα⟩ := closure_B_ThresholdTheorem k hk
  refine ⟨α, hα, fun β hβ => le_antisymm ?_ ?_⟩
  · exact threshold_unique (fun n m => ReaderB.P n k m) hα.1
      (fun c hc hcβ => (hβ.2 c hc).1 hcβ) (fun c hc => (hα.2 c (by linarith [hα.1])).2 hc)
  · exact threshold_unique (fun n m => ReaderB.P n k m) hβ.1
      (fun c hc hcα => (hα.2 c hc).1 hcα) (fun c hc => (hβ.2 c (by linarith [hβ.1])).2 hc)

/-! ## Reader C -/

theorem closure_C_threshold_theorem : type_of% @ReaderC.reading_threshold_theorem := by
  intro k hk
  obtain ⟨α, hα, h1, h0⟩ := OAI.FixedClauseThreshold.main k hk
  refine ⟨α, hα, fun c hc hcα => ?_, fun c hc => ?_⟩
  · simpa only [PC] using h1 c hc hcα
  · simpa only [PC] using h0 c hc

theorem closure_C_threshold_abstract : type_of% @ReaderC.reading_threshold_abstract :=
  closure_C_threshold_theorem

end KsatClosure1

#print axioms KsatClosure1.closure_A_threshold_theorem
#print axioms KsatClosure1.closure_A_threshold_abstract
#print axioms KsatClosure1.closure_B_ThresholdTheorem
#print axioms KsatClosure1.closure_B_ThresholdAbstract
#print axioms KsatClosure1.closure_C_threshold_theorem
#print axioms KsatClosure1.closure_C_threshold_abstract
