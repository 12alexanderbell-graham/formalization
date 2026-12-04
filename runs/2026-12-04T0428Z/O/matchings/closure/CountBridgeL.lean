import Readings.matchings
import ComparatorChallenges.SingletonLoopMatching

/-!
# Count bridge L1 (family matchings, O154): frozen `OAI.LoopMatching.count` versus the readers' counts

Pure counting identities, no machines and no encodings. This file cannot share a module with
`CountBridgeB.lean`: the two frozen challenge files both declare `OAI.BinaryMatching.Record`, `Pair`,
`completeGraph`, ... and cannot be imported together, so the pair-level facts are repeated here.

* `toSym2 n : Pair n ↪ Sym2 (Fin n)`, `⟨(i, j), _⟩ ↦ s(i, j)`, carries the frozen partial matchings bijectively
  onto reader A's partial pairings (`isPartialPairing_map_iff`, `exists_map_eq`), and `loopVertices M` onto the
  vertices covered by no pair (`mem_loopVertices`).
* `count_eq_loopCount`: for every frozen `G` and every `k`, `ℓ` agreeing with the frozen pair and loop
  multiplicities, `count G = ReaderA.loopCount G.n k ℓ` (`count_eq_loopCount'`: after transport along
  `G.n = n`); `kOf G.ordinary`, `loopMultiplicity G` are such `k`, `ℓ` for every `G` (`count_eq_loopCount_kOf`).
* `Nloop_eq_loopCount`: `ReaderB.Nloop n k ℓ = ReaderA.loopCount n k ℓ`.
* `compactLoopInput n k ℓ R L hR hL`: for `hR : CompactPairs n k R`, `hL : CompactLoops n ℓ L`, the frozen
  `Input` with `n`, exactly the pair records `R` and exactly the loop records `L` (same order); its
  multiplicities agree with `k`, `ℓ`, and its frozen count is `loopCount n k ℓ`. `loopInputOf n k ℓ` is the
  instance with the positive pair records in lexicographic order and the positive loop records in vertex order.

Refutation attempts (n = 0: both sides `1`; n = 1: both sides `ℓ 0`; `ℓ = 0` or `k = 0` somewhere; diagonal
values of `k`: unused on both sides; duplicate keys: excluded by `unique`; `find?` returning the first match:
harmless since keys are unique) found nothing: the identities hold as stated.
-/

namespace ClosureCountBridgeL

open OAI OAI.BinaryMatching OAI.MatchingEntropy

/-! ## Generic finset facts -/

theorem card_filter_le_one_iff {α : Type*} (s : Finset α) (p : α → Prop) {inst : DecidablePred p} :
    (s.filter p).card ≤ 1 ↔ ∀ a ∈ s, ∀ b ∈ s, p a → p b → a = b := by
  rw [Finset.card_le_one]
  simp only [Finset.mem_filter]
  exact ⟨fun h a ha b hb hpa hpb => h a ⟨ha, hpa⟩ b ⟨hb, hpb⟩,
    fun h a ha b hb => h a ha.1 b hb.1 ha.2 hb.2⟩

/-! ## Increasing pairs as unordered pairs -/

/-- `⟨(i, j), i < j⟩ ↦ s(i, j)`. -/
def toSym2 (n : ℕ) : Pair n ↪ Sym2 (Fin n) where
  toFun e := s(e.1.1, e.1.2)
  inj' := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    simp only [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd (lt_trans hab hcd) (lt_irrefl _)

@[simp] theorem toSym2_apply (n : ℕ) (e : Pair n) : toSym2 n e = s(e.1.1, e.1.2) := rfl

theorem incident_iff {n : ℕ} (v : Fin n) (e : Pair n) :
    (completeGraph n).Incident v e ↔ v ∈ toSym2 n e := by
  show (e.1.1 = v ∨ e.1.2 = v) ↔ v ∈ s(e.1.1, e.1.2)
  rw [Sym2.mem_iff]
  exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩

theorem not_isDiag_of_mem_map {n : ℕ} (M : Finset (Pair n)) :
    ∀ e ∈ M.map (toSym2 n), ¬ e.IsDiag := by
  intro e he
  obtain ⟨p, -, rfl⟩ := Finset.mem_map.mp he
  rw [toSym2_apply, Sym2.mk_isDiag_iff]
  exact ne_of_lt p.2

/-- Every set of non-diagonal unordered pairs is the image of a set of increasing pairs. -/
theorem exists_map_eq {n : ℕ} (S : Finset (Sym2 (Fin n))) (hS : ∀ e ∈ S, ¬ e.IsDiag) :
    ∃ M : Finset (Pair n), M.map (toSym2 n) = S := by
  classical
  refine ⟨Finset.univ.filter (fun p => toSym2 n p ∈ S), ?_⟩
  ext e
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact hp
  · intro he
    have hd := hS e he
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      rcases lt_or_gt_of_ne hd with hlt | hlt
      · exact ⟨⟨(a, b), hlt⟩, he, rfl⟩
      · refine ⟨⟨(b, a), hlt⟩, ?_, ?_⟩
        · rw [toSym2_apply]; rw [Sym2.eq_swap]; exact he
        · rw [toSym2_apply]; exact Sym2.eq_swap

theorem card_map_filter_le_one_iff {n : ℕ} (M : Finset (Pair n)) (v : Fin n)
    {inst : DecidablePred (fun e : Sym2 (Fin n) => v ∈ e)} :
    ((M.map (toSym2 n)).filter (fun e => v ∈ e)).card ≤ 1 ↔
      ∀ e ∈ M, ∀ f ∈ M, (completeGraph n).Incident v e → (completeGraph n).Incident v f → e = f := by
  rw [Finset.filter_map, Finset.card_map, card_filter_le_one_iff]
  exact ⟨fun h a ha b hb h1 h2 => h a ha b hb ((incident_iff v a).mp h1) ((incident_iff v b).mp h2),
    fun h a ha b hb h1 h2 => h a ha b hb ((incident_iff v a).mpr h1) ((incident_iff v b).mpr h2)⟩

/-- The frozen partial matchings are exactly reader A's partial pairings, through `toSym2`. -/
theorem isPartialPairing_map_iff {n : ℕ} (M : Finset (Pair n)) :
    ReaderA.IsPartialPairing n (M.map (toSym2 n)) ↔ LoopMatching.IsPartialMatching n M := by
  unfold ReaderA.IsPartialPairing LoopMatching.IsPartialMatching
  constructor
  · rintro ⟨-, h⟩ v
    exact (card_map_filter_le_one_iff M v).mp (h v)
  · intro h
    exact ⟨not_isDiag_of_mem_map M, fun v => (card_map_filter_le_one_iff M v).mpr (h v)⟩

/-- The frozen loop vertices are the vertices covered by no pair of the image. -/
theorem mem_loopVertices {n : ℕ} (M : LoopMatching.PartialMatching n) (v : Fin n) :
    v ∈ LoopMatching.loopVertices M ↔ ∀ e ∈ M.val.map (toSym2 n), v ∉ e := by
  unfold LoopMatching.loopVertices
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro h _ he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact fun hv => h a ha ((incident_iff v a).mpr hv)
  · intro h a ha hinc
    exact h _ (Finset.mem_map_of_mem _ ha) ((incident_iff v a).mp hinc)

/-- The core identity: a sum over frozen partial matchings is reader A's sum over partial pairings. -/
theorem sum_partial_eq (n : ℕ) (f : Pair n → ℕ) (g : Fin n → ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ)
    (hk : ∀ e, f e = k (toSym2 n e)) (hℓ : ∀ v, g v = ℓ v) :
    ∑ M : LoopMatching.PartialMatching n,
        (∏ e ∈ M.val, f e) * ∏ v ∈ LoopMatching.loopVertices M, g v = ReaderA.loopCount n k ℓ := by
  classical
  unfold ReaderA.loopCount
  refine Finset.sum_bij (fun M _ => M.val.map (toSym2 n)) ?_ ?_ ?_ ?_
  · intro M _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPartialPairing_map_iff M.val).mpr M.2⟩
  · intro M₁ _ M₂ _ h
    exact Subtype.ext (Finset.map_injective _ h)
  · intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    obtain ⟨M, rfl⟩ := exists_map_eq S hS'.1
    exact ⟨⟨M, (isPartialPairing_map_iff M).mp hS'⟩, Finset.mem_univ _, rfl⟩
  · intro M _
    rw [Finset.prod_map]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun e _ => hk e))
      (Finset.prod_congr (Finset.ext (fun v => ?_)) (fun v _ => hℓ v))
    exact ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (mem_loopVertices M v).mp h⟩,
      fun h => (mem_loopVertices M v).mpr (Finset.mem_filter.mp h).2⟩

/-! ## L1: the frozen count is reader A's `loopCount` -/

/-- (L1, general form) Any `k`, `ℓ` agreeing with the frozen pair and loop multiplicities. -/
theorem count_eq_loopCount (G : LoopMatching.Input) (k : Sym2 (Fin G.n) → ℕ) (ℓ : Fin G.n → ℕ)
    (hk : ∀ e : Pair G.n, BinaryMatching.multiplicity G.ordinary e = k s(e.1.1, e.1.2))
    (hℓ : ∀ v, LoopMatching.loopMultiplicity G v = ℓ v) :
    LoopMatching.count G = ReaderA.loopCount G.n k ℓ := by
  unfold LoopMatching.count LoopMatching.weight
  exact sum_partial_eq G.n _ _ k ℓ hk hℓ

/-- (L1, transported along `G.n = n`.) -/
theorem count_eq_loopCount' (n : ℕ) (G : LoopMatching.Input) (hn : G.n = n) (k : Sym2 (Fin n) → ℕ)
    (ℓ : Fin n → ℕ)
    (hk : ∀ (i j : Fin n) (hij : i < j),
      BinaryMatching.multiplicity G.ordinary ⟨(Fin.cast hn.symm i, Fin.cast hn.symm j), hij⟩ = k s(i, j))
    (hℓ : ∀ v : Fin n, LoopMatching.loopMultiplicity G (Fin.cast hn.symm v) = ℓ v) :
    LoopMatching.count G = ReaderA.loopCount n k ℓ := by
  subst hn
  exact count_eq_loopCount G k ℓ (fun e => hk e.1.1 e.1.2 e.2) (fun v => hℓ v)

/-- The pair multiplicity table of a frozen input, on unordered pairs (`0` on the diagonal). -/
def kOf (G : BinaryMatching.Input) : Sym2 (Fin G.n) → ℕ :=
  Sym2.lift ⟨fun i j => if h : i < j then BinaryMatching.multiplicity G ⟨(i, j), h⟩
      else if h' : j < i then BinaryMatching.multiplicity G ⟨(j, i), h'⟩ else 0, by
    intro i j
    dsimp only
    split_ifs <;> first | rfl | (exfalso; exact lt_asymm ‹_› ‹_›)⟩

theorem kOf_apply (G : BinaryMatching.Input) (e : Pair G.n) :
    kOf G s(e.1.1, e.1.2) = BinaryMatching.multiplicity G e := by
  simp only [kOf, Sym2.lift_mk]
  split_ifs <;> first | rfl | exact absurd e.2 ‹_›

/-- Every frozen instance is a reader instance. -/
theorem count_eq_loopCount_kOf (G : LoopMatching.Input) :
    LoopMatching.count G = ReaderA.loopCount G.n (kOf G.ordinary) (LoopMatching.loopMultiplicity G) :=
  count_eq_loopCount G _ _ (fun e => (kOf_apply G.ordinary e).symm) (fun _ => rfl)

/-! ## Reader B's count -/

theorem loopCovers_iff (n : ℕ) (L : Finset (Fin n)) (M : Finset (Sym2 (Fin n))) :
    ReaderB.loopCovers n L M ↔
      ReaderA.IsPartialPairing n M ∧ ∀ v, v ∈ L ↔ ∀ e ∈ M, v ∉ e := by
  classical
  have hc : ∀ v, (M.filter (fun e => v ∈ e)).card = 0 ↔ ∀ e ∈ M, v ∉ e := by
    intro v
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  unfold ReaderB.loopCovers ReaderA.IsPartialPairing
  constructor
  · rintro ⟨hd, h⟩
    refine ⟨⟨hd, fun v => ?_⟩, fun v => ?_⟩
    · have := h v
      split_ifs at this <;> omega
    · have := h v
      rw [← hc]
      by_cases hv : v ∈ L
      · rw [if_pos hv] at this
        exact ⟨fun _ => by omega, fun _ => hv⟩
      · rw [if_neg hv] at this
        exact ⟨fun h' => absurd h' hv, fun h' => by omega⟩
  · rintro ⟨⟨hd, h1⟩, hL⟩
    refine ⟨hd, fun v => ?_⟩
    have h1v := h1 v
    have hv := (hL v).trans (hc v).symm
    by_cases hvL : v ∈ L
    · rw [if_pos hvL, hv.mp hvL]
    · rw [if_neg hvL]
      have : (M.filter (fun e => v ∈ e)).card ≠ 0 := fun h0 => hvL (hv.mpr h0)
      omega

theorem Nloop_eq_loopCount (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) :
    ReaderB.Nloop n k ℓ = ReaderA.loopCount n k ℓ := by
  classical
  unfold ReaderB.Nloop ReaderA.loopCount
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun M _ => ?_)
  by_cases hM : ReaderA.IsPartialPairing n M
  · rw [if_pos hM]
    have hU : ∀ L, ReaderB.loopCovers n L M ↔
        L = Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e) := by
      intro L
      rw [loopCovers_iff, Finset.ext_iff]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨hM, h⟩⟩
    rw [Finset.sum_congr rfl (fun L _ => if_congr (hU L) rfl rfl), Finset.sum_ite_eq',
      if_pos (Finset.mem_univ _), mul_comm]
  · rw [if_neg hM]
    refine Finset.sum_eq_zero (fun L _ => ?_)
    rw [if_neg]
    exact fun h => hM ((loopCovers_iff n L M).mp h).1

theorem count_eq_Nloop (G : LoopMatching.Input) (k : Sym2 (Fin G.n) → ℕ) (ℓ : Fin G.n → ℕ)
    (hk : ∀ e : Pair G.n, BinaryMatching.multiplicity G.ordinary e = k s(e.1.1, e.1.2))
    (hℓ : ∀ v, LoopMatching.loopMultiplicity G v = ℓ v) :
    LoopMatching.count G = ReaderB.Nloop G.n k ℓ := by
  rw [Nloop_eq_loopCount]
  exact count_eq_loopCount G k ℓ hk hℓ

theorem count_eq_Nloop' (n : ℕ) (G : LoopMatching.Input) (hn : G.n = n) (k : Sym2 (Fin n) → ℕ)
    (ℓ : Fin n → ℕ)
    (hk : ∀ (i j : Fin n) (hij : i < j),
      BinaryMatching.multiplicity G.ordinary ⟨(Fin.cast hn.symm i, Fin.cast hn.symm j), hij⟩ = k s(i, j))
    (hℓ : ∀ v : Fin n, LoopMatching.loopMultiplicity G (Fin.cast hn.symm v) = ℓ v) :
    LoopMatching.count G = ReaderB.Nloop n k ℓ := by
  rw [Nloop_eq_loopCount]
  exact count_eq_loopCount' n G hn k ℓ hk hℓ

/-! ## Reading the records -/

theorem multiplicity_eq_of_mem (G : BinaryMatching.Input) (e : Pair G.n) (r : Record) (hr : r ∈ G.records)
    (hl : r.left = e.1.1.val) (hrt : r.right = e.1.2.val) :
    BinaryMatching.multiplicity G e = r.multiplicity := by
  unfold BinaryMatching.multiplicity
  split
  · next hf =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hl, hrt]) (hf r hr)
  · next a hf =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
    have : a = r := List.inj_on_of_nodup_map G.unique ha hr (by simp [hpa.1, hpa.2, hl, hrt])
    rw [this]

theorem multiplicity_eq_zero (G : BinaryMatching.Input) (e : Pair G.n)
    (h : ∀ r ∈ G.records, ¬ (r.left = e.1.1.val ∧ r.right = e.1.2.val)) :
    BinaryMatching.multiplicity G e = 0 := by
  unfold BinaryMatching.multiplicity
  split
  · rfl
  · next a hf =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
    exact absurd hpa (h a ha)

theorem loopMultiplicity_eq_of_mem (G : LoopMatching.Input) (v : Fin G.n) (r : LoopMatching.LoopRecord)
    (hr : r ∈ G.loops) (hv : r.vertex = v.val) :
    LoopMatching.loopMultiplicity G v = r.multiplicity := by
  unfold LoopMatching.loopMultiplicity
  split
  · next hf =>
    rw [List.find?_eq_none] at hf
    exact absurd (by simp [hv]) (hf r hr)
  · next a hf =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    simp only [beq_iff_eq] at hpa
    have : a = r := List.inj_on_of_nodup_map G.unique ha hr (by simp [hpa, hv])
    rw [this]

theorem loopMultiplicity_eq_zero (G : LoopMatching.Input) (v : Fin G.n)
    (h : ∀ r ∈ G.loops, r.vertex ≠ v.val) : LoopMatching.loopMultiplicity G v = 0 := by
  unfold LoopMatching.loopMultiplicity
  split
  · rfl
  · next a hf =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    simp only [beq_iff_eq] at hpa
    exact absurd hpa (h a ha)

/-! ## Reader A's compact instances are frozen instances -/

/-- A reader triple `(i, j, m)` as a frozen record. -/
def toRecord (r : ℕ × ℕ × ℕ) : Record := ⟨r.1, r.2.1, r.2.2⟩

/-- A reader pair `(i, m)` as a frozen loop record. -/
def toLoopRecord (r : ℕ × ℕ) : LoopMatching.LoopRecord := ⟨r.1, r.2⟩

/-- The frozen binary `Input` with `n` vertices and exactly the records `R`. -/
def compactInput (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) : BinaryMatching.Input where
  n := n
  records := R.map toRecord
  valid := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, j, hij, -, rfl⟩ := (h.2 r).mp hr
    exact ⟨hij, j.2⟩
  unique := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ h.1
    intro x hx y hy hxy
    obtain ⟨i, j, -, -, rfl⟩ := (h.2 x).mp hx
    obtain ⟨i', j', -, -, rfl⟩ := (h.2 y).mp hy
    simp only [Function.comp, toRecord, Prod.mk.injEq] at hxy
    have hi : i = i' := Fin.ext hxy.1
    have hj : j = j' := Fin.ext hxy.2
    subst hi; subst hj; rfl

theorem compactInput_multiplicity (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) (e : Pair n) :
    BinaryMatching.multiplicity (compactInput n k R h) e = k s(e.1.1, e.1.2) := by
  rcases Nat.eq_zero_or_pos (k s(e.1.1, e.1.2)) with h0 | hpos
  · rw [h0]
    apply multiplicity_eq_zero
    intro r hr hkey
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, j, -, hk, rfl⟩ := (h.2 x).mp hx
    simp only [toRecord] at hkey
    have hi : i = e.1.1 := Fin.ext hkey.1
    have hj : j = e.1.2 := Fin.ext hkey.2
    subst hi; subst hj
    omega
  · apply multiplicity_eq_of_mem (compactInput n k R h) e (toRecord (e.1.1.val, e.1.2.val, k s(e.1.1, e.1.2)))
    · exact List.mem_map.mpr ⟨_, (h.2 _).mpr ⟨e.1.1, e.1.2, e.2, hpos, rfl⟩, rfl⟩
    · rfl
    · rfl

/-- The frozen loop `Input` with `n` vertices, exactly the pair records `R` and the loop records `L`. -/
def compactLoopInput (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) (R : List (ℕ × ℕ × ℕ))
    (L : List (ℕ × ℕ)) (hR : ReaderA.CompactPairs n k R) (hL : ReaderA.CompactLoops n ℓ L) :
    LoopMatching.Input where
  ordinary := compactInput n k R hR
  loops := L.map toLoopRecord
  valid := by
    intro e he
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, -, rfl⟩ := (hL.2 r).mp hr
    exact i.2
  unique := by
    rw [List.map_map]
    refine List.Nodup.map_on ?_ hL.1
    intro x hx y hy hxy
    obtain ⟨i, -, rfl⟩ := (hL.2 x).mp hx
    obtain ⟨i', -, rfl⟩ := (hL.2 y).mp hy
    simp only [Function.comp, toLoopRecord] at hxy
    have hi : i = i' := Fin.ext hxy
    subst hi; rfl

theorem compactLoopInput_n (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) (R : List (ℕ × ℕ × ℕ))
    (L : List (ℕ × ℕ)) (hR : ReaderA.CompactPairs n k R) (hL : ReaderA.CompactLoops n ℓ L) :
    (compactLoopInput n k ℓ R L hR hL).n = n := rfl

theorem compactLoopInput_records (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) (hR : ReaderA.CompactPairs n k R)
    (hL : ReaderA.CompactLoops n ℓ L) :
    (compactLoopInput n k ℓ R L hR hL).ordinary.records = R.map toRecord ∧
      (compactLoopInput n k ℓ R L hR hL).loops = L.map toLoopRecord := ⟨rfl, rfl⟩

theorem compactLoopInput_loopMultiplicity (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) (hR : ReaderA.CompactPairs n k R)
    (hL : ReaderA.CompactLoops n ℓ L) (v : Fin n) :
    LoopMatching.loopMultiplicity (compactLoopInput n k ℓ R L hR hL) v = ℓ v := by
  rcases Nat.eq_zero_or_pos (ℓ v) with h0 | hpos
  · rw [h0]
    apply loopMultiplicity_eq_zero
    intro r hr hkey
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
    obtain ⟨i, hi, rfl⟩ := (hL.2 x).mp hx
    simp only [toLoopRecord] at hkey
    have : i = v := Fin.ext hkey
    subst this
    omega
  · apply loopMultiplicity_eq_of_mem (compactLoopInput n k ℓ R L hR hL) v (toLoopRecord (v.val, ℓ v))
    · exact List.mem_map.mpr ⟨_, (hL.2 _).mpr ⟨v, hpos, rfl⟩, rfl⟩
    · rfl

/-- (L1 on reader A's compact instances.) -/
theorem count_compactLoopInput (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ)
    (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) (hR : ReaderA.CompactPairs n k R)
    (hL : ReaderA.CompactLoops n ℓ L) :
    LoopMatching.count (compactLoopInput n k ℓ R L hR hL) = ReaderA.loopCount n k ℓ :=
  count_eq_loopCount (compactLoopInput n k ℓ R L hR hL) k ℓ (compactInput_multiplicity n k R hR)
    (compactLoopInput_loopMultiplicity n k ℓ R L hR hL)

/-! ## The ordered instance built from `k`, `ℓ` -/

theorem mem_upperPairs (n : ℕ) (p : Fin n × Fin n) : p ∈ ReaderA.upperPairs n ↔ p.1 < p.2 := by
  obtain ⟨a, b⟩ := p
  simp [ReaderA.upperPairs]

theorem upperPairs_nodup (n : ℕ) : (ReaderA.upperPairs n).Nodup := by
  unfold ReaderA.upperPairs
  rw [List.nodup_flatMap]
  constructor
  · intro i _
    refine List.Nodup.map (fun a b h => (Prod.mk.inj h).2) ?_
    exact (List.nodup_finRange n).filter _
  · refine (List.nodup_finRange n).pairwise_of_forall_ne ?_
    intro a _ b _ hab x hxa hxb
    simp only [List.mem_map, List.mem_filter] at hxa hxb
    obtain ⟨_, _, rfl⟩ := hxa
    obtain ⟨_, _, hx⟩ := hxb
    exact hab (Prod.mk.inj hx).1.symm

/-- The positive pair records `(i, j, k s(i, j))`, `i < j`, in lexicographic order. -/
def lexRecords (n : ℕ) (k : Sym2 (Fin n) → ℕ) : List (ℕ × ℕ × ℕ) :=
  ((ReaderA.upperPairs n).filter (fun p => 0 < k s(p.1, p.2))).map
    (fun p => (p.1.val, p.2.val, k s(p.1, p.2)))

theorem compactPairs_lexRecords (n : ℕ) (k : Sym2 (Fin n) → ℕ) :
    ReaderA.CompactPairs n k (lexRecords n k) := by
  refine ⟨?_, ?_⟩
  · refine List.Nodup.map (fun p q hpq => ?_) ((upperPairs_nodup n).filter _)
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.ext hpq.1) (Fin.ext hpq.2.1)
  · intro r
    simp only [lexRecords, List.mem_map, List.mem_filter, mem_upperPairs, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨i, j⟩, ⟨hij, hk⟩, rfl⟩
      exact ⟨i, j, hij, hk, rfl⟩
    · rintro ⟨i, j, hij, hk, rfl⟩
      exact ⟨(i, j), ⟨hij, hk⟩, rfl⟩

/-- The positive loop records `(i, ℓ i)` in vertex order. -/
def vertexLoops (n : ℕ) (ℓ : Fin n → ℕ) : List (ℕ × ℕ) :=
  ((List.finRange n).filter (fun i => 0 < ℓ i)).map (fun i => (i.val, ℓ i))

theorem compactLoops_vertexLoops (n : ℕ) (ℓ : Fin n → ℕ) :
    ReaderA.CompactLoops n ℓ (vertexLoops n ℓ) := by
  refine ⟨?_, ?_⟩
  · refine List.Nodup.map (fun p q hpq => ?_) ((List.nodup_finRange n).filter _)
    simp only [Prod.mk.injEq] at hpq
    exact Fin.ext hpq.1
  · intro r
    simp only [vertexLoops, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩, fun ⟨a, ha, h⟩ => ⟨a, ha, h.symm⟩⟩

/-- The frozen loop input built from `k`, `ℓ`. -/
def loopInputOf (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) : LoopMatching.Input :=
  compactLoopInput n k ℓ (lexRecords n k) (vertexLoops n ℓ) (compactPairs_lexRecords n k)
    (compactLoops_vertexLoops n ℓ)

/-- (L1, concrete form.) -/
theorem count_loopInputOf (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) :
    LoopMatching.count (loopInputOf n k ℓ) = ReaderA.loopCount n k ℓ :=
  count_compactLoopInput n k ℓ _ _ _ _

theorem count_loopInputOf_Nloop (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) :
    LoopMatching.count (loopInputOf n k ℓ) = ReaderB.Nloop n k ℓ := by
  rw [Nloop_eq_loopCount]
  exact count_loopInputOf n k ℓ

end ClosureCountBridgeL

#print axioms ClosureCountBridgeL.count_eq_loopCount
#print axioms ClosureCountBridgeL.count_eq_loopCount'
#print axioms ClosureCountBridgeL.count_eq_loopCount_kOf
#print axioms ClosureCountBridgeL.Nloop_eq_loopCount
#print axioms ClosureCountBridgeL.count_eq_Nloop
#print axioms ClosureCountBridgeL.count_eq_Nloop'
#print axioms ClosureCountBridgeL.compactLoopInput_records
#print axioms ClosureCountBridgeL.compactInput_multiplicity
#print axioms ClosureCountBridgeL.compactLoopInput_loopMultiplicity
#print axioms ClosureCountBridgeL.count_compactLoopInput
#print axioms ClosureCountBridgeL.count_loopInputOf
#print axioms ClosureCountBridgeL.count_loopInputOf_Nloop
