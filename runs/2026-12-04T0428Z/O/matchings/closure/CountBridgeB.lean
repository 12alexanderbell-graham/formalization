import Readings.matchings
import ComparatorChallenges.BinaryMatching

/-!
# Count bridge B1 (family matchings, O154): frozen `OAI.BinaryMatching.count` versus the readers' counts

Pure counting identities, no machines and no encodings.

* `toSym2 n : Pair n ↪ Sym2 (Fin n)`, `⟨(i, j), _⟩ ↦ s(i, j)`, carries the frozen perfect matchings of
  `completeGraph n` bijectively onto reader A's pairings (`isPairing_map_iff`, `exists_map_eq`).
* `count_eq_pairCount`: for every frozen `G` and every `k` agreeing with `multiplicity G` on the pairs
  `i < j`, `count G = ReaderA.pairCount G.n k` (`count_eq_pairCount'`: the same after transport along
  `G.n = n`); `kOf G` is such a `k` for every `G` (`count_eq_pairCount_kOf`), so every frozen instance is a
  reader instance.
* `Ncount_eq_pairCount`: `ReaderB.Ncount n k = ReaderA.pairCount n k`.
* `compactInput n k R h`: for `h : ReaderA.CompactPairs n k R`, the frozen `Input` with `n` and exactly the
  records `R` (as `Record`s, same order); its multiplicities agree with `k` (`compactInput_multiplicity`) and
  `count (compactInput n k R h) = ReaderA.pairCount n k`. `inputOf n k` is the instance whose records are the
  pairs `i < j` with `k s(i, j) > 0` in lexicographic order (reader A's `upperPairs` order).
* `multiplicity_eq_of_mem`, `multiplicity_eq_zero`: `multiplicity` reads the unique record with the given key
  (the `find?` returning the first match is harmless because keys are unique), and `0` when there is none.

Refutation attempts (n = 0: both sides `1`, the empty matching; n = 1 and odd n: both sides `0`; values of
`k` on the diagonal: never used on either side; `k = 0` on some pairs: matches records of multiplicity `0` or
absent records; duplicate keys: excluded by `unique`) found nothing: the identities hold as stated.
-/

namespace ClosureCountBridgeB

open OAI OAI.BinaryMatching OAI.MatchingEntropy

/-! ## Generic finset facts -/

theorem card_filter_eq_one_iff {α : Type*} (s : Finset α) (p : α → Prop) {inst : DecidablePred p} :
    (s.filter p).card = 1 ↔ ∃! a, a ∈ s ∧ p a := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨a, ha⟩
    have h := Finset.ext_iff.mp ha
    refine ⟨a, Finset.mem_filter.mp ((h a).mpr (Finset.mem_singleton_self a)), fun b hb => ?_⟩
    exact Finset.mem_singleton.mp ((h b).mp (Finset.mem_filter.mpr hb))
  · rintro ⟨a, ha, huniq⟩
    exact ⟨a, Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_filter.mpr ha, fun b hb => huniq b (Finset.mem_filter.mp hb)⟩⟩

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

theorem card_map_filter_eq_one_iff {n : ℕ} (M : Finset (Pair n)) (v : Fin n)
    {inst : DecidablePred (fun e : Sym2 (Fin n) => v ∈ e)} :
    ((M.map (toSym2 n)).filter (fun e => v ∈ e)).card = 1 ↔
      ∃! e, e ∈ M ∧ (completeGraph n).Incident v e := by
  rw [Finset.filter_map, Finset.card_map, card_filter_eq_one_iff]
  exact existsUnique_congr (fun e => and_congr_right (fun _ => (incident_iff v e).symm))

/-- The frozen perfect matchings are exactly reader A's pairings, through `toSym2`. -/
theorem isPairing_map_iff {n : ℕ} (M : Finset (Pair n)) :
    ReaderA.IsPairing n (M.map (toSym2 n)) ↔ (completeGraph n).IsPerfectMatching M := by
  unfold ReaderA.IsPairing LooplessGraph.IsPerfectMatching
  constructor
  · rintro ⟨-, h⟩ v
    exact (card_map_filter_eq_one_iff M v).mp (h v)
  · intro h
    exact ⟨not_isDiag_of_mem_map M, fun v => (card_map_filter_eq_one_iff M v).mpr (h v)⟩

/-- The core identity: a sum over frozen perfect matchings is reader A's sum over pairings. -/
theorem sum_matching_eq (n : ℕ) (f : Pair n → ℕ) (k : Sym2 (Fin n) → ℕ)
    (hk : ∀ e, f e = k (toSym2 n e)) :
    ∑ M : (completeGraph n).Matching, ∏ e ∈ M.val, f e = ReaderA.pairCount n k := by
  classical
  unfold ReaderA.pairCount
  refine Finset.sum_bij (fun M _ => M.val.map (toSym2 n)) ?_ ?_ ?_ ?_
  · intro M _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isPairing_map_iff M.val).mpr M.2⟩
  · intro M₁ _ M₂ _ h
    exact Subtype.ext (Finset.map_injective _ h)
  · intro S hS
    have hS' := (Finset.mem_filter.mp hS).2
    obtain ⟨M, rfl⟩ := exists_map_eq S hS'.1
    exact ⟨⟨M, (isPairing_map_iff M).mp hS'⟩, Finset.mem_univ _, rfl⟩
  · intro M _
    rw [Finset.prod_map]
    exact Finset.prod_congr rfl (fun e _ => hk e)

/-! ## B1: the frozen count is reader A's `pairCount` -/

/-- (B1, general form) Any `k` agreeing with the frozen multiplicities on the pairs `i < j`. -/
theorem count_eq_pairCount (G : Input) (k : Sym2 (Fin G.n) → ℕ)
    (hk : ∀ e : Pair G.n, BinaryMatching.multiplicity G e = k s(e.1.1, e.1.2)) :
    count G = ReaderA.pairCount G.n k := by
  unfold count
  exact sum_matching_eq G.n _ k hk

/-- (B1, transported along `G.n = n`.) -/
theorem count_eq_pairCount' (n : ℕ) (G : Input) (hn : G.n = n) (k : Sym2 (Fin n) → ℕ)
    (hk : ∀ (i j : Fin n) (hij : i < j),
      BinaryMatching.multiplicity G ⟨(Fin.cast hn.symm i, Fin.cast hn.symm j), hij⟩ = k s(i, j)) :
    count G = ReaderA.pairCount n k := by
  subst hn
  exact count_eq_pairCount G k (fun e => hk e.1.1 e.1.2 e.2)

/-- The multiplicity table of a frozen input, as a function on unordered pairs (`0` on the diagonal). -/
def kOf (G : Input) : Sym2 (Fin G.n) → ℕ :=
  Sym2.lift ⟨fun i j => if h : i < j then BinaryMatching.multiplicity G ⟨(i, j), h⟩
      else if h' : j < i then BinaryMatching.multiplicity G ⟨(j, i), h'⟩ else 0, by
    intro i j
    dsimp only
    split_ifs <;> first | rfl | (exfalso; exact lt_asymm ‹_› ‹_›)⟩

theorem kOf_apply (G : Input) (e : Pair G.n) : kOf G s(e.1.1, e.1.2) = BinaryMatching.multiplicity G e := by
  simp only [kOf, Sym2.lift_mk]
  split_ifs <;> first | rfl | exact absurd e.2 ‹_›

/-- Every frozen instance is a reader instance: `count G = pairCount G.n (kOf G)`. -/
theorem count_eq_pairCount_kOf (G : Input) : count G = ReaderA.pairCount G.n (kOf G) :=
  count_eq_pairCount G (kOf G) (fun e => (kOf_apply G e).symm)

/-! ## Reader B's count -/

theorem Ncount_eq_pairCount (n : ℕ) (k : Sym2 (Fin n) → ℕ) :
    ReaderB.Ncount n k = ReaderA.pairCount n k := by
  unfold ReaderB.Ncount ReaderA.pairCount
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext M
  simp only [ReaderB.pairings, ReaderA.IsPairing, Finset.mem_filter, Finset.mem_univ, true_and]

theorem count_eq_Ncount (G : Input) (k : Sym2 (Fin G.n) → ℕ)
    (hk : ∀ e : Pair G.n, BinaryMatching.multiplicity G e = k s(e.1.1, e.1.2)) :
    count G = ReaderB.Ncount G.n k := by
  rw [Ncount_eq_pairCount]
  exact count_eq_pairCount G k hk

theorem count_eq_Ncount' (n : ℕ) (G : Input) (hn : G.n = n) (k : Sym2 (Fin n) → ℕ)
    (hk : ∀ (i j : Fin n) (hij : i < j),
      BinaryMatching.multiplicity G ⟨(Fin.cast hn.symm i, Fin.cast hn.symm j), hij⟩ = k s(i, j)) :
    count G = ReaderB.Ncount n k := by
  rw [Ncount_eq_pairCount]
  exact count_eq_pairCount' n G hn k hk

/-! ## Reading the records -/

theorem multiplicity_eq_of_mem (G : Input) (e : Pair G.n) (r : Record) (hr : r ∈ G.records)
    (hl : r.left = e.1.1.val) (hrt : r.right = e.1.2.val) : BinaryMatching.multiplicity G e = r.multiplicity := by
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

theorem multiplicity_eq_zero (G : Input) (e : Pair G.n)
    (h : ∀ r ∈ G.records, ¬ (r.left = e.1.1.val ∧ r.right = e.1.2.val)) : BinaryMatching.multiplicity G e = 0 := by
  unfold BinaryMatching.multiplicity
  split
  · rfl
  · next a hf =>
    have ha := List.mem_of_find?_eq_some hf
    have hpa := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
    exact absurd hpa (h a ha)

/-! ## Reader A's compact instances are frozen instances -/

/-- A reader triple `(i, j, m)` as a frozen record. -/
def toRecord (r : ℕ × ℕ × ℕ) : Record := ⟨r.1, r.2.1, r.2.2⟩

/-- The frozen `Input` with `n` vertices and exactly the records `R`. -/
def compactInput (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) : Input where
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

theorem compactInput_n (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) : (compactInput n k R h).n = n := rfl

theorem compactInput_records (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) : (compactInput n k R h).records = R.map toRecord := rfl

/-- The agreement hypothesis holds for reader A's compact instances. -/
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

/-- (B1 on reader A's compact instances.) -/
theorem count_compactInput (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ))
    (h : ReaderA.CompactPairs n k R) :
    count (compactInput n k R h) = ReaderA.pairCount n k :=
  count_eq_pairCount (compactInput n k R h) k (compactInput_multiplicity n k R h)

/-! ## The lexicographic instance built from `k` -/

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

/-- The frozen input built from `k`: records are the pairs `i < j` with `k s(i, j) > 0`, lexicographic. -/
def inputOf (n : ℕ) (k : Sym2 (Fin n) → ℕ) : Input :=
  compactInput n k (lexRecords n k) (compactPairs_lexRecords n k)

theorem inputOf_records (n : ℕ) (k : Sym2 (Fin n) → ℕ) :
    (inputOf n k).records = (lexRecords n k).map toRecord := rfl

/-- (B1, concrete form.) -/
theorem count_inputOf (n : ℕ) (k : Sym2 (Fin n) → ℕ) :
    count (inputOf n k) = ReaderA.pairCount n k :=
  count_compactInput n k _ _

theorem count_inputOf_Ncount (n : ℕ) (k : Sym2 (Fin n) → ℕ) :
    count (inputOf n k) = ReaderB.Ncount n k := by
  rw [Ncount_eq_pairCount]
  exact count_inputOf n k

end ClosureCountBridgeB

#print axioms ClosureCountBridgeB.count_eq_pairCount
#print axioms ClosureCountBridgeB.count_eq_pairCount'
#print axioms ClosureCountBridgeB.count_eq_pairCount_kOf
#print axioms ClosureCountBridgeB.Ncount_eq_pairCount
#print axioms ClosureCountBridgeB.count_eq_Ncount
#print axioms ClosureCountBridgeB.count_eq_Ncount'
#print axioms ClosureCountBridgeB.compactInput_records
#print axioms ClosureCountBridgeB.compactInput_multiplicity
#print axioms ClosureCountBridgeB.count_compactInput
#print axioms ClosureCountBridgeB.count_inputOf
#print axioms ClosureCountBridgeB.count_inputOf_Ncount
