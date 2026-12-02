import Readings.ryser
import ComparatorChallenges.RyserOddExtensions
import ComparatorChallenges.BalancedRyser

/-!
# Target O, family ryser: closure of the three blind readings against the frozen challenges

Frozen statements used here:
* `RyserOddExtensions` (`OAI.RyserOdd.eventualOddFailures_and_infinite`), called F2 below: for
  every large enough prime `p` with `p % 3 = 2` there is a threshold `d₀ ≥ 3` such that every odd
  `d ≥ d₀` gives an explicit failure of rank `p ^ d + 1`, and the set of failure ranks is infinite.
* `BalancedRyser` (`OAI.Balanced.main_result`), called F3 below: for every large enough prime `q`
  there is an intersecting, nonisolated `(q+1)`-partite hypergraph on parts `Fin (q+1)` (edges are
  tuples) with cover number `q + 1`.
* `RyserCovering` (`OAI.RyserCoveringCounterexample.exists_prime_eventually_counterexampleRank`),
  called F1, declares the same names as F2 in the same namespace, so it cannot be imported together
  with F2: it is used in `Closure2.lean`.

Method. Both frozen hypergraph statements are first turned into one neutral predicate `GoodHyp r`
(a finite vertex type, a map to `Fin r`, a finite edge set, each edge with exactly one vertex per
part, at least one edge, distinct edges meet, a cover with `r` vertices and no smaller cover), and the
balanced one into `BalHyp r` (the same plus parts of size `r` and every vertex in an edge).
Then each reader's statement is derived from `GoodHyp` or `BalHyp`.

Links (reader theorem: frozen statement used):
* A `readingRyser_covering_thm11`: F2. A `readingRyser_covering_inParticular`: F2 (its second
  conjunct, the infinite set of ranks, gives a rank at least two).
* A `readingRyser_balanced_thm11`, `readingRyser_balanced_counterexamples`,
  `readingRyser_balanced_refutes`: F3 (the matching number one is proved from intersecting).
* B `readingCovering_thm_1_1`, `readingCovering_intersecting_false`,
  `readingCovering_ryser_false`: F2. B `readingBalanced_thm_1_1`,
  `readingBalanced_counterexamples`, `readingBalanced_ryser_false`: F3. Reader B's model has parts
  as types and edges as tuples; a frozen hypergraph is moved there through the fibres of the part
  map (`Equiv.sigmaFiberEquiv`).
* C `reading_ryser_covering_thm11`, `reading_ryser_covering_in_particular`: F2.
  C `reading_ryser_balanced_thm11`, `reading_ryser_balanced_nu_one_counterexample`: F3.
* The monochromatic tree cover corollaries (A `readingRyser_covering_corollary`,
  A `readingRyser_balanced_corollary`, B `readingCovering_cor_trees`, `readingCovering_cor_connected`,
  `readingCovering_cor_components`, `readingBalanced_cor_trees`, `readingBalanced_cor_connected`,
  C `reading_ryser_covering_corollary`, `reading_ryser_balanced_corollary`) have no frozen
  statement of their own (a coverage gap of the release). They are derived here by our own proof
  of the standard transfer, from F2 (covering corollaries) and from F3 (balanced corollaries):
  the vertices of the complete graph are the edges of the hypergraph, a pair of edges is coloured by
  a part where they agree; a connected monochromatic set lies in the star of one vertex, so a cover
  by `m` such sets gives a vertex cover of size at most `m`; the colour components of one fixed edge
  give a cover by `r` components, each carrying a spanning tree.
-/

namespace TargetO.Ryser

open Finset

set_option linter.unusedSectionVars false

/-! ## The neutral intermediate predicates -/

/-- The neutral form of a counterexample of rank `r`, on given data. -/
def GoodData {V : Type} [Fintype V] (r : ℕ) (part : V → Fin r) (E : Finset (Finset V)) : Prop :=
  (∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i) ∧ E.Nonempty ∧
    (∀ e ∈ E, ∀ f ∈ E, e ≠ f → ∃ v, v ∈ e ∧ v ∈ f) ∧
    (∃ C : Finset V, (∀ e ∈ E, ∃ v ∈ C, v ∈ e) ∧ C.card = r) ∧
    (∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ C, v ∈ e) → r ≤ C.card)

def GoodHyp (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (part : V → Fin r) (E : Finset (Finset V)),
    GoodData r part E

def BalHyp (r : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (part : V → Fin r) (E : Finset (Finset V)),
    GoodData r part E ∧ (∀ i : Fin r, (Finset.univ.filter (fun v => part v = i)).card = r) ∧
      (∀ v : V, ∃ e ∈ E, v ∈ e)

theorem good_of_bal {r : ℕ} (h : BalHyp r) : GoodHyp r := by
  obtain ⟨V, i1, i2, part, E, hG, -, -⟩ := h
  exact ⟨V, i1, i2, part, E, hG⟩

theorem uniq_of_pu {V : Type} {r : ℕ} {part : V → Fin r} {E : Finset (Finset V)}
    (hpu : ∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i) {e : Finset V} (he : e ∈ E) {v w : V}
    (hv : v ∈ e) (hw : w ∈ e) (h : part v = part w) : v = w :=
  (hpu e he (part w)).unique ⟨hv, h⟩ ⟨hw, rfl⟩

/-! ## Frozen statements to the neutral predicates -/

theorem good_of_explicit {r : ℕ} (h : OAI.RyserOdd.Specification.ExplicitFailureAt r) :
    GoodHyp r := by
  obtain ⟨V, fin, dec, H, -, hne, ⟨part, hpu⟩, -, hint, ⟨C0, hC0⟩, -, hcov, -⟩ := h
  refine ⟨V, fin, dec, part, H, hpu, hne, ?_, ?_, ?_⟩
  · intro e he f hf hef
    obtain ⟨v, hv⟩ := hint e he f hf hef
    exact ⟨v, (Finset.mem_inter.1 hv).1, (Finset.mem_inter.1 hv).2⟩
  · have hmem := Nat.sInf_mem (s := OAI.RyserCoveringCounterexample.coverCardinalities H)
      ⟨_, C0, hC0, rfl⟩
    obtain ⟨C, hC, hcard⟩ := hmem
    refine ⟨C, hC, ?_⟩
    rw [hcard]; exact hcov
  · intro C hC
    have := Nat.sInf_le (s := OAI.RyserCoveringCounterexample.coverCardinalities H)
      (m := C.card) ⟨C, hC, rfl⟩
    unfold OAI.RyserCoveringCounterexample.coverNumber at hcov
    omega

/-- The edge of a tuple `e : Fin r → Fin n`, as a set of vertices `(i, e i)`. -/
def edgeOf {r n : ℕ} (e : Fin r → Fin n) : Finset (Fin r × Fin n) :=
  Finset.univ.image fun i => (i, e i)

theorem mem_edgeOf {r n : ℕ} (e : Fin r → Fin n) (v : Fin r × Fin n) :
    v ∈ edgeOf e ↔ v.2 = e v.1 := by
  unfold edgeOf
  constructor
  · intro h
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    rfl
  · intro h
    exact Finset.mem_image.2 ⟨v.1, Finset.mem_univ _, Prod.ext rfl h.symm⟩

theorem bal_of_frozen {q : ℕ} (h : OAI.Balanced.BalancedCounterexample q) : BalHyp (q + 1) := by
  obtain ⟨H, ⟨hne, hint⟩, hiso, ⟨C0, hC0, hC0c⟩, hlow⟩ := h
  have hcov : ∀ C : Finset (Fin (q + 1) × Fin (q + 1)),
      (∀ e' ∈ H.edges.image edgeOf, ∃ v ∈ C, v ∈ e') ↔ H.Covers C := by
    intro C
    constructor
    · intro hC e he
      obtain ⟨v, hvC, hv⟩ := hC (edgeOf e) (Finset.mem_image_of_mem _ he)
      rw [mem_edgeOf] at hv
      refine ⟨v.1, ?_⟩
      rw [← hv]; exact hvC
    · intro hC e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      obtain ⟨i, hi⟩ := hC e he
      exact ⟨(i, e i), hi, (mem_edgeOf _ _).2 rfl⟩
  refine ⟨Fin (q + 1) × Fin (q + 1), inferInstance, inferInstance, Prod.fst,
    H.edges.image edgeOf, ⟨?_, hne.image _, ?_, ⟨C0, (hcov C0).2 hC0, hC0c⟩,
      fun C hC => hlow C ((hcov C).1 hC)⟩, ?_, ?_⟩
  · intro e' he' i
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 he'
    refine ⟨(i, e i), ⟨(mem_edgeOf _ _).2 rfl, rfl⟩, ?_⟩
    rintro w ⟨hw, rfl⟩
    rw [mem_edgeOf] at hw
    exact Prod.ext rfl hw
  · intro e' he' f' hf' _
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 hf'
    obtain ⟨i, hi⟩ := hint e he f hf
    exact ⟨(i, e i), (mem_edgeOf _ _).2 rfl, (mem_edgeOf _ _).2 hi⟩
  · intro i
    rw [show Finset.univ.filter (fun v : Fin (q + 1) × Fin (q + 1) => v.1 = i)
        = ({i} : Finset (Fin (q + 1))) ×ˢ Finset.univ by ext ⟨a, b⟩; simp [eq_comm]]
    simp
  · intro v
    obtain ⟨e, he, hev⟩ := hiso v.1 v.2
    exact ⟨edgeOf e, Finset.mem_image_of_mem _ he, (mem_edgeOf _ _).2 hev.symm⟩

/-- From F2: every large enough prime `p ≡ 2 (mod 3)`, every odd large `d`. -/
theorem good_family_of_F2 (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    ∃ s₀ : ℕ, ∀ s : ℕ, s.Prime → s₀ ≤ s → s % 3 = 2 →
      ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∀ n : ℕ, Odd n → n₀ ≤ n → GoodHyp (s ^ n + 1) := by
  obtain ⟨⟨P0, hP⟩, -⟩ := hF
  refine ⟨P0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨d0, hd0, hd⟩ := hP s hs0 hs hmod
  exact ⟨d0, hd0, fun n hn hle => good_of_explicit (hd n hle hn)⟩

/-- From F2 (second conjunct): some rank `r ≥ 2` has a counterexample. -/
theorem good_some_of_F2 (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    ∃ r, 2 ≤ r ∧ GoodHyp r := by
  obtain ⟨r, hr, hlt⟩ := hF.2.exists_gt 1
  exact ⟨r, hlt, good_of_explicit hr⟩

theorem bal_family_of_F3 (hF : type_of% @OAI.Balanced.main_result) :
    ∃ q₀ : ℕ, ∀ q : ℕ, q.Prime → q₀ ≤ q → BalHyp (q + 1) := by
  obtain ⟨q0, h⟩ := hF
  exact ⟨q0, fun q hq hle => bal_of_frozen (h q hle hq)⟩

theorem good_some_of_F3 (hF : type_of% @OAI.Balanced.main_result) :
    ∃ r, 2 ≤ r ∧ GoodHyp r := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  obtain ⟨q, hle, hq⟩ := Nat.exists_infinite_primes (max q0 2)
  exact ⟨q + 1, by have := le_of_max_le_right hle; omega,
    good_of_bal (h q hq (le_of_max_le_left hle))⟩

/-! ## Reader A -/

theorem A_matching_one {V : Type} [Fintype V] {E : Finset (Finset V)}
    (h : ReaderA.IsIntersecting E) : ReaderA.MatchingNumberEq E 1 := by
  obtain ⟨⟨e, he⟩, hint⟩ := h
  refine ⟨⟨{e}, ⟨Finset.singleton_subset_iff.2 he, by simp⟩, by simp⟩, ?_⟩
  rintro c ⟨M, ⟨hME, hMd⟩, rfl⟩
  by_contra hc
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
  obtain ⟨v, hva, hvb⟩ := hint a (hME ha) b (hME hb) hab
  exact Finset.disjoint_left.1 (hMd ha hb hab) hva hvb

theorem A_cov_eq {V : Type} [Fintype V] {r : ℕ} {E : Finset (Finset V)}
    (hC : ∃ C : Finset V, (∀ e ∈ E, ∃ v ∈ C, v ∈ e) ∧ C.card = r)
    (hlow : ∀ C : Finset V, (∀ e ∈ E, ∃ v ∈ C, v ∈ e) → r ≤ C.card) :
    ReaderA.CoveringNumberEq E r := by
  obtain ⟨C, hC, hc⟩ := hC
  exact ⟨⟨C, hC, hc⟩, by rintro c ⟨D, hD, rfl⟩; exact hlow D hD⟩

theorem A_conclusion_of_good {q : ℕ} (h : GoodHyp (q + 1)) : ReaderA.CoveringConclusion q := by
  obtain ⟨V, _, _, part, E, hpu, hne, hint, hC, hlow⟩ := h
  exact ⟨V, inferInstance, part, E, hpu, ⟨hne, hint⟩, A_cov_eq hC hlow⟩

theorem A_not_inter_of_good {r : ℕ} (hr : 2 ≤ r) (h : GoodHyp r) :
    ¬ ReaderA.RyserConjectureIntersecting := by
  intro hR
  obtain ⟨V, _, _, part, E, hpu, hne, hint, hC, hlow⟩ := h
  have := hR r hr V part E hpu ⟨hne, hint⟩ r 1 (A_cov_eq hC hlow) (A_matching_one ⟨hne, hint⟩)
  push_cast at this
  omega

theorem A_not_ryser_of_not_inter (h : ¬ ReaderA.RyserConjectureIntersecting) :
    ¬ ReaderA.RyserConjecture := by
  intro hR
  exact h fun r hr V _ part E hpu _ t m ht hm => hR r hr V part E hpu t m ht hm

theorem closure_A_covering_thm11
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderA.readingRyser_covering_thm11 := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  have hmod' : s % 3 = 2 := hmod
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod'
  exact ⟨n0, hn0, fun n hn' hle => A_conclusion_of_good (hn n hn' hle)⟩

theorem closure_A_covering_inParticular
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderA.readingRyser_covering_inParticular := by
  obtain ⟨r, hr, h⟩ := good_some_of_F2 hF
  exact A_not_inter_of_good hr h

theorem A_balanced_of_bal {q : ℕ} (h : BalHyp (q + 1)) :
    ∃ (V : Type) (_ : Fintype V) (part : V → Fin (q + 1)) (E : Finset (Finset V)),
        ReaderA.IsRPartiteUniform (q + 1) part E ∧ ReaderA.IsIntersecting E ∧
        (∀ i : Fin (q + 1), (Finset.univ.filter (fun v => part v = i)).card = q + 1) ∧
        ReaderA.CoveringNumberEq E (q + 1) ∧ (∀ v : V, ∃ e ∈ E, v ∈ e) ∧
        ReaderA.MatchingNumberEq E 1 ∧
        ¬ (((q + 1 : ℕ) : ℤ) ≤ (((q + 1 : ℕ) : ℤ) - 1) * ((1 : ℕ) : ℤ)) := by
  obtain ⟨V, _, _, part, E, ⟨hpu, hne, hint, hC, hlow⟩, hparts, hiso⟩ := h
  refine ⟨V, inferInstance, part, E, hpu, ⟨hne, hint⟩, hparts, A_cov_eq hC hlow, hiso,
    A_matching_one ⟨hne, hint⟩, ?_⟩
  push_cast
  omega

theorem closure_A_balanced_thm11 (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderA.readingRyser_balanced_thm11 := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨V, i, part, E, h1, h2, h3, h4, h5, -⟩ := A_balanced_of_bal (h q hq hle)
  exact ⟨V, i, part, E, h1, h2, h3, h4, h5⟩

theorem closure_A_balanced_counterexamples (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderA.readingRyser_balanced_counterexamples := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  exact ⟨q0, fun q hq hle => A_balanced_of_bal (h q hq hle)⟩

theorem closure_A_balanced_refutes (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderA.readingRyser_balanced_refutes := by
  obtain ⟨r, hr, h⟩ := good_some_of_F3 hF
  have h' := A_not_inter_of_good hr h
  exact ⟨A_not_ryser_of_not_inter h', h'⟩

/-! ## Reader B -/

section B

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ} (part : V → Fin r)

/-- Reader B's hypergraph of a neutral one: the part `i` is the fibre of `part` over `i`, and the
edges are the tuples whose entries all lie in one edge. -/
def toB (E : Finset (Finset V)) : ReaderB.PartiteHypergraph r where
  V i := {v : V // part v = i}
  fin _ := inferInstance
  E := {t | ∃ e ∈ E, ∀ i, (t i).1 ∈ e}

variable {part}

/-- The tuple of an edge. -/
noncomputable def tup {E : Finset (Finset V)}
    (hpu : ∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i) (e : Finset V) (he : e ∈ E) :
    (i : Fin r) → (toB part E).V i :=
  fun i => ⟨Classical.choose (hpu e he i).exists, (Classical.choose_spec (hpu e he i).exists).2⟩

theorem tup_mem {E : Finset (Finset V)}
    (hpu : ∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i) (e : Finset V) (he : e ∈ E) (i : Fin r) :
    (tup hpu e he i).1 ∈ e :=
  (Classical.choose_spec (hpu e he i).exists).1

theorem tup_E {E : Finset (Finset V)}
    (hpu : ∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i) (e : Finset V) (he : e ∈ E) :
    tup hpu e he ∈ (toB part E).E :=
  ⟨e, he, tup_mem hpu e he⟩

/-- The fibre equivalence between reader B's vertices and `V`. -/
def sig (part : V → Fin r) (E : Finset (Finset V)) : (Σ i, (toB part E).V i) ≃ V :=
  Equiv.sigmaFiberEquiv part

theorem sig_apply (E : Finset (Finset V)) (i : Fin r) (x : (toB part E).V i) :
    sig part E ⟨i, x⟩ = x.1 := rfl

theorem B_cover_iff {E : Finset (Finset V)} (hpu : ∀ e ∈ E, ∀ i, ∃! v, v ∈ e ∧ part v = i)
    (C : Finset (Σ i, (toB part E).V i)) :
    (toB part E).IsCover C ↔ ∀ e ∈ E, ∃ v ∈ C.map (sig part E).toEmbedding, v ∈ e := by
  constructor
  · intro hC e he
    obtain ⟨i, hi⟩ := hC _ (tup_E hpu e he)
    exact ⟨_, Finset.mem_map_of_mem _ hi, tup_mem hpu e he i⟩
  · rintro hC t ⟨e, he, ht⟩
    obtain ⟨v, hvC, hv⟩ := hC e he
    refine ⟨part v, ?_⟩
    have hv' : (t (part v)).1 = v := uniq_of_pu hpu he (ht _) hv (t (part v)).2
    rw [Finset.mem_map_equiv] at hvC
    have : (sig part E).symm v = ⟨part v, t (part v)⟩ := by
      rw [Equiv.symm_apply_eq, sig_apply, hv']
    rwa [this] at hvC

theorem B_data {E : Finset (Finset V)} (hG : GoodData r part E) :
    (toB part E).Intersecting ∧ (toB part E).IsCoveringNumber r ∧
      (toB part E).IsMatchingNumber 1 := by
  obtain ⟨hpu, hne, hint, ⟨C0, hC0, hC0c⟩, hlow⟩ := hG
  have hI : (toB part E).Intersecting := by
    refine ⟨?_, ?_⟩
    · obtain ⟨e, he⟩ := hne
      exact ⟨_, tup_E hpu e he⟩
    · rintro t ⟨e, he, ht⟩ t' ⟨e', he', ht'⟩ htt
      by_cases hee : e = e'
      · subst hee
        exact absurd (funext fun i => Subtype.ext
          (uniq_of_pu hpu he (ht i) (ht' i) ((t i).2.trans (t' i).2.symm))) htt
      · obtain ⟨v, hv, hv'⟩ := hint e he e' he' hee
        refine ⟨part v, Subtype.ext ?_⟩
        rw [uniq_of_pu hpu he (ht _) hv (t (part v)).2,
          uniq_of_pu hpu he' (ht' _) hv' (t' (part v)).2]
  refine ⟨hI, ⟨⟨C0.map (sig part E).symm.toEmbedding, ?_, by simp [hC0c]⟩, ?_⟩, ?_⟩
  · rw [B_cover_iff hpu]
    simpa [Finset.map_map] using hC0
  · intro C hC
    have := hlow _ ((B_cover_iff hpu C).1 hC)
    simpa using this
  · obtain ⟨e, he⟩ := hne
    refine ⟨⟨{tup hpu e he}, ⟨by simpa using tup_E hpu e he, by simp⟩, by simp⟩, ?_⟩
    intro M ⟨hME, hMd⟩
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨i, hi⟩ := hI.2 a (hME a ha) b (hME b hb) hab
    exact hMd a ha b hb hab i hi

end B

theorem B_of_good {r : ℕ} (hG : GoodHyp r) :
    ∃ H : ReaderB.PartiteHypergraph r, H.Intersecting ∧ H.IsCoveringNumber r ∧
      H.IsMatchingNumber 1 := by
  obtain ⟨V, _, _, part, E, hG⟩ := hG
  exact ⟨toB part E, B_data hG⟩

theorem B_of_bal {r : ℕ} (hB : BalHyp r) :
    ∃ H : ReaderB.PartiteHypergraph r, H.Intersecting ∧ (∀ i, Fintype.card (H.V i) = r) ∧
      (∀ i (v : H.V i), ∃ e ∈ H.E, e i = v) ∧ H.IsCoveringNumber r ∧ H.IsMatchingNumber 1 := by
  obtain ⟨V, _, _, part, E, hG, hparts, hiso⟩ := hB
  obtain ⟨hI, hC, hM⟩ := B_data hG
  refine ⟨toB part E, hI, ?_, ?_, hC, hM⟩
  · intro i
    show Fintype.card {v : V // part v = i} = r
    rw [Fintype.card_subtype]
    exact hparts i
  · intro i v
    obtain ⟨e, he, hv⟩ := hiso v.1
    refine ⟨tup hG.1 e he, tup_E hG.1 e he, Subtype.ext ?_⟩
    exact uniq_of_pu hG.1 he (tup_mem hG.1 e he i) hv ((tup hG.1 e he i).2.trans v.2.symm)

theorem B_not_inter_of_good {r : ℕ} (hr : 2 ≤ r) (hG : GoodHyp r) :
    ¬ ReaderB.RyserIntersectingConjecture := by
  intro hR
  obtain ⟨H, hI, hC, hM⟩ := B_of_good hG
  have := hR r hr H hI r 1 hC hM
  push_cast at this
  omega

theorem B_not_ryser_of_not_inter (h : ¬ ReaderB.RyserIntersectingConjecture) :
    ¬ ReaderB.RyserConjecture :=
  fun hR => h fun r hr H _ t m ht hm => hR r hr H t m ht hm

theorem closure_B_covering_thm_1_1
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_thm_1_1 := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  refine ⟨n0, hn0, fun n hn' hle => ?_⟩
  obtain ⟨H, hI, hC, -⟩ := B_of_good (hn n hn' hle)
  exact ⟨H, hI, hC⟩

theorem closure_B_covering_intersecting_false
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_intersecting_false := by
  obtain ⟨r, hr, h⟩ := good_some_of_F2 hF
  exact B_not_inter_of_good hr h

theorem closure_B_covering_ryser_false
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_ryser_false :=
  B_not_ryser_of_not_inter (closure_B_covering_intersecting_false hF)

theorem closure_B_balanced_thm_1_1 (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderB.readingBalanced_thm_1_1 := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨H, hI, hcard, hiso, hC, -⟩ := B_of_bal (h q hq hle)
  exact ⟨H, hI, hcard, hC, hiso⟩

theorem closure_B_balanced_counterexamples (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderB.readingBalanced_counterexamples := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨H, hI, hcard, hiso, hC, hM⟩ := B_of_bal (h q hq hle)
  exact ⟨H, hI, hcard, hiso, hM, hC, by push_cast; omega⟩

theorem closure_B_balanced_ryser_false (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderB.readingBalanced_ryser_false := by
  obtain ⟨r, hr, h⟩ := good_some_of_F3 hF
  exact B_not_inter_of_good hr h


/-! ## Reader C -/

section C

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

/-- Reader C's parts of a neutral hypergraph: the fibres of `part`. -/
def partsC (part : V → Fin r) : Fin r → Finset V := fun i => Finset.univ.filter (fun v => part v = i)

theorem partsC_biUnion (part : V → Fin r) : Finset.univ.biUnion (partsC part) = Finset.univ := by
  ext v
  simp [partsC]

theorem C_matching_one {E : Finset (Finset V)} (h : ReaderC.IsIntersecting E) :
    ReaderC.HasMatchingNumber E 1 := by
  obtain ⟨⟨e, he⟩, hint⟩ := h
  refine ⟨⟨{e}, by simpa using he, fun a ha b hb hab => ?_, by simp⟩, ?_⟩
  · simp only [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hab
  · intro M hM hMd
    rw [Finset.mem_powerset] at hM
    by_contra hc
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (not_le.1 hc)
    obtain ⟨v, hv⟩ := hint a (hM ha) b (hM hb) hab
    rw [Finset.mem_inter] at hv
    exact Finset.disjoint_left.1 (hMd a ha b hb hab) hv.1 hv.2

theorem C_data {part : V → Fin r} {E : Finset (Finset V)} (hG : GoodData r part E) :
    ReaderC.IsRPartite r (partsC part) E ∧ ReaderC.IsIntersecting E ∧
      ReaderC.HasCoveringNumber (Finset.univ.biUnion (partsC part)) E r ∧
      ReaderC.HasMatchingNumber E 1 := by
  obtain ⟨hpu, hne, hint, ⟨C0, hC0, hC0c⟩, hlow⟩ := hG
  have hcov : ∀ C : Finset V, ReaderC.IsVertexCover E C ↔ ∀ e ∈ E, ∃ v ∈ C, v ∈ e := by
    intro C
    constructor
    · intro h e he
      obtain ⟨v, hv⟩ := h e he
      rw [Finset.mem_inter] at hv
      exact ⟨v, hv.2, hv.1⟩
    · intro h e he
      obtain ⟨v, hvC, hv⟩ := h e he
      exact ⟨v, Finset.mem_inter.2 ⟨hv, hvC⟩⟩
  have hI : ReaderC.IsIntersecting E := by
    refine ⟨hne, fun e he f hf hef => ?_⟩
    obtain ⟨v, hv, hv'⟩ := hint e he f hf hef
    exact ⟨v, Finset.mem_inter.2 ⟨hv, hv'⟩⟩
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hI, ?_, C_matching_one hI⟩
  · intro i j hij
    rw [Finset.disjoint_left]
    intro v hvi hvj
    simp only [partsC, Finset.mem_filter] at hvi hvj
    exact hij (hvi.2.symm.trans hvj.2)
  · intro e he i
    rw [Finset.card_eq_one]
    obtain ⟨a, ⟨ha, hai⟩, huniq⟩ := hpu e he i
    refine ⟨a, ?_⟩
    ext w
    simp only [partsC, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    constructor
    · intro hw; exact huniq w hw
    · rintro rfl; exact ⟨ha, hai⟩
  · intro e _
    rw [partsC_biUnion]
    exact Finset.subset_univ _
  · intro e he
    have himg : e.image part = Finset.univ := by
      ext i
      simp only [Finset.mem_image, Finset.mem_univ, iff_true]
      obtain ⟨a, ⟨ha, hai⟩, -⟩ := hpu e he i
      exact ⟨a, ha, hai⟩
    rw [← Finset.card_image_of_injOn (f := part), himg, Finset.card_univ, Fintype.card_fin]
    intro v hv w hw h
    exact uniq_of_pu hpu he hv hw h
  · rw [partsC_biUnion]
    refine ⟨⟨C0, Finset.mem_powerset.2 (Finset.subset_univ _), (hcov C0).2 hC0, hC0c⟩, ?_⟩
    intro C _ hC
    exact hlow C ((hcov C).1 hC)

end C

theorem C_not_inter_of_good {r : ℕ} (hr : 2 ≤ r) (hG : GoodHyp r) :
    ¬ ReaderC.RyserIntersectingConjecture := by
  intro hR
  obtain ⟨V, _, _, part, E, hG⟩ := hG
  obtain ⟨hP, hI, hC, hM⟩ := C_data hG
  have := hR V r hr (partsC part) E r 1 hP hI hC hM
  omega

theorem C_not_ryser_of_good {r : ℕ} (hr : 2 ≤ r) (hG : GoodHyp r) :
    ¬ ReaderC.RyserConjecture := by
  intro hR
  obtain ⟨V, _, _, part, E, hG⟩ := hG
  obtain ⟨hP, -, hC, hM⟩ := C_data hG
  have := hR V r hr (partsC part) E r 1 hP hC hM
  omega

theorem closure_C_covering_thm11
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderC.reading_ryser_covering_thm11 := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  refine ⟨n0, hn0, fun n hn' hle => ?_⟩
  obtain ⟨V, _, _, part, E, hG⟩ := hn n hn' hle
  obtain ⟨hP, hI, hC, -⟩ := C_data hG
  exact ⟨V, inferInstance, partsC part, E, hP, hI, hC⟩

theorem closure_C_covering_in_particular
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderC.reading_ryser_covering_in_particular := by
  obtain ⟨r, hr, h⟩ := good_some_of_F2 hF
  exact C_not_inter_of_good hr h

theorem closure_C_balanced_thm11 (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderC.reading_ryser_balanced_thm11 := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨V, _, _, part, E, hG, hparts, hiso⟩ := h q hq hle
  obtain ⟨hP, hI, hC, -⟩ := C_data hG
  exact ⟨V, inferInstance, partsC part, E, hP, hI, hparts, hC, fun v _ => hiso v⟩

theorem closure_C_balanced_nu_one_counterexample (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderC.reading_ryser_balanced_nu_one_counterexample := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨⟨q0, fun q hq hle => ?_⟩, ?_⟩
  · obtain ⟨V, _, _, part, E, hG, -, -⟩ := h q hq hle
    obtain ⟨hP, -, hC, hM⟩ := C_data hG
    exact ⟨V, inferInstance, partsC part, E, hP, hM, hC⟩
  · obtain ⟨r, hr, hG⟩ := good_some_of_F3 hF
    exact C_not_ryser_of_good hr hG

/-! ## Tree covers, by our own proof (no frozen statement covers them)

The standard transfer: the vertices of the complete graph are the edges of the hypergraph, and the
pair `{e, f}` gets a colour `i` with `e` and `f` sharing their vertex in part `i`. A connected
monochromatic set of colour `i` lies in the star of one vertex of part `i`, so `m` connected
monochromatic sets covering everything give a vertex cover of size at most `m`. Conversely the
components of one fixed edge in each colour cover everything. -/

/-- The neutral "key" form of a counterexample: edges `W`, the vertex `key w i` of edge `w` in part
`i`, intersecting (any two edges share a part value), no cover by fewer than `r` pairs. -/
def KeyHyp (r : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (K : Type) (key : W → Fin r → K), Nonempty W ∧
    (∀ e f, ∃ i, key e i = key f i) ∧
    ∀ C : Finset (Fin r × K), (∀ w, ∃ i, (i, key w i) ∈ C) → r ≤ C.card

theorem key_of_good {r : ℕ} (hG : GoodHyp r) : KeyHyp r := by
  classical
  obtain ⟨V, _, _, part, E, hpu, hne, hint, ⟨C0, hC0, -⟩, hlow⟩ := hG
  let key : {e // e ∈ E} → Fin r → V := fun e i => Classical.choose (hpu e.1 e.2 i).exists
  have hkey : ∀ e i, key e i ∈ e.1 ∧ part (key e i) = i := fun e i =>
    Classical.choose_spec (hpu e.1 e.2 i).exists
  refine ⟨{e // e ∈ E}, inferInstance, V, key, ⟨⟨_, hne.choose_spec⟩⟩, ?_, ?_⟩
  · intro e f
    by_cases hef : e = f
    · subst hef
      obtain ⟨v, -, hv⟩ := hC0 e.1 e.2
      exact ⟨part v, rfl⟩
    · obtain ⟨v, hv, hv'⟩ := hint e.1 e.2 f.1 f.2 (fun h => hef (Subtype.ext h))
      refine ⟨part v, ?_⟩
      rw [uniq_of_pu hpu e.2 (hkey e _).1 hv (hkey e _).2,
        uniq_of_pu hpu f.2 (hkey f _).1 hv' (hkey f _).2]
  · intro C hC
    refine le_trans (hlow (C.image Prod.snd) ?_) Finset.card_image_le
    intro e he
    obtain ⟨i, hi⟩ := hC ⟨e, he⟩
    exact ⟨_, Finset.mem_image_of_mem _ hi, (hkey ⟨e, he⟩ i).1⟩

theorem const_of_connected {W K : Type} {S : Set W} {T : SimpleGraph S} (hT : T.Connected)
    (key : W → K) (h : ∀ x y, T.Adj x y → key x.1 = key y.1) : ∃ x, ∀ w ∈ S, key w = x := by
  obtain ⟨a⟩ := hT.nonempty
  refine ⟨key a.1, fun w hw => ?_⟩
  have hr := hT.preconnected a ⟨w, hw⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have : ∀ b, Relation.ReflTransGen T.Adj a b → key b.1 = key a.1 := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hcd ih => exact (h _ _ hcd).symm.trans ih
  exact this _ hr

section KeyColouring

variable {W K : Type} {r : ℕ} [Nonempty (Fin r)]

/-- The colour of a pair: a part on which the two edges agree (chosen symmetrically). -/
noncomputable def keyCol (key : W → Fin r → K) : Sym2 W → Fin r :=
  Sym2.lift ⟨fun e f => Classical.epsilon (fun i => key e i = key f i), fun _ _ =>
    congrArg Classical.epsilon (funext fun _ => propext eq_comm)⟩

theorem keyCol_spec (key : W → Fin r → K) (hint : ∀ e f, ∃ i, key e i = key f i) (e f : W) :
    key e (keyCol key s(e, f)) = key f (keyCol key s(e, f)) := by
  simp only [keyCol, Sym2.lift_mk]
  exact Classical.epsilon_spec (hint e f)

end KeyColouring

theorem A_trees_of_key {r : ℕ} (h : KeyHyp r) :
    ∃ (W : Type) (_ : Fintype W) (c : Sym2 W → Fin r),
      ReaderA.MinCoverEq (ReaderA.IsMonoTree c) r ∧ ReaderA.MinCoverEq (ReaderA.IsMonoConnected c) r ∧
      ReaderA.MinCoverEq (ReaderA.IsMonoComponent c) r := by
  obtain ⟨W, _, K, key, ⟨e0⟩, hint, hlow⟩ := h
  have : Nonempty (Fin r) := ⟨(hint e0 e0).choose⟩
  set c : Sym2 W → Fin r := keyCol key with hcdef
  have hc : ∀ e f, key e (c s(e, f)) = key f (c s(e, f)) := keyCol_spec key hint
  have hadj : ∀ i (x y : W), (ReaderA.colorGraph c i).Adj x y → key x i = key y i := by
    intro i x y h
    have h' := (SimpleGraph.fromRel_adj _ _ _).1 h
    rcases h'.2 with h'' | h''
    · rw [← h'']; exact hc x y
    · rw [← h'']; exact (hc y x).symm
  have lowC : ∀ m (F : Fin m → Set W), (∀ j, ReaderA.IsMonoConnected c (F j)) →
      (⋃ j, F j) = Set.univ → r ≤ m := by
    intro m F hP hU
    classical
    have : ∀ j, ∃ i x, ∀ w ∈ F j, key w i = x := by
      intro j
      obtain ⟨i, T, hTle, hT⟩ := hP j
      obtain ⟨x, hx⟩ := const_of_connected hT (fun w => key w i)
        (fun a b hab => hadj i _ _ (hTle hab))
      exact ⟨i, x, hx⟩
    choose i x hx using this
    refine le_trans (hlow (Finset.univ.image fun j => (i j, x j)) ?_)
      (le_trans Finset.card_image_le (by simp))
    intro w
    have hw : w ∈ ⋃ j, F j := hU ▸ Set.mem_univ w
    obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hw
    exact ⟨i j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [hx j w hj]⟩⟩
  let F : Fin r → Set W := fun j => ((ReaderA.colorGraph c j).connectedComponentMk e0).supp
  have hU : (⋃ j, F j) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨c s(e0, w), ?_⟩
    show w ∈ ((ReaderA.colorGraph c (c s(e0, w))).connectedComponentMk e0).supp
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    by_cases hew : e0 = w
    · subst hew; rfl
    · exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hew, Or.inl rfl⟩)).symm
  have hconnF : ∀ j, ReaderA.IsMonoConnected c (F j) := fun j =>
    ⟨j, _, le_refl _, (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).prop⟩
  refine ⟨W, inferInstance, c, ⟨⟨F, fun j => ?_, hU⟩, ?_⟩, ⟨⟨F, hconnF, hU⟩, ?_⟩,
    ⟨⟨F, fun j => ⟨j, _, rfl⟩, hU⟩, ?_⟩⟩
  · obtain ⟨i, T, hTle, hT⟩ := hconnF j
    obtain ⟨T', hT', htree⟩ := hT.exists_isTree_le
    exact ⟨i, T', hT'.trans hTle, htree⟩
  · rintro m ⟨G, hG, hU'⟩
    exact lowC m G (fun j => by
      obtain ⟨i, T, hTle, hT⟩ := hG j
      exact ⟨i, T, hTle, hT.connected⟩) hU'
  · rintro m ⟨G, hG, hU'⟩
    exact lowC m G hG hU'
  · rintro m ⟨G, hG, hU'⟩
    exact lowC m G (fun j => by
      obtain ⟨i, C, hC⟩ := hG j
      rw [hC]
      exact ⟨i, _, le_refl _, (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp C).prop⟩)
      hU'

theorem closure_A_covering_corollary
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderA.readingRyser_covering_corollary := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  have hmod' : s % 3 = 2 := hmod
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod'
  exact ⟨n0, hn0, fun n hn' hle =>
    ⟨A_conclusion_of_good (hn n hn' hle), A_trees_of_key (key_of_good (hn n hn' hle))⟩⟩

theorem closure_A_balanced_corollary (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderA.readingRyser_balanced_corollary := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨W, i, c, h1, h2, -⟩ := A_trees_of_key (key_of_good (good_of_bal (h q hq hle)))
  exact ⟨W, i, c, h1, h2⟩

theorem const_of_connected_sub {W K : Type} {p : W → Prop} {T : SimpleGraph (Subtype p)}
    (hT : T.Connected) (key : W → K) (h : ∀ x y, T.Adj x y → key x.1 = key y.1) :
    ∃ x, ∀ w, p w → key w = x := by
  obtain ⟨a⟩ := hT.nonempty
  refine ⟨key a.1, fun w hw => ?_⟩
  have hr := hT.preconnected a ⟨w, hw⟩
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  have : ∀ b, Relation.ReflTransGen T.Adj a b → key b.1 = key a.1 := by
    intro b hb
    induction hb with
    | refl => rfl
    | tail _ hcd ih => exact (h _ _ hcd).symm.trans ih
  exact this _ hr

theorem reach_const {W K : Type} {G : SimpleGraph W} (key : W → K)
    (h : ∀ a b, G.Adj a b → key a = key b) {x y : W} (hr : G.Reachable x y) : key x = key y := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => rfl
  | tail _ hcd ih => exact ih.trans (h _ _ hcd)

theorem conn_induce_reach {W : Type} (G : SimpleGraph W) (e0 : W) :
    (G.induce {y | G.Reachable e0 y}).Connected := by
  have : {y | G.Reachable e0 y} = (G.connectedComponentMk e0).supp := by
    ext y
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  rw [this]
  exact (SimpleGraph.ConnectedComponent.maximal_connected_induce_supp _).prop

theorem low_of_const {W K : Type} {r : ℕ} (key : W → Fin r → K)
    (hlow : ∀ C : Finset (Fin r × K), (∀ w, ∃ i, (i, key w i) ∈ C) → r ≤ C.card)
    {ι : Type} [Fintype ι] (F : ι → Set W) (hconst : ∀ j, ∃ i x, ∀ w ∈ F j, key w i = x)
    (hU : ∀ w, ∃ j, w ∈ F j) : r ≤ Fintype.card ι := by
  classical
  choose i x hx using hconst
  refine le_trans (hlow (Finset.univ.image fun j => (i j, x j)) ?_)
    (le_trans Finset.card_image_le (by simp))
  intro w
  obtain ⟨j, hj⟩ := hU w
  exact ⟨i j, Finset.mem_image.2 ⟨j, Finset.mem_univ _, by rw [hx j w hj]⟩⟩

theorem B_trees_of_key {r : ℕ} (h : KeyHyp r) :
    ∃ (V : Type) (_ : Fintype V) (c : ReaderB.Coloring V r),
      ReaderB.IsMinCover (ReaderB.IsMonoTree c) r ∧
      ReaderB.IsMinCover (ReaderB.IsMonoConnected c) r ∧
      ReaderB.IsMinCover (ReaderB.IsMonoComponent c) r := by
  classical
  obtain ⟨W, _, K, key, ⟨e0⟩, hint, hlow⟩ := h
  have : Nonempty (Fin r) := ⟨(hint e0 e0).choose⟩
  set c : Sym2 W → Fin r := keyCol key with hcdef
  have hc : ∀ e f, key e (c s(e, f)) = key f (c s(e, f)) := keyCol_spec key hint
  have hcol : ∀ i (x y : W), c s(x, y) = i → key x i = key y i := fun i x y h => h ▸ hc x y
  have hgraph : ∀ i a b, (ReaderB.colourGraph c i).Adj a b → key a i = key b i :=
    fun i a b h => hcol i a b h.2
  have cT : ∀ S, ReaderB.IsMonoConnected c S → ∃ i x, ∀ w ∈ S, key w i = x := by
    rintro S ⟨i, G, hG, hcolG⟩
    obtain ⟨x, hx⟩ := const_of_connected_sub hG (fun w => key w i)
      (fun a b hab => hcol i _ _ (hcolG a b hab))
    exact ⟨i, x, hx⟩
  have cC : ∀ S, ReaderB.IsMonoComponent c S → ∃ i x, ∀ w ∈ S, key w i = x := by
    rintro S ⟨i, x, rfl⟩
    exact ⟨i, key x i, fun w hw => (reach_const (fun w => key w i) (hgraph i) hw).symm⟩
  have low : ∀ (P : Set W → Prop), (∀ S, P S → ∃ i x, ∀ w ∈ S, key w i = x) →
      ∀ F : Finset (Set W), (∀ S ∈ F, P S) → (∀ v, ∃ S ∈ F, v ∈ S) → r ≤ F.card := by
    intro P hP F hF hcov
    have := low_of_const key hlow (fun S : F => (S : Set W)) (fun S => hP S (hF S S.2))
      (fun w => by obtain ⟨S, hS, hw⟩ := hcov w; exact ⟨⟨S, hS⟩, hw⟩)
    simpa using this
  let U : Fin r → Set W := fun j => {y | (ReaderB.colourGraph c j).Reachable e0 y}
  let F : Finset (Set W) := Finset.univ.image U
  have hcovU : ∀ v, ∃ S ∈ F, v ∈ S := by
    intro v
    refine ⟨U (c s(e0, v)), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    by_cases hev : e0 = v
    · subst hev; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hev, rfl⟩
  have hconnU : ∀ j, ReaderB.IsMonoConnected c (U j) := fun j =>
    ⟨j, (ReaderB.colourGraph c j).induce (U j), conn_induce_reach _ _, fun x y hxy => hxy.2⟩
  have hcard : F.card ≤ r := Finset.card_image_le.trans (by simp)
  have mk : ∀ P : Set W → Prop, (∀ j, P (U j)) → (∀ S, P S → ∃ i x, ∀ w ∈ S, key w i = x) →
      ReaderB.IsMinCover P r := by
    intro P hPU hP
    have hFP : ∀ S ∈ F, P S := by
      intro S hS
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hS
      exact hPU j
    exact ⟨⟨F, hFP, hcovU, le_antisymm hcard (low P hP F hFP hcovU)⟩, low P hP⟩
  refine ⟨W, inferInstance, c, mk _ (fun j => ?_) (fun S hS => cT S ?_), mk _ hconnU cT,
    mk _ (fun j => ⟨j, e0, rfl⟩) cC⟩
  · obtain ⟨i, G, hG, hcolG⟩ := hconnU j
    obtain ⟨T, hT, htree⟩ := hG.exists_isTree_le
    exact ⟨i, T, htree, fun x y hxy => hcolG x y (hT hxy)⟩
  · obtain ⟨i, G, hG, hcolG⟩ := hS
    exact ⟨i, G, hG.connected, hcolG⟩

theorem closure_B_covering_cor_trees
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_cor_trees := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  refine ⟨n0, hn0, fun n hn' hle => ?_⟩
  obtain ⟨V, i, c, h1, -, -⟩ := B_trees_of_key (key_of_good (hn n hn' hle))
  exact ⟨V, i, c, h1⟩

theorem closure_B_covering_cor_connected
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_cor_connected := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  refine ⟨n0, hn0, fun n hn' hle => ?_⟩
  obtain ⟨V, i, c, -, h2, -⟩ := B_trees_of_key (key_of_good (hn n hn' hle))
  exact ⟨V, i, c, h2⟩

theorem closure_B_covering_cor_components
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderB.readingCovering_cor_components := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  refine ⟨n0, hn0, fun n hn' hle => ?_⟩
  obtain ⟨V, i, c, -, -, h3⟩ := B_trees_of_key (key_of_good (hn n hn' hle))
  exact ⟨V, i, c, h3⟩

theorem closure_B_balanced_cor_trees (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderB.readingBalanced_cor_trees := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨V, i, c, h1, -, -⟩ := B_trees_of_key (key_of_good (good_of_bal (h q hq hle)))
  exact ⟨V, i, c, h1⟩

theorem closure_B_balanced_cor_connected (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderB.readingBalanced_cor_connected := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨V, i, c, -, h2, -⟩ := B_trees_of_key (key_of_good (good_of_bal (h q hq hle)))
  exact ⟨V, i, c, h2⟩

theorem C_trees_of_key {r : ℕ} (h : KeyHyp r) :
    ∃ (V : Type) (_ : Fintype V) (c : ReaderC.Colouring V r),
      ReaderC.MinCoverIs (ReaderC.MonoTreeP c) r ∧
      ReaderC.MinCoverIs (ReaderC.MonoConnP c) r ∧
      ReaderC.MinCoverIs (ReaderC.MonoComponentP c) r := by
  classical
  obtain ⟨W, _, K, key, ⟨e0⟩, hint, hlow⟩ := h
  have : Nonempty (Fin r) := ⟨(hint e0 e0).choose⟩
  set c : Sym2 W → Fin r := keyCol key with hcdef
  have hc : ∀ e f, key e (c s(e, f)) = key f (c s(e, f)) := keyCol_spec key hint
  have hcol : ∀ i (x y : W), c s(x, y) = i → key x i = key y i := fun i x y h => h ▸ hc x y
  have hgraph : ∀ i a b, (ReaderC.monoGraph c i).Adj a b → key a i = key b i :=
    fun i a b h => hcol i a b h.2
  have cT : ∀ (S : Finset W) i, ReaderC.MonoConnP c S i → ∃ x, ∀ w ∈ (S : Set W), key w i = x := by
    rintro S i ⟨G, hG, hcolG⟩
    obtain ⟨x, hx⟩ := const_of_connected_sub hG (fun w => key w i)
      (fun a b hab => hcol i _ _ (hcolG a b hab))
    exact ⟨x, fun w hw => hx w hw⟩
  have cC : ∀ (S : Finset W) i, ReaderC.MonoComponentP c S i →
      ∃ x, ∀ w ∈ (S : Set W), key w i = x := by
    rintro S i ⟨v, hv⟩
    exact ⟨key v i, fun w hw => (reach_const (fun w => key w i) (hgraph i)
      ((hv w).1 hw)).symm⟩
  have low : ∀ (P : Finset W → Fin r → Prop),
      (∀ S i, P S i → ∃ x, ∀ w ∈ (S : Set W), key w i = x) →
      ∀ m, ReaderC.IsCoverBy P m → r ≤ m := by
    rintro P hP m ⟨S, col, hS, hcov⟩
    have := low_of_const key hlow (fun k : Fin m => (S k : Set W))
      (fun k => ⟨col k, hP _ _ (hS k)⟩) hcov
    simpa using this
  let U : Fin r → Finset W :=
    fun j => Finset.univ.filter fun y => (ReaderC.monoGraph c j).Reachable e0 y
  have hUset : ∀ j, (U j : Set W) = {y | (ReaderC.monoGraph c j).Reachable e0 y} := by
    intro j; ext y; simp [U]
  have hcovU : ∀ v, ∃ k, v ∈ U k := by
    intro v
    refine ⟨c s(e0, v), ?_⟩
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hev : e0 = v
    · subst hev; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ⟨hev, rfl⟩
  have hconnU : ∀ j, ReaderC.MonoConnP c (U j) j := by
    intro j
    have hconn := conn_induce_reach (ReaderC.monoGraph c j) e0
    rw [← hUset j] at hconn
    exact ⟨_, hconn, fun x y hxy => hxy.2⟩
  have mk : ∀ P : Finset W → Fin r → Prop, (∀ j, P (U j) j) →
      (∀ S i, P S i → ∃ x, ∀ w ∈ (S : Set W), key w i = x) → ReaderC.MinCoverIs P r :=
    fun P hPU hP => ⟨⟨U, id, hPU, hcovU⟩, low P hP⟩
  refine ⟨W, inferInstance, c, mk _ (fun j => ?_) (fun S i hS => cT S i ?_), mk _ hconnU cT,
    mk _ (fun j => ⟨e0, fun w => by simp [U]⟩) cC⟩
  · obtain ⟨G, hG, hcolG⟩ := hconnU j
    obtain ⟨T, hT, htree⟩ := hG.exists_isTree_le
    exact ⟨T, htree, fun x y hxy => hcolG x y (hT hxy)⟩
  · obtain ⟨G, hG, hcolG⟩ := hS
    exact ⟨G, hG.connected, hcolG⟩

theorem closure_C_covering_corollary
    (hF : type_of% @OAI.RyserOdd.eventualOddFailures_and_infinite) :
    type_of% @ReaderC.reading_ryser_covering_corollary := by
  obtain ⟨s0, h⟩ := good_family_of_F2 hF
  refine ⟨s0, fun s hs hs0 hmod => ?_⟩
  obtain ⟨n0, hn0, hn⟩ := h s hs hs0 hmod
  exact ⟨n0, hn0, fun n hn' hle => C_trees_of_key (key_of_good (hn n hn' hle))⟩

theorem closure_C_balanced_corollary (hF : type_of% @OAI.Balanced.main_result) :
    type_of% @ReaderC.reading_ryser_balanced_corollary := by
  obtain ⟨q0, h⟩ := bal_family_of_F3 hF
  refine ⟨q0, fun q hq hle => ?_⟩
  obtain ⟨V, i, c, h1, h2, -⟩ := C_trees_of_key (key_of_good (good_of_bal (h q hq hle)))
  exact ⟨V, i, c, h1, h2⟩

end TargetO.Ryser

#print axioms TargetO.Ryser.closure_A_covering_thm11
#print axioms TargetO.Ryser.closure_A_covering_inParticular
#print axioms TargetO.Ryser.closure_A_balanced_thm11
#print axioms TargetO.Ryser.closure_A_balanced_counterexamples
#print axioms TargetO.Ryser.closure_A_balanced_refutes
#print axioms TargetO.Ryser.closure_B_covering_thm_1_1
#print axioms TargetO.Ryser.closure_B_covering_intersecting_false
#print axioms TargetO.Ryser.closure_B_covering_ryser_false
#print axioms TargetO.Ryser.closure_B_balanced_thm_1_1
#print axioms TargetO.Ryser.closure_B_balanced_counterexamples
#print axioms TargetO.Ryser.closure_B_balanced_ryser_false
#print axioms TargetO.Ryser.closure_C_covering_thm11
#print axioms TargetO.Ryser.closure_C_covering_in_particular
#print axioms TargetO.Ryser.closure_C_balanced_thm11
#print axioms TargetO.Ryser.closure_C_balanced_nu_one_counterexample
#print axioms TargetO.Ryser.closure_A_covering_corollary
#print axioms TargetO.Ryser.closure_A_balanced_corollary
#print axioms TargetO.Ryser.closure_B_covering_cor_trees
#print axioms TargetO.Ryser.closure_B_covering_cor_connected
#print axioms TargetO.Ryser.closure_B_covering_cor_components
#print axioms TargetO.Ryser.closure_B_balanced_cor_trees
#print axioms TargetO.Ryser.closure_B_balanced_cor_connected
#print axioms TargetO.Ryser.closure_C_covering_corollary
#print axioms TargetO.Ryser.closure_C_balanced_corollary
