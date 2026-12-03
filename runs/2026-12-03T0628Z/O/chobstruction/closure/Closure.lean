import Readings.chobstruction
import ComparatorChallenges.CHObstruction

/-!
# Closure of family `chobstruction` (challenge `CHObstruction`, scope document 240)

Frozen statement: `OAI.CHObstruction.main` (one theorem). All links below use it by name.

## Audit of the frozen statement (section 1)
* `IsAEC` has every axiom of the paper's definition: `≤_K` a partial order on the objects
  (`strong_objects`, `refl`, `antisymm`, `trans`), substructure, isomorphism closure of objects
  (`iso_objects`) and of `≤_K` (`iso_strong`, pair form: implies the printed `f[M] ≤_K N'` form,
  proved in Lean in `leIsoA` by building `f[M]` with `ZFSet.sep`), coherence, unions of chains
  indexed by `γ.ToType` for every nonzero `γ : Ordinal.{u}` with smoothness (the union is
  characterized by `IsUnion`, which determines it), and the LS bound `θ ≥ ℵ₀`,
  `θ ≥ lift #(Σ n, L n)`. Evidence: `aecA` derives all of reader A's axioms (the printed
  definition read literally on `ZFSet` carriers) from the frozen `IsAEC`.
* `HasLSNumber ℵ₀ ↔ LSBound ℵ₀` (`frozen_hasLSNumber_aleph0_iff`): it is "LS(K) = ℵ₀"; the LS
  number is unique (`frozen_hasLSNumber_unique`).
* `endpoint = hanf ℵ₀ ↔ CH` (`frozen_endpoint_eq_hanf_iff_CH`): the conjunct is the printed
  `ℶ_{ω₂} = h(ℵ₀)` and is equivalent to the hypothesis (so it is a correct but contentless conjunct).
  `tailThreshold` is literally `ℶ_{(2^{ℵ₁})^+}` (the same term as `hanf (ℵ_ 1)`), `hanf κ` is
  literally `ℶ_{(2^κ)^+}`.
* `Categorical` includes existence; `TwoModels` is "two nonisomorphic models". Not vacuous: every
  `κ : Cardinal.{u}` is the card of a `ZFSet.{u}` (`frozen_every_cardinal_is_ZFSet_card`), so the
  existence clause is never false for lack of carriers. `main` is not trivially satisfiable as
  far as this audit sees (it needs a genuine AEC with two nonisomorphic models at `ℶ_{ω₂}`).
* Derived from `main`: the "in particular" sentence (`frozen_in_particular`) and the negation of the
  prescribed-threshold transfer (`frozen_not_prescribed`).
  No finding against the frozen statement: it says what the paper's Theorem (and scope doc 240) says.

## Reader A (ZFSet carriers, relations as sets of tuples) — section 2: all closed (a)
Bridge: `toA`/`ofA` are inverse bijections between frozen `RelModel L` and reader A's `RStr`
(`ofA_toA`, `toA_ofA`), carrying isomorphisms (`isoOfA`, `isoToA`), substructures (`substr_iff`),
chain unions (`union_chainA`, via `Ordinal.ToType.mk : Iio γ ≃o γ.ToType`), LS (`lsA`).
* `reading_thm_main` → `closure_A_reading_thm_main` (from `main`).
* `reading_thm_main_in_particular` → `closure_A_reading_thm_main_in_particular` (from `main`).
* `reading_not_target_countable` → `closure_A_reading_not_target_countable`.
* `reading_not_target_all` → `closure_A_reading_not_target_all`.

## Reader B (small subsets of `Ordinal.{u}`, cardinals in `Cardinal.{u+1}`) — section 4: open (c)
All four readings are proved modulo the named bridge `BridgeB` (transport of the frozen class to
reader B's structures, with `ℵ₀ ∈ LSSet`, categoricity and `TwoModels` at lifted cardinals):
`closure_B_readingMain_of_bridge`, `closure_B_readingInParticular_of_bridge`,
`closure_B_readingTargetFailsCountable_of_bridge`, `closure_B_readingTargetFailsAll_of_bridge`.
The cardinal side (CH in `u+1` vs `u`, lifts of `h`, `Λ`, `ℶ_{ω₂}`, set-sized `μ = lift μ'`) is
proved. Missing: `BridgeB` itself. The mathematical fact: a bijection `ZFSet.{u} ≃ Ordinal.{u}`
(both have size `univ.{u,u+1}`; Mathlib has no `#ZFSet.{u} = univ`, i.e. `|V_κ| = κ` for the
universe's inaccessible), after which the transport is the carrier-wise one of reader A. Not
attempted within the time box. No degeneracy found in reader B's definitions.

## Reader C (`Type u` carriers, substructure up to isomorphism) — section 3
* Finding (b), degenerate definition: in every reader-C AEC each model `N` is literally equal to
  `induced N Set.univ` (`readerC_model_eq_induced_univ`, from `image_le` with the identity,
  coherence and literal antisymmetry), so `N.carrier = ↥(Set.univ : Set N.carrier)` as types.
* `reading_main`: gap (b), `gap_C_reading_main`: it forces an infinite `α : Type u` with
  `α = ↥(Set.univ : Set α)`. Lean does not prove such a type equality (it is false in the
  set-theoretic model of Lean, where a subtype is a set of pairs: foundation), so the reading
  cannot be closed from `main` or at all; the defect is in reader C's model, not in the paper.
* `reading_negation`, `reading_negation_all`: gap (b), same type equality forced
  (`gap_C_reading_negation`, `gap_C_reading_negation_all`).
* `reading_in_particular`: closed outright (it is conditional on `MainClaim K`; no frozen theorem
  needed): `closure_C_reading_in_particular`.

## Coverage of the scope document
Every reading theorem states thm:main, its "in particular" sentence, or the negation of eq:target;
all three are covered by `main` (the last two derived here). Corollary cor:consistency (Con(ZFC)
statements) is stated by no reader (all three say Lean cannot express it) and by no frozen
statement; doc 240 does not mention it among the exclusions (it lists only the canonical-point
obstruction and the eventual-categoricity theorem), so it is an undisclosed omission, but a
metatheoretic one that no reading turns into a Lean claim.
-/

noncomputable section

namespace ClosureCHObstruction

open Cardinal Ordinal Order
open OAI.CHObstruction

universe u v

/-! ## 1. Audit of the frozen statement -/

/-- `HasLSNumber ℵ₀` is exactly `LSBound ℵ₀`: the minimality clause is automatic because
`LSBound θ` already contains `ℵ₀ ≤ θ`. So it is the paper's `LS(K) = ℵ₀`. -/
theorem frozen_hasLSNumber_aleph0_iff {L : ℕ → Type} (K : ClassData.{u} L) :
    K.HasLSNumber ℵ₀ ↔ K.LSBound ℵ₀ :=
  ⟨fun h => h.1, fun h => ⟨h, fun _ h' => h'.1⟩⟩

/-- The LS number is unique (no junk). -/
theorem frozen_hasLSNumber_unique {L : ℕ → Type} {K : ClassData.{u} L} {θ θ' : Cardinal.{u}}
    (h : K.HasLSNumber θ) (h' : K.HasLSNumber θ') : θ = θ' :=
  le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)

/-- The conjunct `endpoint = hanf ℵ₀` of `main` is equivalent to CH: it is the printed identity
`ℶ_{ω₂} = h(ℵ₀)`, which holds exactly under CH, and carries no information beyond the hypothesis. -/
theorem frozen_endpoint_eq_hanf_iff_CH :
    endpoint.{u} = hanf (ℵ₀ : Cardinal.{u}) ↔ CH.{u} := by
  unfold endpoint hanf CH
  have h2 : (ℵ_ 2 : Cardinal.{u}) = succ (ℵ_ 1) := by
    rw [succ_aleph, one_add_one_eq_two]
  constructor
  · intro h
    have h1 : ω_ 2 = (succ ((2 : Cardinal.{u}) ^ ℵ₀)).ord := beth_strictMono.injective h
    rw [← ord_aleph, Cardinal.ord_injective.eq_iff, h2] at h1
    exact (Order.succ_injective h1).symm
  · intro h
    rw [h, ← h2, ord_aleph]

/-- Non-vacuity of the existence clause of `Categorical`: every cardinal of `Cardinal.{u}` is the
cardinality of some `ZFSet.{u}` (the von Neumann ordinal of its initial ordinal). So
`Categorical μ` is never false for lack of carriers, and never vacuous. -/
theorem frozen_every_cardinal_is_ZFSet_card (κ : Cardinal.{u}) : ∃ x : ZFSet.{u}, x.card = κ :=
  ⟨κ.ord.toZFSet, by rw [Ordinal.card_toZFSet, Cardinal.card_ord]⟩

/-- `h(ℵ₀) ≤ Λ` (no CH needed). -/
theorem frozen_hanf_aleph0_le_tail : hanf (ℵ₀ : Cardinal.{u}) ≤ tailThreshold.{u} := by
  unfold hanf tailThreshold
  exact beth_mono (Cardinal.ord_le_ord.2
    (Order.succ_le_succ (power_le_power_left two_ne_zero (aleph0_le_aleph 1))))

theorem frozen_not_categorical_of_twoModels {L : ℕ → Type} {K : ClassData.{u} L}
    {μ : Cardinal.{u}} (h : K.TwoModels μ) : ¬ K.Categorical μ := by
  rintro ⟨-, hc⟩
  obtain ⟨M, N, hM, hN, hMc, hNc, hni⟩ := h
  exact hni (hc M N hM hN hMc hNc)

/-- The prescribed-threshold transfer (eq:target) for a frozen class. -/
def FrozenPrescribedTransfer {L : ℕ → Type} (K : ClassData.{u} L) : Prop :=
  ∀ θ, K.HasLSNumber θ → (∃ l, hanf θ ≤ l ∧ K.Categorical l) →
    ∀ μ, hanf θ ≤ μ → K.Categorical μ

/-- The "in particular" sentence, derived from `main`. -/
theorem frozen_in_particular (hCH : CH.{u}) :
    ∃ (L : ℕ → Type), Countable (Σ n, L n) ∧ ∃ K : ClassData.{u} L, K.IsAEC ∧
      K.HasLSNumber ℵ₀ ∧ hanf (ℵ₀ : Cardinal.{u}) < succ tailThreshold.{u} ∧
      K.Categorical (succ tailThreshold.{u}) ∧ ¬ K.Categorical (hanf (ℵ₀ : Cardinal.{u})) := by
  obtain ⟨L, hL, K, hK, hLS, hend, htwo, hcat⟩ := main.{u} hCH
  refine ⟨L, hL, K, hK, hLS, lt_succ_of_le frozen_hanf_aleph0_le_tail, hcat _ (le_succ _), ?_⟩
  rw [← hend]
  exact frozen_not_categorical_of_twoModels htwo

/-- The negation of the prescribed-threshold transfer, derived from `main`. -/
theorem frozen_not_prescribed (hCH : CH.{u}) :
    ¬ ∀ (L : ℕ → Type), Countable (Σ n, L n) → ∀ K : ClassData.{u} L, K.IsAEC →
      FrozenPrescribedTransfer K := by
  intro hT
  obtain ⟨L, hL, K, hK, hLS, hlt, hcat, hnot⟩ := frozen_in_particular hCH
  exact hnot (hT L hL K hK ℵ₀ hLS ⟨_, hlt.le, hcat⟩ _ le_rfl)

/-! ## 2. Reader A: transport of the frozen class (same `ZFSet` carriers, relations as sets) -/

section ReaderABridge

variable {L : ℕ → Type}

/-- Reader A's language for `L`: one symbol per `⟨n, r⟩`. -/
def tauA (L : ℕ → Type) : ReaderA.RelLanguage.{u} where
  Sym := ULift.{u} (Σ n, L n)
  arity s := s.down.1

def toA (M : RelModel.{u} L) : ReaderA.RStr (tauA.{u} L) where
  carrier := M.carrier
  rel R := {t | ∃ h : ∀ i, t i ∈ M.carrier, M.rel R.down.1 R.down.2 (fun i => ⟨t i, h i⟩)}
  rel_sub _ _ ht i := ht.1 i

def ofA (S : ReaderA.RStr (tauA.{u} L)) : RelModel.{u} L where
  carrier := S.carrier
  rel n r a := (fun i => (a i).val) ∈ S.rel ⟨⟨n, r⟩⟩

theorem ofA_toA (M : RelModel.{u} L) : ofA (toA M) = M := by
  cases M with
  | mk c r =>
    simp only [ofA, toA, RelModel.mk.injEq, heq_eq_eq, true_and]
    funext n s a
    exact propext ⟨fun ⟨_, h⟩ => h, fun h => ⟨fun i => (a i).2, h⟩⟩

theorem toA_ofA (S : ReaderA.RStr (tauA.{u} L)) : toA (ofA S) = S := by
  cases S with
  | mk c rel hsub =>
    simp only [ofA, toA, ReaderA.RStr.mk.injEq, true_and]
    funext R
    ext t
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hsub R t h, h⟩⟩

def isoOfA {S T : ReaderA.RStr (tauA.{u} L)} (f : ReaderA.Iso S T) :
    RelModel.Iso (ofA S) (ofA T) where
  toEquiv := f.toEquiv
  map_rel n r a := f.map_rel ⟨⟨n, r⟩⟩ a

def isoToA {S T : ReaderA.RStr (tauA.{u} L)} (f : RelModel.Iso (ofA S) (ofA T)) :
    ReaderA.Iso S T where
  toEquiv := f.toEquiv
  map_rel R t := f.map_rel R.down.1 R.down.2 t

theorem substr_iff {S T : ReaderA.RStr (tauA.{u} L)} :
    ReaderA.IsSubstr S T ↔ RelModel.IsSubstructure (ofA S) (ofA T) := by
  constructor
  · rintro ⟨hsub, hrel⟩
    exact ⟨hsub, fun n r a =>
      (hrel ⟨⟨n, r⟩⟩ (fun i => (a i).val)).trans ⟨fun h => h.1, fun h => ⟨h, fun i => (a i).2⟩⟩⟩
  · rintro ⟨hsub, hrel⟩
    refine ⟨hsub, fun R t => ⟨fun h => ?_, fun ⟨h, hm⟩ => ?_⟩⟩
    · have hm := S.rel_sub R t h
      exact ⟨(hrel R.down.1 R.down.2 (fun i => ⟨t i, hm i⟩)).1 h, hm⟩
    · exact (hrel R.down.1 R.down.2 (fun i => ⟨t i, hm i⟩)).2 h

/-- The image `f[S]` of `S ⊆ T` under `f : T ≅ T'`, as a ZF set (separation). -/
def imgSet (S : ReaderA.RStr (tauA.{u} L)) {T T' : ReaderA.RStr (tauA.{u} L)}
    (f : ReaderA.Iso T T') : ZFSet.{u} :=
  ZFSet.sep (fun y => ∃ x : {x // x ∈ T.carrier}, x.1 ∈ S.carrier ∧ (f.toEquiv x).1 = y)
    T'.carrier

theorem mem_imgSet {S T T' : ReaderA.RStr (tauA.{u} L)} {f : ReaderA.Iso T T'} {y : ZFSet.{u}} :
    y ∈ imgSet S f ↔
      y ∈ T'.carrier ∧ ∃ x : {x // x ∈ T.carrier}, x.1 ∈ S.carrier ∧ (f.toEquiv x).1 = y :=
  ZFSet.mem_sep

def imageA (S : ReaderA.RStr (tauA.{u} L)) {T T' : ReaderA.RStr (tauA.{u} L)}
    (f : ReaderA.Iso T T') : ReaderA.RStr (tauA.{u} L) where
  carrier := imgSet S f
  rel R := {t | t ∈ T'.rel R ∧ ∀ i, t i ∈ imgSet S f}
  rel_sub _ _ ht := ht.2

variable {K : ClassData.{u} L}

theorem leIsoA (hK : K.IsAEC) {S T T' : ReaderA.RStr (tauA.{u} L)} (f : ReaderA.Iso T T')
    (hle : K.strong (ofA S) (ofA T)) :
    ∃ M', ReaderA.IsImageUnder (M := S) f M' ∧ K.strong (ofA M') (ofA T') := by
  refine ⟨imageA S f, ⟨⟨fun _ hy => (mem_imgSet.1 hy).1, fun R t => Iff.rfl⟩, fun y => ?_⟩, ?_⟩
  · refine mem_imgSet.trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨x, -, hx⟩ := h
    exact hx ▸ (f.toEquiv x).2
  · have hsubST : S.carrier ⊆ T.carrier := (hK.substructure hle).subset
    let g : {x // x ∈ S.carrier} → {y // y ∈ (imageA S f).carrier} := fun x =>
      ⟨(f.toEquiv ⟨x.1, hsubST x.2⟩).1,
        mem_imgSet.2 ⟨(f.toEquiv ⟨x.1, hsubST x.2⟩).2, ⟨x.1, hsubST x.2⟩, x.2, rfl⟩⟩
    have hg : Function.Bijective g := by
      constructor
      · intro x y hxy
        have h0 : (f.toEquiv ⟨x.1, hsubST x.2⟩).1 = (f.toEquiv ⟨y.1, hsubST y.2⟩).1 :=
          congrArg (fun z : {z // z ∈ (imageA S f).carrier} => z.1) hxy
        have h1 := f.toEquiv.injective (Subtype.ext h0)
        exact Subtype.ext (congrArg (fun z : {z // z ∈ T.carrier} => z.1) h1)
      · intro y
        obtain ⟨-, x, hxS, hxy⟩ := mem_imgSet.1 y.2
        exact ⟨⟨x.1, hxS⟩, Subtype.ext hxy⟩
    let e : RelModel.Iso (ofA S) (ofA (imageA S f)) :=
      { toEquiv := Equiv.ofBijective g hg
        map_rel := fun n r a =>
          ((hK.substructure hle).restrict n r a).trans
            ((f.map_rel ⟨⟨n, r⟩⟩ (fun i => ⟨(a i).1, hsubST (a i).2⟩)).trans
              ⟨fun h => ⟨h, fun i => (g (a i)).2⟩, fun h => h.1⟩) }
    exact hK.iso_strong hle e (isoOfA f) (fun _ => rfl)

theorem union_chainA (hK : K.IsAEC) (γ : Ordinal.{u}) (hγ : γ ≠ 0)
    (M : Set.Iio γ → ReaderA.RStr (tauA.{u} L)) (hM : ∀ i, K.objects (ofA (M i)))
    (hle : ∀ i j, i < j → K.strong (ofA (M i)) (ofA (M j))) :
    ∃ U, ReaderA.IsUnionOf M U ∧ K.objects (ofA U) ∧ (∀ i, K.strong (ofA (M i)) (ofA U)) ∧
      (∀ N, K.objects (ofA N) → (∀ i, K.strong (ofA (M i)) (ofA N)) →
        K.strong (ofA U) (ofA N)) := by
  let e : Set.Iio γ ≃o γ.ToType := Ordinal.ToType.mk
  let F : γ.ToType → RelModel.{u} L := fun i => ofA (M (e.symm i))
  have hFle : ∀ i j, i ≤ j → K.strong (F i) (F j) := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact hle _ _ (e.symm.lt_iff_lt.2 h)
    · subst h; exact hK.refl (hM _)
  obtain ⟨U, hU, ⟨hsub, hcov⟩, hstrong, hsmooth⟩ := hK.chain_union γ hγ F (fun i => hM _) hFle
  have hMU : ∀ i, K.strong (ofA (M i)) U := fun i => by
    have := hstrong (e i)
    simpa [F] using this
  have hsubU : ∀ i, ReaderA.IsSubstr (M i) (toA U) := fun i =>
    substr_iff.2 (by rw [ofA_toA]; exact hK.substructure (hMU i))
  have hmono : ∀ i j, i ≤ j → (M i).carrier ⊆ (M j).carrier := by
    intro i j hij
    rcases hij.lt_or_eq with h | h
    · exact (hK.substructure (hle _ _ h)).subset
    · subst h; exact fun _ hx => hx
  have : Nonempty (Set.Iio γ) := ⟨⟨0, by
    first
    | exact pos_iff_ne_zero.2 hγ
    | exact Ordinal.pos_iff_ne_zero.2 hγ⟩⟩
  refine ⟨toA U, ⟨fun x => ⟨fun hx => ?_, fun ⟨i, hi⟩ => (hK.substructure (hMU i)).subset hi⟩,
      fun R t => ⟨fun ht => ?_, fun ⟨i, ht⟩ => (((hsubU i).2 R t).1 ht).1⟩⟩,
    by rw [ofA_toA]; exact hU, fun i => by rw [ofA_toA]; exact hMU i,
    fun N hN hN' => by rw [ofA_toA]; exact hsmooth _ hN (fun i => hN' _)⟩
  · obtain ⟨i, hi⟩ := hcov ⟨x, hx⟩
    exact ⟨e.symm i, hi⟩
  · have hm : ∀ k, t k ∈ U.carrier := (toA U).rel_sub R t ht
    choose idx hidx using fun k => hcov ⟨t k, hm k⟩
    obtain ⟨m, hm'⟩ := Finite.exists_le (fun k => e.symm (idx k))
    exact ⟨m, ((hsubU m).2 R t).2 ⟨ht, fun k => hmono _ _ (hm' k) (hidx k)⟩⟩

theorem tauA_card_add_le {θ : Cardinal.{u}} (h : K.LSBound θ) :
    (tauA.{u} L).card + ℵ₀ ≤ θ := by
  have hc : (tauA.{u} L).card = Cardinal.lift.{u, 0} (#(Σ n, L n)) := Cardinal.mk_uLift _
  rw [hc]
  exact add_le_of_le h.1 h.2.1 h.1

theorem tauA_countable (hL : Countable (Σ n, L n)) : (tauA.{u} L).IsCountable := by
  have hc : (tauA.{u} L).card = Cardinal.lift.{u, 0} (#(Σ n, L n)) := Cardinal.mk_uLift _
  unfold ReaderA.RelLanguage.IsCountable
  rw [hc, lift_le_aleph0]
  exact mk_le_aleph0

theorem lsA {θ : Cardinal.{u}} (h : K.LSBound θ) :
    ReaderA.LSProp {S | K.objects (ofA S)} (fun S T => K.strong (ofA S) (ofA T)) θ := by
  intro M hM A hA
  obtain ⟨N, -, hs, hAN, hc⟩ := h.2.2 (ofA M) hM A hA
  exact ⟨toA N, show K.strong (ofA (toA N)) (ofA M) by rw [ofA_toA]; exact hs, hAN, hc⟩

/-- The frozen class, seen in reader A's model: same carriers, relations as sets of tuples. -/
def aecA (K : ClassData.{u} L) (hK : K.IsAEC) : ReaderA.AEC (tauA.{u} L) where
  C := {S | K.objects (ofA S)}
  le S T := K.strong (ofA S) (ofA T)
  le_mem _ _ h := hK.strong_objects h
  le_refl _ h := hK.refl h
  le_antisymm S T h1 h2 := by
    have := congrArg toA (hK.antisymm h1 h2)
    rwa [toA_ofA, toA_ofA] at this
  le_trans _ _ _ h1 h2 := hK.trans h1 h2
  iso_closed _ _ h hf := hK.iso_objects h ⟨isoOfA hf.some⟩
  le_substr _ _ h := substr_iff.2 (hK.substructure h)
  le_iso _ _ _ f h := leIsoA hK f h
  coherence _ _ _ h0 h1 h2 := hK.coherence (substr_iff.1 h0) h1 h2
  union_chain γ hγ M hM hle := union_chainA hK γ hγ M hM hle
  dls := by
    obtain ⟨θ, hθ⟩ := hK.downward
    exact ⟨θ, hθ.1, tauA_card_add_le hθ, lsA hθ⟩

theorem aecA_LS (hK : K.IsAEC) (hLS : K.HasLSNumber ℵ₀) : (aecA K hK).LS = ℵ₀ := by
  have hmem : (aecA K hK).IsLSCandidate ℵ₀ := ⟨le_rfl, tauA_card_add_le hLS.1, lsA hLS.1⟩
  exact le_antisymm (csInf_le' hmem) (le_csInf ⟨_, hmem⟩ fun _ h => h.1)

theorem aecA_H (hK : K.IsAEC) (hLS : K.HasLSNumber ℵ₀) :
    (aecA K hK).H = hanf (ℵ₀ : Cardinal.{u}) := by
  unfold ReaderA.AEC.H
  rw [aecA_LS hK hLS]
  rfl

theorem aecA_categorical (hK : K.IsAEC) {μ : Cardinal.{u}} (h : K.Categorical μ) :
    (aecA K hK).Categorical μ := by
  obtain ⟨⟨M, hM, hMc⟩, huniq⟩ := h
  refine ⟨⟨toA M, show K.objects (ofA (toA M)) by rw [ofA_toA]; exact hM, hMc⟩, ?_⟩
  intro S hS T hT hSc hTc
  exact ⟨isoToA (huniq (ofA S) (ofA T) hS hT hSc hTc).some⟩

theorem aecA_twoNonIso (hK : K.IsAEC) {μ : Cardinal.{u}} (h : K.TwoModels μ) :
    (aecA K hK).TwoNonIso μ := by
  obtain ⟨M, N, hM, hN, hMc, hNc, hni⟩ := h
  refine ⟨toA M, show K.objects (ofA (toA M)) by rw [ofA_toA]; exact hM,
    toA N, show K.objects (ofA (toA N)) by rw [ofA_toA]; exact hN, hMc, hNc, ⟨fun f => hni ?_⟩⟩
  have g := isoOfA f
  rw [ofA_toA, ofA_toA] at g
  exact ⟨g⟩

theorem aecA_not_categorical (hK : K.IsAEC) {μ : Cardinal.{u}} (h : K.TwoModels μ) :
    ¬ (aecA K hK).Categorical μ := by
  rintro ⟨-, hc⟩
  obtain ⟨M, hM, N, hN, hMc, hNc, hni⟩ := aecA_twoNonIso hK h
  exact hni.false (hc M hM N hN hMc hNc).some

end ReaderABridge

theorem closure_A_reading_thm_main : type_of% @ReaderA.reading_thm_main.{u} := by
  intro hCH
  obtain ⟨L, hL, K, hK, hLS, hend, htwo, hcat⟩ := main.{u} hCH
  refine ⟨tauA L, aecA K hK, tauA_countable hL, aecA_LS hK hLS, ⟨?_, aecA_twoNonIso hK htwo⟩,
    fun μ hμ => aecA_categorical hK (hcat μ hμ)⟩
  rw [aecA_H hK hLS]
  exact hend

theorem closure_A_reading_thm_main_in_particular :
    type_of% @ReaderA.reading_thm_main_in_particular.{u} := by
  intro hCH
  obtain ⟨L, hL, K, hK, hLS, hend, htwo, hcat⟩ := main.{u} hCH
  refine ⟨tauA L, aecA K hK, tauA_countable hL, aecA_LS hK hLS, ?_,
    aecA_categorical hK (hcat _ (le_succ _)), ?_⟩
  · rw [aecA_H hK hLS]
    exact lt_succ_of_le frozen_hanf_aleph0_le_tail
  · rw [aecA_H hK hLS, ← hend]
    exact aecA_not_categorical hK htwo

theorem closure_A_reading_not_target_countable :
    type_of% @ReaderA.reading_not_target_countable.{u} := by
  intro hCH hT
  obtain ⟨τ, K, hc, -, hlt, hcat, hnot⟩ := closure_A_reading_thm_main_in_particular hCH
  exact hnot (hT τ K hc ⟨_, hlt.le, hcat⟩ K.H le_rfl)

theorem closure_A_reading_not_target_all : type_of% @ReaderA.reading_not_target_all.{u} :=
  fun hCH hT => closure_A_reading_not_target_countable hCH (fun τ K _ => hT τ K)

/-! ## 3. Reader C: the AEC axioms force a type equality (gap) -/

/-- In reader C's model (bundled `Type u` carriers, `IsSubStr` up to isomorphism, literal
antisymmetry), every model `N` of an AEC is *literally equal* to its induced structure on
`Set.univ`, hence `N.carrier = ↥(Set.univ : Set N.carrier)` as types. -/
theorem readerC_model_eq_induced_univ {τ : ReaderC.RelLang.{u}} (K : ReaderC.AEC τ)
    (N : ReaderC.Str τ) (hN : K.C N) : N = ReaderC.induced N Set.univ := by
  have hiso : ReaderC.IsoStr N (ReaderC.induced N Set.univ) :=
    ⟨(Equiv.Set.univ N.carrier).symm, fun _ _ => Iff.rfl⟩
  have h1 := K.image_le N N N (Equiv.refl _) (fun _ _ => Iff.rfl) Set.univ hiso (K.le_refl N hN)
  rw [Equiv.coe_refl, Set.image_id] at h1
  have hsub : ReaderC.IsSubStr N (ReaderC.induced N Set.univ) :=
    ⟨Set.univ, ⟨(Equiv.Set.univ N.carrier).symm.trans (Equiv.Set.univ _).symm,
      fun _ _ => Iff.rfl⟩⟩
  have h2 := K.coherence N (ReaderC.induced N Set.univ) N hsub (K.le_refl N hN) h1
  exact K.le_antisymm _ _ h2 h1

/-- Gap for `ReaderC.reading_main`: it implies (under CH) that some infinite `α : Type u` is
literally equal to `↥(Set.univ : Set α)`, a type equality Lean does not prove (it fails in the
set-theoretic model of Lean's type theory, where a subtype is a set of pairs, by foundation). -/
theorem gap_C_reading_main (h : type_of% @ReaderC.reading_main.{u}) (hCH : ReaderC.CH.{u}) :
    ∃ α : Type u, Infinite α ∧ α = ↥(Set.univ : Set α) := by
  obtain ⟨τ, K, hK⟩ := h hCH
  obtain ⟨⟨M, hM, hMc⟩, -⟩ := hK.2.2.2.2 ReaderC.Lam le_rfl
  refine ⟨M.carrier, ?_, congrArg ReaderC.Str.carrier (readerC_model_eq_induced_univ K M hM)⟩
  rw [Cardinal.infinite_iff]
  exact le_of_le_of_eq (aleph0_le_beth _) hMc.symm

/-- Gap for `ReaderC.reading_negation_all`: the same type equality is forced. -/
theorem gap_C_reading_negation_all (h : type_of% @ReaderC.reading_negation_all.{u})
    (hCH : ReaderC.CH.{u}) : ∃ α : Type u, Infinite α ∧ α = ↥(Set.univ : Set α) := by
  by_contra hne
  apply h hCH
  intro τ K θ _ ⟨l, hl, ⟨M, hM, hMc⟩, _⟩
  exfalso
  refine hne ⟨M.carrier, ?_, congrArg ReaderC.Str.carrier (readerC_model_eq_induced_univ K M hM)⟩
  rw [Cardinal.infinite_iff]
  exact (aleph0_le_beth _).trans (hMc ▸ hl)

/-- Gap for `ReaderC.reading_negation` (countable languages): it implies the `_all` form. -/
theorem gap_C_reading_negation (h : type_of% @ReaderC.reading_negation.{u})
    (hCH : ReaderC.CH.{u}) : ∃ α : Type u, Infinite α ∧ α = ↥(Set.univ : Set α) :=
  gap_C_reading_negation_all (fun hCH' hT => h hCH' (fun τ K _ => hT τ K)) hCH

/-- Reader C's "in particular" is a conditional on `MainClaim K`; it holds outright. -/
theorem closure_C_reading_in_particular : type_of% @ReaderC.reading_in_particular.{u, v} := by
  intro τ' K hK
  obtain ⟨-, -, heq, ⟨M, N, hM, hN, hMc, hNc, hni⟩, hcat⟩ := hK
  refine ⟨hcat _ (le_succ _), lt_succ_of_le frozen_hanf_aleph0_le_tail, fun hc => hni (hc.2 M N hM hN ?_ ?_)⟩
  · rw [heq]; exact hMc
  · rw [heq]; exact hNc

/-! ## 4. Reader B: subsets of `Ordinal.{u}`, cardinals in `Cardinal.{u+1}` (bridge named, open) -/

/-- Reader B's language for `L`. -/
def tauB (L : ℕ → Type) : ReaderB.Lang.{u} where
  Sym := ULift.{u+1} (Σ n, L n)
  arity s := s.down.1
  small := inferInstance

/-- The missing bridge for reader B (case (c)): the frozen class transported to reader B's model
(structures on small subsets of `Ordinal.{u}`), with the LS candidate `ℵ₀`, categoricity and the
two nonisomorphic models carried to the lifted cardinals. Mathematically it follows from a
bijection `ZFSet.{u} ≃ Ordinal.{u}` (both have cardinality `univ.{u,u+1}`; Mathlib lacks
`#ZFSet.{u} = univ`, i.e. `|V_κ| = κ` for the inaccessible `κ` of universe `u`) by the same
carrier-wise transport as `aecA` for reader A (images of carriers under the bijection are small
and preserve inclusions, unions and isomorphisms). -/
def BridgeB : Prop :=
  ∀ (L : ℕ → Type) (K : ClassData.{u} L), K.IsAEC →
    ∃ (C : Set (ReaderB.Str (tauB.{u} L)))
      (le : ReaderB.Str (tauB.{u} L) → ReaderB.Str (tauB.{u} L) → Prop),
      ReaderB.IsAEC C le ∧ (K.LSBound ℵ₀ → ℵ₀ ∈ ReaderB.LSSet C le) ∧
      (∀ μ : Cardinal.{u}, K.Categorical μ → ReaderB.Categorical C (Cardinal.lift.{u+1} μ)) ∧
      (∀ μ : Cardinal.{u}, K.TwoModels μ → ReaderB.TwoNonIso C (Cardinal.lift.{u+1} μ))

theorem chyp_to_CH (h : ReaderB.CHyp.{u}) : CH.{u} := by
  have h' : Cardinal.lift.{u+1} ((2 : Cardinal.{u}) ^ ℵ₀) =
      Cardinal.lift.{u+1} (ℵ_ 1 : Cardinal.{u}) := by
    unfold ReaderB.CHyp at h
    simpa using h
  exact Cardinal.lift_injective h'

theorem lift_hanf (κ : Cardinal.{u}) :
    Cardinal.lift.{u+1} (hanf κ) = ReaderB.hanf (Cardinal.lift.{u+1} κ) := by
  unfold hanf ReaderB.hanf
  rw [lift_beth, lift_ord, Cardinal.lift_succ, lift_power, lift_two]

theorem lift_tail : Cardinal.lift.{u+1} tailThreshold.{u} = ReaderB.bigLambda.{u} := by
  have := lift_hanf.{u} (ℵ_ 1)
  rw [lift_aleph, Ordinal.lift_one] at this
  exact this

theorem notCatB {τ : ReaderB.Lang.{u}} {C : Set (ReaderB.Str τ)} {μ : Cardinal.{u+1}}
    (h : ReaderB.TwoNonIso C μ) : ¬ ReaderB.Categorical C μ := by
  rintro ⟨-, hc⟩
  obtain ⟨M, hM, N, hN, hMc, hNc, hni⟩ := h
  exact hni (hc M hM N hN hMc hNc)

theorem B_data (hB : BridgeB.{u}) (hCH : ReaderB.CHyp.{u}) :
    ∃ (τ : ReaderB.Lang.{u}) (_ : Countable τ.Sym) (C : Set (ReaderB.Str τ))
      (le : ReaderB.Str τ → ReaderB.Str τ → Prop), ReaderB.IsAEC C le ∧
      IsLeast (ReaderB.LSSet C le) ℵ₀ ∧ ReaderB.TwoNonIso C (ReaderB.hanf ℵ₀) ∧
      ℶ_ (ω_ 2) = ReaderB.hanf.{u} ℵ₀ ∧
      ∀ μ, ReaderB.bigLambda.{u} ≤ μ → ReaderB.SetSized μ → ReaderB.Categorical C μ := by
  obtain ⟨L, hL, K, hK, hLS, hend, htwo, hcat⟩ := main.{u} (chyp_to_CH hCH)
  obtain ⟨C, le, hAEC, hLSB, hcatB, htwoB⟩ := hB L K hK
  have hlh : Cardinal.lift.{u+1} (hanf (ℵ₀ : Cardinal.{u})) = ReaderB.hanf.{u} ℵ₀ := by
    rw [lift_hanf, lift_aleph0]
  refine ⟨tauB L, by have := hL; exact inferInstanceAs (Countable (ULift _)), C, le, hAEC,
    ⟨hLSB hLS.1, fun _ h => h.1⟩, ?_, frozen_endpoint_eq_hanf_iff_CH.{u+1}.2 hCH, ?_⟩
  · rw [← hlh, ← hend]; exact htwoB _ htwo
  · intro μ hμ hss
    obtain ⟨μ', rfl⟩ := lt_univ.1 hss
    rw [← lift_tail, Cardinal.lift_le] at hμ
    exact hcatB μ' (hcat μ' hμ)

theorem closure_B_readingMain_of_bridge (hB : BridgeB.{u}) :
    type_of% @ReaderB.readingMain.{u} := by
  intro hCH
  obtain ⟨τ, hc, C, le, hAEC, hLS, htwo, hend, hcat⟩ := B_data hB hCH
  refine ⟨τ, hc, C, le, hAEC, hLS, hend ▸ htwo, fun θ hθ => ?_, hcat⟩
  rw [hLS.unique hθ] at hend
  exact hend

theorem closure_B_readingInParticular_of_bridge (hB : BridgeB.{u}) :
    type_of% @ReaderB.readingInParticular.{u} := by
  intro hCH
  obtain ⟨τ, hc, C, le, hAEC, hLS, htwo, -, hcat⟩ := B_data hB hCH
  refine ⟨τ, hc, C, le, hAEC, fun θ hθ => ?_⟩
  rw [← hLS.unique hθ]
  have hss : ReaderB.SetSized (Order.succ ReaderB.bigLambda.{u}) := by
    rw [← lift_tail, ← Cardinal.lift_succ]; exact lift_lt_univ _
  exact ⟨lt_succ_of_le frozen_hanf_aleph0_le_tail.{u+1}, hcat _ (le_succ _) hss, notCatB htwo⟩

theorem closure_B_readingTargetFailsCountable_of_bridge (hB : BridgeB.{u}) :
    type_of% @ReaderB.readingTargetFailsCountable.{u} := by
  intro hCH hT
  obtain ⟨τ, hc, C, le, hAEC, hLS, htwo, -, hcat⟩ := B_data hB hCH
  have hss : ReaderB.SetSized (Order.succ ReaderB.bigLambda.{u}) := by
    rw [← lift_tail, ← Cardinal.lift_succ]; exact lift_lt_univ _
  have hss' : ReaderB.SetSized (ReaderB.hanf.{u} ℵ₀) := by
    rw [← lift_aleph0.{u+1, u}, ← lift_hanf]; exact lift_lt_univ _
  exact notCatB htwo (hT τ hc C le hAEC ℵ₀ hLS
    ⟨_, (lt_succ_of_le frozen_hanf_aleph0_le_tail.{u+1}).le, hss, hcat _ (le_succ _) hss⟩
    _ le_rfl hss')

theorem closure_B_readingTargetFailsAll_of_bridge (hB : BridgeB.{u}) :
    type_of% @ReaderB.readingTargetFailsAll.{u} :=
  fun hCH hT => closure_B_readingTargetFailsCountable_of_bridge hB hCH (fun τ _ => hT τ)

end ClosureCHObstruction

end

#print axioms ClosureCHObstruction.frozen_hasLSNumber_aleph0_iff
#print axioms ClosureCHObstruction.frozen_endpoint_eq_hanf_iff_CH
#print axioms ClosureCHObstruction.frozen_every_cardinal_is_ZFSet_card
#print axioms ClosureCHObstruction.frozen_in_particular
#print axioms ClosureCHObstruction.frozen_not_prescribed
#print axioms ClosureCHObstruction.closure_A_reading_thm_main
#print axioms ClosureCHObstruction.closure_A_reading_thm_main_in_particular
#print axioms ClosureCHObstruction.closure_A_reading_not_target_countable
#print axioms ClosureCHObstruction.closure_A_reading_not_target_all
#print axioms ClosureCHObstruction.readerC_model_eq_induced_univ
#print axioms ClosureCHObstruction.gap_C_reading_main
#print axioms ClosureCHObstruction.gap_C_reading_negation_all
#print axioms ClosureCHObstruction.gap_C_reading_negation
#print axioms ClosureCHObstruction.closure_C_reading_in_particular
#print axioms ClosureCHObstruction.closure_B_readingMain_of_bridge
#print axioms ClosureCHObstruction.closure_B_readingInParticular_of_bridge
#print axioms ClosureCHObstruction.closure_B_readingTargetFailsCountable_of_bridge
#print axioms ClosureCHObstruction.closure_B_readingTargetFailsAll_of_bridge
