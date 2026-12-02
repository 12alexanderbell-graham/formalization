import Readings.congruence
import ComparatorChallenges.FiniteCongruenceGraph

/-! # Target O, family O86 (scope document 206): Theorem 2.2 of readers A, B, C closed against the frozen statement
`OAI.FiniteCongruence.graph_criterion` (run 2026-12-02T0628Z).

Both sides of each reader's `↔` are proved equivalent to the frozen ones, for every finite lattice:

* **Representability.** Every congruence lattice is put in one generic form `GCon X ι ar op` (setoids compatible
  with an indexed family of operations, ordered by inclusion). `transport` carries the congruences of an algebra
  along a bijection of carriers and of operation indices (`Setoid.comap`); so an algebra on any finite nonempty
  carrier with any finite index type of operations (reader C) has an isomorphic congruence lattice on `Fin n` with
  operations indexed by `Fin m` (frozen), and conversely.
* **Graph witness.** The frozen witness uses seeds that are ordered pairs and connectivity `EqvGen` of marked
  ordered pairs; the readers use unordered edges `Sym2 V` (a `Finset`, or for reader C a `Set`), `a_S` as a join
  over the edges, and `Γ_S` as `SimpleGraph.fromRel` reachability (A, B) or `ReflTransGen` of a symmetric relation
  (C). `condF_iff` proves the frozen connectivity clause equivalent to one canonical form `CondC` (unordered edge
  sets; `jn` the join; `EqvGen` of the canonical marking `Rc`), using the symmetry of the colour; each reader's
  clause is then proved equal to `CondC`. `witness_equiv` relabels a witness along a bijection of vertex sets, so a
  reader's graph on any finite nonempty vertex type gives the frozen witness on `Fin (card V)`.
The frozen statement's colour clause `color l r = ⊥ ↔ l = r` is the readers' `d p p = 0` and `p ≠ q → d p q ≠ 0`. -/

open OAI.FiniteCongruence

namespace TargetO.Congruence

/-! ## Relations -/

theorem eqvGen_map {α β : Type} {R : α → α → Prop} {R' : β → β → Prop} (φ : α → β)
    (h : ∀ x y, R x y → Relation.EqvGen R' (φ x) (φ y)) {x y : α} (hxy : Relation.EqvGen R x y) :
    Relation.EqvGen R' (φ x) (φ y) := by
  induction hxy with
  | rel x y hr => exact h x y hr
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

theorem reach_fromRel {V : Type} (R : V → V → Prop) (x y : V) :
    (SimpleGraph.fromRel R).Reachable x y ↔ Relation.EqvGen R x y := by
  constructor
  · intro h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hab ih =>
      rw [SimpleGraph.fromRel_adj] at hab
      rcases hab.2 with h | h
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ h)
      · exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h))
  · intro h
    induction h with
    | rel a b hr =>
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl _
      · exact SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hab, Or.inl hr⟩)
    | refl a => exact SimpleGraph.Reachable.refl _
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem rtg_symm {V : Type} (R : V → V → Prop) (hR : ∀ x y, R x y → R y x) {a b : V}
    (h : Relation.ReflTransGen R a b) : Relation.ReflTransGen R b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hR _ _ hbc) ih

theorem rtg_iff_eqvGen {V : Type} (R : V → V → Prop) (hR : ∀ x y, R x y → R y x) (x y : V) :
    Relation.ReflTransGen R x y ↔ Relation.EqvGen R x y := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.EqvGen.refl _
    | tail _ hab ih => exact Relation.EqvGen.trans _ _ _ ih (Relation.EqvGen.rel _ _ hab)
  · intro h
    induction h with
    | rel a b hr => exact Relation.ReflTransGen.single hr
    | refl a => exact Relation.ReflTransGen.refl
    | symm a b _ ih => exact rtg_symm R hR ih
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

/-! ## Graph witnesses: one canonical form -/

section Core

variable {L : Type} [Lattice L] [OrderBot L]

def Adm {V : Type} (d : V → V → L) (f : V → V) : Prop := ∀ p q, d (f p) (f q) ≤ d p q

/-- The canonical marking: `x, y` are `f p, f q` for an edge `{p, q} ∈ S` and an admissible `f`. -/
def Rc {V : Type} (d : V → V → L) (S : Set (Sym2 V)) (x y : V) : Prop :=
  ∃ p q, s(p, q) ∈ S ∧ ∃ f : V → V, Adm d f ∧ x = f p ∧ y = f q

theorem Rc_symm {V : Type} (d : V → V → L) (S : Set (Sym2 V)) (x y : V) (h : Rc d S x y) : Rc d S y x := by
  obtain ⟨p, q, hS, f, hf, h1, h2⟩ := h
  exact ⟨q, p, by rw [Sym2.eq_swap]; exact hS, f, hf, h2, h1⟩

variable {V : Type} [Fintype V]

open Classical in
/-- `a_S`: the join of the colours of the edges of `S`, over ordered pairs. -/
noncomputable def jn (d : V → V → L) (S : Set (Sym2 V)) : L :=
  (Finset.univ.filter fun pq : V × V => s(pq.1, pq.2) ∈ S).sup fun pq => d pq.1 pq.2

theorem le_jn (d : V → V → L) (S : Set (Sym2 V)) {p q : V} (h : s(p, q) ∈ S) : d p q ≤ jn d S := by
  classical
  unfold jn
  apply Finset.le_sup (f := fun pq : V × V => d pq.1 pq.2) (b := (p, q))
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h⟩

theorem jn_le (d : V → V → L) (S : Set (Sym2 V)) {a : L} (h : ∀ p q, s(p, q) ∈ S → d p q ≤ a) :
    jn d S ≤ a := by
  classical
  unfold jn
  refine Finset.sup_le fun pq hpq => ?_
  exact h _ _ (Finset.mem_filter.1 hpq).2

/-- The canonical connectivity clause (iii). -/
def CondC (d : V → V → L) : Prop :=
  ∀ S : Set (Sym2 V), S.Nonempty → ∀ p q, d p q ≤ jn d S → Relation.EqvGen (Rc d S) p q

/-- The frozen connectivity clause, verbatim. -/
def CondF (d : V → V → L) : Prop :=
  ∀ seeds : Finset (V × V), seeds.Nonempty → ∀ left right,
    d left right ≤ seeds.sup (fun edge => d edge.1 edge.2) → Connected d seeds left right

theorem condF_iff (d : V → V → L) (hs : ∀ p q, d p q = d q p) : CondF d ↔ CondC d := by
  constructor
  · intro hF S hS p q hpq
    classical
    let seeds : Finset (V × V) := Finset.univ.filter fun pq => s(pq.1, pq.2) ∈ S
    have hne : seeds.Nonempty := by
      obtain ⟨z, hz⟩ := hS
      induction z using Sym2.ind with
      | h a b => exact ⟨(a, b), by simp only [seeds, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hz⟩⟩
    have hsup : jn d S ≤ seeds.sup (fun e => d e.1 e.2) :=
      jn_le d S fun p q h => Finset.le_sup (s := seeds) (f := fun e : V × V => d e.1 e.2) (b := (p, q))
        (by simp only [seeds, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h⟩)
    have hc := hF seeds hne p q (hpq.trans hsup)
    exact eqvGen_map id (fun x y hxy => by
      obtain ⟨f, hf, e, he, h1, h2⟩ := hxy
      simp only [seeds, Finset.mem_filter] at he
      exact Relation.EqvGen.rel _ _ ⟨e.1, e.2, he.2, f, hf, h1.symm, h2.symm⟩) hc
  · intro hC seeds hne l r hlr
    let S : Set (Sym2 V) := {z | ∃ e ∈ seeds, s(e.1, e.2) = z}
    have hS : S.Nonempty := by
      obtain ⟨e, he⟩ := hne
      exact ⟨s(e.1, e.2), e, he, rfl⟩
    have hsup : seeds.sup (fun e => d e.1 e.2) ≤ jn d S :=
      Finset.sup_le fun e he => le_jn d S ⟨e, he, rfl⟩
    have hc := hC S hS l r (hlr.trans hsup)
    exact eqvGen_map id (fun x y hxy => by
      obtain ⟨p, q, ⟨e, he, hez⟩, f, hf, hx, hy⟩ := hxy
      rcases Sym2.eq_iff.1 hez with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Relation.EqvGen.rel _ _ ⟨f, hf, e, he, by rw [h1, hx]; rfl, by rw [h2, hy]; rfl⟩
      · exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ ⟨f, hf, e, he, by rw [h1, hy]; rfl, by rw [h2, hx]; rfl⟩)) hc

/-- The same clause with edge sets restricted to finsets (readers A and B). -/
theorem condC_fin (d : V → V → L) :
    (∀ S : Finset (Sym2 V), S.Nonempty → ∀ p q, d p q ≤ jn d (S : Set (Sym2 V)) →
      Relation.EqvGen (Rc d (S : Set (Sym2 V))) p q) ↔ CondC d := by
  constructor
  · intro h S hS p q hpq
    have hfin : S.Finite := S.toFinite
    have hT : ((hfin.toFinset : Finset (Sym2 V)) : Set (Sym2 V)) = S := hfin.coe_toFinset
    have := h hfin.toFinset (by rw [← Finset.coe_nonempty, hT]; exact hS) p q (by rw [hT]; exact hpq)
    rwa [hT] at this
  · intro h S hS p q hpq
    exact h _ (Finset.coe_nonempty.2 hS) p q hpq

theorem witness_iff (d : V → V → L) (hs : ∀ p q, d p q = d q p) (hd : ∀ p, d p p = ⊥) :
    IsGraphWitness d ↔ ((∀ p q, p ≠ q → d p q ≠ ⊥) ∧ (∀ p q u, d p q ≤ d p u ⊔ d u q)) ∧
      (∀ a b : L, ¬ a ≤ b → ∃ p q, d p q ≤ a ∧ ¬ d p q ≤ b) ∧ CondC d := by
  constructor
  · rintro ⟨-, h0, ht, hr, hc⟩
    exact ⟨⟨fun p q hpq h => hpq ((h0 p q).1 h), ht⟩, hr, (condF_iff d hs).1 hc⟩
  · rintro ⟨⟨h0, ht⟩, hr, hc⟩
    refine ⟨hs, fun p q => ⟨fun h => ?_, fun h => h ▸ hd p⟩, ht, hr, (condF_iff d hs).2 hc⟩
    by_contra hpq
    exact h0 p q hpq h

end Core

/-- A frozen witness relabelled along a bijection of vertex sets is a frozen witness. -/
theorem witness_equiv {L : Type} [Lattice L] [OrderBot L] {V W : Type} (e : V ≃ W) (d : V → V → L)
    (h : IsGraphWitness d) : IsGraphWitness (fun a b => d (e.symm a) (e.symm b)) := by
  obtain ⟨hs, h0, ht, hr, hc⟩ := h
  refine ⟨fun a b => hs _ _, fun a b => ?_, fun a b c => ht _ _ _, fun x y hxy => ?_, ?_⟩
  · rw [h0]; exact e.symm.injective.eq_iff
  · obtain ⟨p, q, h1, h2⟩ := hr x y hxy
    exact ⟨e p, e q, by simpa using h1, by simpa using h2⟩
  · intro seeds' hne l r hlr
    classical
    let φ : W × W → V × V := fun a => (e.symm a.1, e.symm a.2)
    have hsup : (seeds'.image φ).sup (fun x => d x.1 x.2) =
        seeds'.sup (fun a => d (e.symm a.1) (e.symm a.2)) := by
      rw [Finset.sup_image]; rfl
    have hc' := hc (seeds'.image φ) (hne.image φ) (e.symm l) (e.symm r) (by rw [hsup]; exact hlr)
    have := eqvGen_map e (R' := Marked (fun a b => d (e.symm a) (e.symm b)) seeds') (fun x y hxy => by
      obtain ⟨f, hf, x0, hx0, h1, h2⟩ := hxy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx0
      refine Relation.EqvGen.rel _ _ ⟨fun w => e (f (e.symm w)), fun u v => ?_, a, ha, ?_, ?_⟩
      · simpa using hf (e.symm u) (e.symm v)
      · show e (f (e.symm a.1)) = e x
        rw [show f (e.symm a.1) = x from h1]
      · show e (f (e.symm a.2)) = e y
        rw [show f (e.symm a.2) = y from h2]) hc'
    show Relation.EqvGen _ l r
    simpa using this

/-! ## Congruence lattices: one generic form -/

def GCon (X ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → X) → X) : Type :=
  {r : Setoid X // ∀ i (x y : Fin (ar i) → X), (∀ j, r (x j) (y j)) → r (op i x) (op i y)}

instance (X ι : Type) (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → X) → X) : PartialOrder (GCon X ι ar op) :=
  inferInstanceAs (PartialOrder
    {r : Setoid X // ∀ i (x y : Fin (ar i) → X), (∀ j, r (x j) (y j)) → r (op i x) (op i y)})

/-- Two subtypes of setoids cut out by equivalent conditions are order isomorphic. -/
def isoOfIff {X : Type} {P Q : Setoid X → Prop} (h : ∀ r, P r ↔ Q r) :
    {r : Setoid X // P r} ≃o {r : Setoid X // Q r} where
  toEquiv := Equiv.subtypeEquivRight h
  map_rel_iff' := Iff.rfl

/-- Congruences carried along a bijection of carriers `e` and of operation indices `eι`. -/
def transport {X Y ι κ : Type} (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → X) → X) (e : X ≃ Y) (eι : ι ≃ κ) :
    GCon X ι ar op ≃o
      GCon Y κ (fun k => ar (eι.symm k)) (fun k x => e (op (eι.symm k) (fun j => e.symm (x j)))) where
  toFun r := ⟨Setoid.comap e.symm r.1, by
    intro k x y h
    simp only [Setoid.comap_rel, Equiv.symm_apply_apply] at h ⊢
    exact r.2 _ _ _ h⟩
  invFun s := ⟨Setoid.comap e s.1, by
    intro i x y h
    obtain ⟨k, rfl⟩ := eι.symm.surjective i
    simp only [Setoid.comap_rel] at h ⊢
    have := s.2 k (fun j => e (x j)) (fun j => e (y j)) h
    simpa using this⟩
  left_inv r := Subtype.ext (Setoid.ext fun a b => by simp [Setoid.comap_rel])
  right_inv s := Subtype.ext (Setoid.ext fun a b => by simp [Setoid.comap_rel])
  map_rel_iff' := by
    intro r r'
    show Setoid.comap e.symm r.1 ≤ Setoid.comap e.symm r'.1 ↔ r.1 ≤ r'.1
    simp only [Setoid.le_def, Setoid.comap_rel]
    constructor
    · intro h a b hab
      simpa using @h (e a) (e b) (by simpa using hab)
    · intro h a b hab
      exact h hab

def conF {n : ℕ} (alg : Algebra (Fin n)) :
    Congruence alg ≃o GCon (Fin n) (Fin alg.numOps) alg.arity alg.op :=
  isoOfIff fun _ => Iff.rfl

/-- Every algebra on a finite nonempty carrier with finitely many operations has a frozen counterpart. -/
theorem frozen_of_gcon {Lat : Type} [PartialOrder Lat] {X ι : Type} [Fintype X] [Nonempty X] [Finite ι]
    (ar : ι → ℕ) (op : ∀ i, (Fin (ar i) → X) → X) (φ : Lat ≃o GCon X ι ar op) : Representable Lat := by
  let e := Fintype.equivFin X
  let eι := Finite.equivFin ι
  let alg : Algebra (Fin (Fintype.card X)) :=
    ⟨Nat.card ι, fun k => ar (eι.symm k), fun k x => e (op (eι.symm k) (fun j => e.symm (x j)))⟩
  exact ⟨Fintype.card X, Fintype.card_pos, alg, ⟨φ.trans ((transport ar op e eι).trans (conF alg).symm)⟩⟩

/-! ## Reader A -/

section A

variable {L : Type} [Lattice L] [OrderBot L]

def conA (𝔄 : ReaderA.FinAlg) : ReaderA.Con 𝔄 ≃o GCon 𝔄.carrier (Fin 𝔄.numOps) 𝔄.arity 𝔄.op :=
  isoOfIff fun _ => Iff.rfl

theorem repr_A : ReaderA.Representable L ↔ Representable L := by
  constructor
  · rintro ⟨𝔄, ⟨φ⟩⟩
    have := 𝔄.instFintype
    have := 𝔄.instNonempty
    exact frozen_of_gcon _ _ (φ.trans (conA 𝔄))
  · rintro ⟨n, hn, alg, ⟨φ⟩⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let 𝔄 : ReaderA.FinAlg :=
      { carrier := Fin n, numOps := alg.numOps, arity := alg.arity, op := alg.op }
    exact ⟨𝔄, ⟨φ.trans ((conF alg).trans (conA 𝔄).symm)⟩⟩

theorem connA (G : ReaderA.ColoredGraph L) : ReaderA.CondConnectivity G ↔ CondC G.d := by
  rw [← condC_fin]
  have haS : ∀ S : Finset (Sym2 G.V), ReaderA.aS G S = jn G.d (S : Set (Sym2 G.V)) := fun S =>
    le_antisymm
      (Finset.sup_le fun pq hpq => le_jn G.d _ (Finset.mem_coe.2 (Finset.mem_filter.1 hpq).2))
      (jn_le G.d _ fun p q h => by
        unfold ReaderA.aS
        apply Finset.le_sup (f := fun pq : G.V × G.V => G.d pq.1 pq.2) (b := (p, q))
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Finset.mem_coe.1 h⟩)
  have hG : ∀ S : Finset (Sym2 G.V), ReaderA.Gamma G S = SimpleGraph.fromRel (Rc G.d (S : Set (Sym2 G.V))) :=
    fun S => rfl
  unfold ReaderA.CondConnectivity
  simp only [haS, hG, reach_fromRel]

theorem witA :
    (∃ G : ReaderA.ColoredGraph L,
        ReaderA.CondTriangle G ∧ ReaderA.CondReflection G ∧ ReaderA.CondConnectivity G) ↔
      HasGraphWitness L := by
  constructor
  · rintro ⟨G, ht, hr, hc⟩
    have hw : IsGraphWitness G.d := (witness_iff G.d G.symm G.diag).2 ⟨ht, hr, (connA G).1 hc⟩
    exact ⟨Fintype.card G.V, Fintype.card_pos, _, witness_equiv (Fintype.equivFin G.V) G.d hw⟩
  · rintro ⟨n, hn, c, hw⟩
    have hs : ∀ p q, c p q = c q p := hw.1
    have hd : ∀ p, c p p = ⊥ := fun p => (hw.2.1 p p).2 rfl
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let G : ReaderA.ColoredGraph L := { V := Fin n, d := c, symm := hs, diag := hd }
    obtain ⟨ht, hr, hc⟩ := (witness_iff c hs hd).1 hw
    exact ⟨G, ht, hr, (connA G).2 hc⟩

end A

theorem closure_A (hF : type_of% @graph_criterion) : type_of% @ReaderA.reading_theorem_2_2 := by
  intro L _ _ _
  rw [repr_A, witA]
  exact hF L

/-! ## Reader B -/

section B

variable {L : Type} [Lattice L] [OrderBot L]

def conB (B : ReaderB.Congruence.FiniteAlgebra) :
    ReaderB.Congruence.Con B ≃o GCon B.carrier (Fin B.numOps) B.arity B.op :=
  isoOfIff fun _ => Iff.rfl

theorem repr_B : ReaderB.Congruence.Representable L ↔ Representable L := by
  constructor
  · rintro ⟨B, ⟨φ⟩⟩
    exact frozen_of_gcon _ _ (φ.trans (conB B))
  · rintro ⟨n, hn, alg, ⟨φ⟩⟩
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let B : ReaderB.Congruence.FiniteAlgebra :=
      { carrier := Fin n, numOps := alg.numOps, arity := alg.arity, op := alg.op }
    exact ⟨B, ⟨φ.trans ((conF alg).trans (conB B).symm)⟩⟩

theorem connB (G : ReaderB.Congruence.ColoredGraph L) :
    (∀ S : Finset (Sym2 G.V), S.Nonempty → ∀ p q, G.d p q ≤ G.aS S → (G.Gamma S).Reachable p q) ↔
      CondC G.d := by
  rw [← condC_fin]
  have haS : ∀ S : Finset (Sym2 G.V), G.aS S = jn G.d (S : Set (Sym2 G.V)) := fun S =>
    le_antisymm
      (Finset.sup_le fun z hz => by
        induction z using Sym2.ind with
        | h a b => exact le_jn G.d _ (Finset.mem_coe.2 hz))
      (jn_le G.d _ fun p q h => Finset.le_sup (f := G.edgeColor) (Finset.mem_coe.1 h))
  have hG : ∀ S : Finset (Sym2 G.V), G.Gamma S = SimpleGraph.fromRel (Rc G.d (S : Set (Sym2 G.V))) := by
    intro S
    show SimpleGraph.fromRel _ = SimpleGraph.fromRel _
    congr 1
    funext x y
    apply propext
    constructor
    · rintro ⟨p, q, h, f, hf, h1, h2⟩; exact ⟨p, q, h, f, hf, h1.symm, h2.symm⟩
    · rintro ⟨p, q, h, f, hf, h1, h2⟩; exact ⟨p, q, h, f, hf, h1.symm, h2.symm⟩
  simp only [haS, hG, reach_fromRel]

theorem witB :
    (∃ G : ReaderB.Congruence.ColoredGraph L, G.Criterion) ↔ HasGraphWitness L := by
  classical
  constructor
  · rintro ⟨G, hc⟩
    have hw : IsGraphWitness G.d := (witness_iff G.d G.symm G.diag).2
      ⟨⟨hc.nonzero, hc.triangle⟩, hc.reflection, (connB G).1 hc.connectivity⟩
    exact ⟨Fintype.card G.V, Fintype.card_pos, _, witness_equiv (Fintype.equivFin G.V) G.d hw⟩
  · rintro ⟨n, hn, c, hw⟩
    have hs : ∀ p q, c p q = c q p := hw.1
    have hd : ∀ p, c p p = ⊥ := fun p => (hw.2.1 p p).2 rfl
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let G : ReaderB.Congruence.ColoredGraph L := { V := Fin n, d := c, symm := hs, diag := hd }
    obtain ⟨⟨h0, ht⟩, hr, hc⟩ := (witness_iff c hs hd).1 hw
    exact ⟨G, ⟨h0, ht, hr, (connB G).2 hc⟩⟩

end B

theorem closure_B (hF : type_of% @graph_criterion) : type_of% @ReaderB.Congruence.readingGraphCriterion := by
  intro L _ _ _ _
  have := Fintype.ofFinite L
  rw [repr_B, witB]
  exact hF L

/-! ## Reader C -/

section C

variable {L : Type} [Lattice L] [OrderBot L]

def conC (X : ReaderC.FinAlg) : ReaderC.ConSet X ≃o GCon X.A X.ι X.ar X.op :=
  isoOfIff fun _ => Iff.rfl

theorem repr_C : ReaderC.Representable L ↔ Representable L := by
  constructor
  · rintro ⟨X, ⟨φ⟩⟩
    have := X.ne
    have := X.fin
    have := X.fι
    have := Fintype.ofFinite X.A
    exact frozen_of_gcon _ _ (φ.trans (conC X))
  · rintro ⟨n, hn, alg, ⟨φ⟩⟩
    let X : ReaderC.FinAlg :=
      ⟨Fin n, ⟨⟨0, hn⟩⟩, inferInstance, Fin alg.numOps, inferInstance, alg.arity, alg.op⟩
    exact ⟨X, ⟨φ.trans ((conF alg).trans (conC X).symm)⟩⟩

theorem connC {V : Type} [Fintype V] (d : V → V → L) : ReaderC.CondIII d ↔ CondC d := by
  classical
  have haS : ∀ S : Set (Sym2 V), ReaderC.aS d S = jn d S := fun S =>
    le_antisymm
      (Finset.sup_le fun pq hpq => le_jn d _ (Finset.mem_filter.1 hpq).2)
      (jn_le d _ fun p q h => by
        classical
        unfold ReaderC.aS
        apply Finset.le_sup (f := fun pq : V × V => d pq.1 pq.2) (b := (p, q))
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, h⟩)
  have hG : ∀ S : Set (Sym2 V), ReaderC.Gamma d S = Rc d S := by
    intro S
    funext x y
    apply propext
    constructor
    · rintro ⟨p, q, h, f, hf, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact ⟨p, q, h, f, hf, h1, h2⟩
      · exact ⟨q, p, by rw [Sym2.eq_swap]; exact h, f, hf, h1, h2⟩
    · rintro ⟨p, q, h, f, hf, h1, h2⟩
      exact ⟨p, q, h, f, hf, Or.inl ⟨h1, h2⟩⟩
  unfold ReaderC.CondIII
  simp only [haS, hG, rtg_iff_eqvGen _ (Rc_symm d _)]
  rfl

theorem witC :
    (∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (d : V → V → L),
        ReaderC.IsLColored d ∧ ReaderC.CondI d ∧ ReaderC.CondII d ∧ ReaderC.CondIII d) ↔
      HasGraphWitness L := by
  constructor
  · rintro ⟨V, _, _, d, ⟨hs, hd⟩, hI, hII, hIII⟩
    have hw : IsGraphWitness d := (witness_iff d hs hd).2 ⟨hI, hII, (connC d).1 hIII⟩
    exact ⟨Fintype.card V, Fintype.card_pos, _, witness_equiv (Fintype.equivFin V) d hw⟩
  · rintro ⟨n, hn, c, hw⟩
    have hs : ∀ p q, c p q = c q p := hw.1
    have hd : ∀ p, c p p = ⊥ := fun p => (hw.2.1 p p).2 rfl
    obtain ⟨hI, hII, hIII⟩ := (witness_iff c hs hd).1 hw
    exact ⟨Fin n, inferInstance, ⟨⟨0, hn⟩⟩, c, ⟨hs, hd⟩, hI, hII, (connC c).2 hIII⟩

end C

theorem closure_C (hF : type_of% @graph_criterion) : type_of% @ReaderC.reading_graph_criterion := by
  intro L _ _ _ _
  rw [repr_C, witC]
  exact hF L

end TargetO.Congruence

#print axioms TargetO.Congruence.closure_A
#print axioms TargetO.Congruence.closure_B
#print axioms TargetO.Congruence.closure_C
