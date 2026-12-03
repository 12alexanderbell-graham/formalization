import Closure.CHObstruction

/-!
# `BridgeB`: the frozen class transported to reader B's structures

Proves `ClosureCHObstruction.BridgeB` (stated in `Closure.CHObstruction`, section 4) outright,
and with it the four reader-B readings from the frozen `OAI.CHObstruction.main`
(`closure_B_readingMain_outright`, `closure_B_readingInParticular_outright`,
`closure_B_readingTargetFailsCountable_outright`, `closure_B_readingTargetFailsAll_outright`).

Plan.
1. `#ZFSet.{u} = #Ordinal.{u}` (`mk_ZFSet`): `Ordinal.toZFSet` is injective; conversely
   `x ↦ ⟨succ (rank x), x⟩` injects `ZFSet.{u}` into `Σ o, V_ o`, whose cardinal is at most
   `#Ordinal * sup_o #(V_ o) ≤ univ * univ = univ` (each `V_ o` is a small set).
   Fix a bijection `eZO : ZFSet.{u} ≃ Ordinal.{u}`.
2. Carrier transport: `domOf x = eZO '' x` and `zOf D` (the ZF set `eZO⁻¹ '' D`, for small `D`);
   `toB : RelModel L → ReaderB.Str (tauB L)` and `ofB` back, inverse to each other
   (`ofB_toB`, `toB_ofB`).
3. `C = {S | K.objects (ofB S)}`, `le S T = K.strong (ofB S) (ofB T)`. Isomorphisms
   (`isoOfB`, `isIso_ofB`) and substructures (`isSub_iff`) translate; a union of a chain is
   unique (`isUnion_unique`), so reader B's union `U` is `ofB`-equal to the frozen
   `chain_union` witness (`chainB`); the image clause `le_iso` comes from the frozen
   `iso_strong` (`leIsoB`); LS with `θ ↦ lift θ` (`lsB`, cardinal bookkeeping `card_toB`,
   `setCard_eq`, `card_ofB`, `tauB_card`). Assembled in `aecB`; categoricity and two
   nonisomorphic models in `categoricalB`, `twoNonIsoB`.
-/

noncomputable section
namespace ClosureCHObstruction
open Cardinal Ordinal Order
open OAI.CHObstruction
universe u

theorem mk_ZFSet_le : #ZFSet.{u} ≤ Cardinal.univ.{u, u+1} := by
  let g : ZFSet.{u} → Σ o : Ordinal.{u}, ↥(ZFSet.vonNeumann o) :=
    fun x => ⟨succ (ZFSet.rank x), ⟨x, ZFSet.mem_vonNeumann_succ x⟩⟩
  have hg : Function.Injective g := by
    exact Function.LeftInverse.injective (g := fun p => (p.2 : ZFSet.{u})) (fun x => rfl)
  refine (mk_le_of_injective hg).trans ?_
  rw [mk_sigma]
  refine (sum_le_mk_mul_iSup _).trans ?_
  have h1 : (⨆ o : Ordinal.{u}, #↥(ZFSet.vonNeumann o)) ≤ Cardinal.univ.{u, u+1} := by
    refine ciSup_le' fun o => ?_
    rw [ZFSet.cardinalMk_coe_sort]
    exact (lift_lt_univ _).le
  calc #Ordinal.{u} * (⨆ o : Ordinal.{u}, #↥(ZFSet.vonNeumann o))
      ≤ Cardinal.univ.{u, u+1} * Cardinal.univ.{u, u+1} := by
        rw [mk_ordinal]; exact mul_le_mul_right h1 _
    _ = Cardinal.univ.{u, u+1} := mul_eq_self aleph0_lt_univ.le

theorem mk_ZFSet : #ZFSet.{u} = #Ordinal.{u} := by
  refine le_antisymm (mk_ordinal.symm ▸ mk_ZFSet_le) ?_
  exact mk_le_of_injective Ordinal.toZFSet_injective


/-- A fixed bijection between the ZF sets and the ordinals of universe `u`. -/
def eZO : ZFSet.{u} ≃ Ordinal.{u} := Classical.choice (Cardinal.eq.1 mk_ZFSet.{u})

/-- The image of a ZF set under `eZO`. -/
def domOf (x : ZFSet.{u}) : Set Ordinal.{u} := Set.range (fun y : ↥x => eZO y.1)

theorem mem_domOf {x : ZFSet.{u}} {o : Ordinal.{u}} : o ∈ domOf x ↔ eZO.symm o ∈ x := by
  constructor
  · rintro ⟨y, rfl⟩; simp
  · intro h; exact ⟨⟨_, h⟩, by simp⟩

instance small_domOf (x : ZFSet.{u}) : Small.{u} (domOf x) := by
  unfold domOf; infer_instance

def dEquiv (x : ZFSet.{u}) : ↥(domOf x) ≃ ↥x where
  toFun o := ⟨eZO.symm o.1, mem_domOf.1 o.2⟩
  invFun y := ⟨eZO y.1, mem_domOf.2 (by simp)⟩
  left_inv o := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

/-- The ZF set whose image under `eZO` is a small set of ordinals. -/
def zOf (D : Set Ordinal.{u}) (h : Small.{u} D) : ZFSet.{u} :=
  haveI := h; ZFSet.range (fun o : D => eZO.symm o.1)

theorem mem_zOf {D : Set Ordinal.{u}} {h : Small.{u} D} {y : ZFSet.{u}} :
    y ∈ zOf D h ↔ eZO y ∈ D := by
  unfold zOf
  rw [ZFSet.mem_range]
  constructor
  · rintro ⟨o, rfl⟩; simp
  · intro hy; exact ⟨⟨_, hy⟩, by simp⟩

def zEquiv (D : Set Ordinal.{u}) (h : Small.{u} D) : ↥(zOf D h) ≃ D where
  toFun y := ⟨eZO y.1, mem_zOf.1 y.2⟩
  invFun o := ⟨eZO.symm o.1, mem_zOf.2 (by simp)⟩
  left_inv y := Subtype.ext (by simp)
  right_inv o := Subtype.ext (by simp)

theorem tuple_congr {α : Type*} {p : α → Prop} {n : ℕ} (P : (Fin n → Subtype p) → Prop)
    {a b : Fin n → Subtype p} (h : ∀ i, (a i).1 = (b i).1) : P a ↔ P b := by
  rw [show a = b from funext fun i => Subtype.ext (h i)]

section ReaderBBridge

variable {L : ℕ → Type}

theorem relModel_ext {M N : RelModel.{u} L} (h : M.carrier = N.carrier)
    (hr : ∀ n (r : L n) (a : Fin n → M.carrier),
      M.rel n r a ↔ N.rel n r (fun i => ⟨(a i).1, h ▸ (a i).2⟩)) : M = N := by
  cases M with
  | mk c r =>
    cases N with
    | mk c' r' =>
      simp only at h
      subst h
      simp only [RelModel.mk.injEq, heq_eq_eq, true_and]
      funext n s a
      exact propext (hr n s a)

theorem str_ext {τ : ReaderB.Lang.{u}} {S T : ReaderB.Str τ} (h : S.dom = T.dom)
    (hr : ∀ s (t : Fin (τ.arity s) → S.dom),
      S.rel s t ↔ T.rel s (fun i => ⟨(t i).1, h ▸ (t i).2⟩)) : S = T := by
  cases S with
  | mk d sm r =>
    cases T with
    | mk d' sm' r' =>
      simp only at h
      subst h
      simp only [ReaderB.Str.mk.injEq, heq_eq_eq, true_and]
      funext s t
      exact propext (hr s t)

/-- A frozen model as a reader-B structure (carrier moved along `eZO`). -/
def toB (M : RelModel.{u} L) : ReaderB.Str (tauB.{u} L) where
  dom := domOf M.carrier
  small := inferInstance
  rel s t := M.rel s.down.1 s.down.2 (fun i => dEquiv M.carrier (t i))

/-- A reader-B structure as a frozen model. -/
def ofB (S : ReaderB.Str (tauB.{u} L)) : RelModel.{u} L where
  carrier := zOf S.dom S.small
  rel n r a := S.rel ⟨⟨n, r⟩⟩ (fun i => zEquiv S.dom S.small (a i))

theorem ofB_toB (M : RelModel.{u} L) : ofB (toB M) = M := by
  have hc : (ofB (toB M)).carrier = M.carrier := by
    ext y
    rw [show (ofB (toB M)).carrier = zOf (domOf M.carrier) (small_domOf _) from rfl, mem_zOf,
      mem_domOf, Equiv.symm_apply_apply]
  refine relModel_ext hc fun n r a => ?_
  exact tuple_congr (P := M.rel n r) (a := fun i => dEquiv _ (zEquiv _ _ (a i)))
    fun i => by simp [dEquiv, zEquiv]

theorem toB_ofB (S : ReaderB.Str (tauB.{u} L)) : toB (ofB S) = S := by
  have hd : (toB (ofB S)).dom = S.dom := by
    ext o
    rw [show (toB (ofB S)).dom = domOf (zOf S.dom S.small) from rfl, mem_domOf, mem_zOf,
      Equiv.apply_symm_apply]
  refine str_ext hd fun s t => ?_
  obtain ⟨⟨n, r⟩⟩ := s
  exact tuple_congr (P := S.rel ⟨⟨n, r⟩⟩) (a := fun i => zEquiv _ _ (dEquiv _ (t i)))
    fun i => by simp [dEquiv, zEquiv]


theorem ofB_injective {S T : ReaderB.Str (tauB.{u} L)} (h : ofB S = ofB T) : S = T := by
  have := congrArg toB h
  rwa [toB_ofB, toB_ofB] at this

/-- A reader-B isomorphism gives a frozen isomorphism. -/
def isoOfB {S T : ReaderB.Str (tauB.{u} L)} (f : S.dom ≃ T.dom) (hf : ReaderB.IsIso S T f) :
    RelModel.Iso (ofB S) (ofB T) where
  toEquiv := (zEquiv S.dom S.small).trans (f.trans (zEquiv T.dom T.small).symm)
  map_rel n r _ := (hf ⟨⟨n, r⟩⟩ _).trans
    (tuple_congr (P := T.rel ⟨⟨n, r⟩⟩)
      fun _ => congrArg Subtype.val ((zEquiv T.dom T.small).apply_symm_apply _).symm)

theorem isIso_ofB {S T : ReaderB.Str (tauB.{u} L)} (g : RelModel.Iso (ofB S) (ofB T)) :
    ReaderB.Iso S T := by
  refine ⟨(zEquiv S.dom S.small).symm.trans (g.toEquiv.trans (zEquiv T.dom T.small)), ?_⟩
  intro s t
  obtain ⟨⟨n, r⟩⟩ := s
  have h := g.map_rel n r (fun i => (zEquiv S.dom S.small).symm (t i))
  refine (tuple_congr (P := S.rel ⟨⟨n, r⟩⟩) fun i => ?_).trans (h.trans
    (tuple_congr (P := T.rel ⟨⟨n, r⟩⟩) fun i => rfl))
  simp

theorem isSub_iff {S T : ReaderB.Str (tauB.{u} L)} :
    ReaderB.IsSub S T ↔ RelModel.IsSubstructure (ofB S) (ofB T) := by
  constructor
  · rintro ⟨h, hr⟩
    exact ⟨fun y hy => mem_zOf.2 (h (mem_zOf.1 hy)), fun n r a => hr ⟨⟨n, r⟩⟩ _⟩
  · rintro ⟨h, hr⟩
    have hsub : S.dom ⊆ T.dom := fun o ho => by
      have := h (mem_zOf.2 (by simpa using ho) : eZO.symm o ∈ (ofB S).carrier)
      simpa using mem_zOf.1 this
    refine ⟨hsub, fun s t => ?_⟩
    obtain ⟨⟨n, r⟩⟩ := s
    have h' := hr n r (fun i => (zEquiv S.dom S.small).symm (t i))
    refine (tuple_congr (P := S.rel ⟨⟨n, r⟩⟩) fun i => ?_).trans (h'.trans
      (tuple_congr (P := T.rel ⟨⟨n, r⟩⟩) fun i => ?_))
    · simp
    · simp [zEquiv]

/-- Two unions of the same directed family of frozen models are equal. -/
theorem isUnion_unique {ι : Type u} [Nonempty ι] [LinearOrder ι] (F : ι → RelModel.{u} L)
    (hmono : ∀ i j, i ≤ j → (F i).carrier ⊆ (F j).carrier) {U V : RelModel.{u} L}
    (hU : RelModel.IsUnion F U) (hV : RelModel.IsUnion F V) : U = V := by
  have hc : U.carrier = V.carrier := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, hi⟩ := hU.2 ⟨y, hy⟩
      exact (hV.1 i).subset hi
    · intro hy
      obtain ⟨i, hi⟩ := hV.2 ⟨y, hy⟩
      exact (hU.1 i).subset hi
  refine relModel_ext hc fun n r a => ?_
  choose idx hidx using fun k => hU.2 (a k)
  obtain ⟨m, hm⟩ := Finite.exists_le idx
  let b : Fin n → (F m).carrier := fun k => ⟨(a k).1, hmono _ _ (hm k) (hidx k)⟩
  exact (tuple_congr (P := U.rel n r) (b := fun k => ⟨(b k).1, (hU.1 m).subset (b k).2⟩)
    fun k => rfl).trans (((hU.1 m).restrict n r b).symm.trans
      (((hV.1 m).restrict n r b).trans (tuple_congr (P := V.rel n r) fun k => rfl)))

theorem card_toB (M : RelModel.{u} L) : (toB M).card = Cardinal.lift.{u+1} M.carrier.card := by
  show #(domOf M.carrier) = _
  rw [Cardinal.mk_congr (dEquiv M.carrier), ZFSet.cardinalMk_coe_sort]

theorem setCard_eq (B : Set Ordinal.{u}) (h : Small.{u} B) :
    ReaderB.setCard B = Cardinal.lift.{u+1} (zOf B h).card := by
  unfold ReaderB.setCard
  rw [← Cardinal.mk_congr (zEquiv B h), ZFSet.cardinalMk_coe_sort]

theorem card_ofB (S : ReaderB.Str (tauB.{u} L)) :
    S.card = Cardinal.lift.{u+1} (ofB S).carrier.card :=
  setCard_eq S.dom S.small

theorem tauB_card : (tauB.{u} L).card = Cardinal.lift.{u+1} #(Σ n, L n) :=
  Cardinal.mk_uLift _


variable {K : ClassData.{u} L}

/-- Reader B's `le_iso` (image structure `M'` inside `N'`) from the frozen `iso_strong`. -/
theorem leIsoB (hK : K.IsAEC) (M N N' M' : ReaderB.Str (tauB.{u} L)) (f : N.dom ≃ N'.dom)
    (hf : ReaderB.IsIso N N' f) (hle : K.strong (ofB M) (ofB N)) (hsub : ReaderB.IsSub M' N')
    (hdom : M'.dom = {x | ∃ y : N.dom, y.1 ∈ M.dom ∧ (f y).1 = x}) :
    K.strong (ofB M') (ofB N') := by
  let F := isoOfB f hf
  have hMN := hK.substructure hle
  have hS' := isSub_iff.1 hsub
  have hF : ∀ y : (ofB N).carrier,
      eZO (F.toEquiv y).1 = (f (zEquiv N.dom N.small y)).1 := fun y =>
    eZO.apply_symm_apply _
  let g : (ofB M).carrier → (ofB M').carrier := fun x =>
    ⟨(F.toEquiv ⟨x.1, hMN.subset x.2⟩).1, by
      show _ ∈ zOf M'.dom M'.small
      rw [mem_zOf, hF, hdom]
      exact ⟨_, mem_zOf.1 x.2, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h0 : (F.toEquiv ⟨x.1, hMN.subset x.2⟩).1 = (F.toEquiv ⟨y.1, hMN.subset y.2⟩).1 :=
        congrArg (fun z : (ofB M').carrier => z.1) hxy
      have h1 := F.toEquiv.injective (Subtype.ext h0)
      exact Subtype.ext (congrArg (fun z : (ofB N).carrier => z.1) h1)
    · intro z
      have hz : eZO z.1 ∈ M'.dom := mem_zOf.1 z.2
      rw [hdom] at hz
      obtain ⟨y, hyM, hyz⟩ := hz
      refine ⟨⟨eZO.symm y.1, mem_zOf.2 (by simpa using hyM)⟩, Subtype.ext ?_⟩
      apply eZO.injective
      show eZO (F.toEquiv _).1 = _
      rw [hF, ← hyz]
      congr 2
      exact Subtype.ext (eZO.apply_symm_apply _)
  let E : RelModel.Iso (ofB M) (ofB M') :=
    { toEquiv := Equiv.ofBijective g hg
      map_rel := fun n r a =>
        (hMN.restrict n r a).trans ((F.map_rel n r _).trans (hS'.restrict n r (g ∘ a)).symm) }
  exact hK.iso_strong hle E F (fun _ => rfl)

theorem chainB (hK : K.IsAEC) (γ : Ordinal.{u}) (hγ : γ ≠ 0)
    (M : γ.ToType → ReaderB.Str (tauB.{u} L))
    (hle : ∀ i j, i ≤ j → K.strong (ofB (M i)) (ofB (M j))) (U : ReaderB.Str (tauB.{u} L))
    (hdom : U.dom = ⋃ i, (M i).dom) (hsub : ∀ i, ReaderB.IsSub (M i) U) :
    K.objects (ofB U) ∧ (∀ i, K.strong (ofB (M i)) (ofB U)) ∧
      (∀ N, K.objects N → (∀ i, K.strong (ofB (M i)) N) → K.strong (ofB U) N) := by
  have : Nonempty γ.ToType := Ordinal.nonempty_toType_iff.2 hγ
  obtain ⟨U', hU', hunion, hstrong, hsmooth⟩ := hK.chain_union γ hγ (fun i => ofB (M i))
    (fun i => (hK.strong_objects (hle i i le_rfl)).1) hle
  have hcov : RelModel.IsUnion (fun i => ofB (M i)) (ofB U) := by
    refine ⟨fun i => isSub_iff.1 (hsub i), fun x => ?_⟩
    have hx : eZO x.1 ∈ U.dom := mem_zOf.1 x.2
    rw [hdom, Set.mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact ⟨i, mem_zOf.2 hi⟩
  have heq : ofB U = U' := isUnion_unique (fun i => ofB (M i))
    (fun i j h => (hK.substructure (hle i j h)).subset) hcov hunion
  rw [heq]
  exact ⟨hU', hstrong, hsmooth⟩

theorem lsB {θ : Cardinal.{u}} (h : K.LSBound θ) :
    Cardinal.lift.{u+1} θ ∈ ReaderB.LSSet {S : ReaderB.Str (tauB.{u} L) | K.objects (ofB S)}
      (fun S T => K.strong (ofB S) (ofB T)) := by
  have h0 : ℵ₀ ≤ Cardinal.lift.{u+1} θ := by
    simpa using Cardinal.lift_le.{u+1}.2 h.1
  refine ⟨h0, ?_, ?_⟩
  · rw [tauB_card]
    refine add_le_of_le h0 ?_ h0
    simpa using Cardinal.lift_le.{u+1}.2 h.2.1
  · intro M hM B hB
    have : Small.{u} M.dom := M.small
    have hBs : Small.{u} B := small_subset hB
    obtain ⟨N, -, hs, hAN, hc⟩ := h.2.2 (ofB M) hM (zOf B hBs)
      (fun y hy => mem_zOf.2 (hB (mem_zOf.1 hy)))
    refine ⟨toB N, show K.strong (ofB (toB N)) (ofB M) by rw [ofB_toB]; exact hs, ?_, ?_⟩
    · intro o ho
      exact mem_domOf.2 (hAN (mem_zOf.2 (by simpa using ho)))
    · rw [card_toB, setCard_eq B hBs, ← Cardinal.lift_add]
      exact Cardinal.lift_le.2 hc


/-- The frozen class transported to reader B's structures. -/
theorem aecB (hK : K.IsAEC) :
    ReaderB.IsAEC {S : ReaderB.Str (tauB.{u} L) | K.objects (ofB S)}
      (fun S T => K.strong (ofB S) (ofB T)) where
  le_mem _ _ h := hK.strong_objects h
  refl _ h := hK.refl h
  trans _ _ _ h1 h2 := hK.trans h1 h2
  antisymm _ _ h1 h2 := ofB_injective (hK.antisymm h1 h2)
  iso_closed _ h _ f hf := hK.iso_objects h ⟨isoOfB f hf⟩
  le_sub _ _ h := isSub_iff.2 (hK.substructure h)
  le_iso M N N' M' f hf hle hsub hdom := leIsoB hK M N N' M' f hf hle hsub hdom
  coherence _ _ _ h0 h1 h2 := hK.coherence (isSub_iff.1 h0) h1 h2
  union_mem γ hγ M hle U hdom hsub := (chainB hK γ hγ M hle U hdom hsub).1
  union_le γ hγ M hle U hdom hsub := (chainB hK γ hγ M hle U hdom hsub).2.1
  smooth γ hγ M hle U hdom hsub N hN hMN := (chainB hK γ hγ M hle U hdom hsub).2.2 _ hN hMN
  ls := by
    obtain ⟨θ, hθ⟩ := hK.downward
    exact ⟨_, lsB hθ⟩

theorem categoricalB {μ : Cardinal.{u}} (h : K.Categorical μ) :
    ReaderB.Categorical {S : ReaderB.Str (tauB.{u} L) | K.objects (ofB S)}
      (Cardinal.lift.{u+1} μ) := by
  obtain ⟨⟨M, hM, hMc⟩, huniq⟩ := h
  refine ⟨⟨toB M, show K.objects (ofB (toB M)) by rw [ofB_toB]; exact hM,
    by rw [card_toB, hMc]⟩, fun S hS T hT hSc hTc => ?_⟩
  rw [card_ofB, Cardinal.lift_inj] at hSc hTc
  exact isIso_ofB (huniq _ _ hS hT hSc hTc).some

theorem twoNonIsoB {μ : Cardinal.{u}} (h : K.TwoModels μ) :
    ReaderB.TwoNonIso {S : ReaderB.Str (tauB.{u} L) | K.objects (ofB S)}
      (Cardinal.lift.{u+1} μ) := by
  obtain ⟨M, N, hM, hN, hMc, hNc, hni⟩ := h
  refine ⟨toB M, show K.objects (ofB (toB M)) by rw [ofB_toB]; exact hM,
    toB N, show K.objects (ofB (toB N)) by rw [ofB_toB]; exact hN,
    by rw [card_toB, hMc], by rw [card_toB, hNc], fun ⟨f, hf⟩ => hni ?_⟩
  have g := isoOfB f hf
  rw [ofB_toB, ofB_toB] at g
  exact ⟨g⟩

end ReaderBBridge

theorem bridgeB : BridgeB.{u} := fun _ _ hK =>
  ⟨_, _, aecB hK, fun h => by simpa using lsB h, fun _ h => categoricalB h,
    fun _ h => twoNonIsoB h⟩

theorem closure_B_readingMain_outright : type_of% @ReaderB.readingMain.{u} :=
  closure_B_readingMain_of_bridge bridgeB

theorem closure_B_readingInParticular_outright : type_of% @ReaderB.readingInParticular.{u} :=
  closure_B_readingInParticular_of_bridge bridgeB

theorem closure_B_readingTargetFailsCountable_outright :
    type_of% @ReaderB.readingTargetFailsCountable.{u} :=
  closure_B_readingTargetFailsCountable_of_bridge bridgeB

theorem closure_B_readingTargetFailsAll_outright :
    type_of% @ReaderB.readingTargetFailsAll.{u} :=
  closure_B_readingTargetFailsAll_of_bridge bridgeB

end ClosureCHObstruction
end

#print axioms ClosureCHObstruction.bridgeB
#print axioms ClosureCHObstruction.closure_B_readingMain_outright
#print axioms ClosureCHObstruction.closure_B_readingInParticular_outright
#print axioms ClosureCHObstruction.closure_B_readingTargetFailsCountable_outright
#print axioms ClosureCHObstruction.closure_B_readingTargetFailsAll_outright
