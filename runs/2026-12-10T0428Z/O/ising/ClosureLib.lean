import Readings.ising
import OAI.Probability.FreeIsing.Main
-- Run 2026-12-10T0428Z: verbatim copy of runs/2026-12-02T2228Z/O/ising/closure/Closure.lean with the challenge import replaced by OpenAI's library module.

/-!
# Closure of family `ising` (challenge `FreeIsing`, statement
`OAI.Problem367.free_ising_factor_iff_threshold`), run 2026-12-02T2228Z, target O

All three readers model the tree differently from the frozen statement (frozen: reduced words over
`Fin d`, adjacency = appending a letter). Everything except the tree isomorphism is bridged here
in Lean, sorry-free:

* `W d`: the frozen `treeAdj` as a `SimpleGraph`; `autOfIso`/`isoOfAut`: `TreeAut d ≃ (W d ≃g W d)`.
* `fiid_R_to_F`, `fiid_F_to_R`: for ANY graph isomorphism `e : G ≃g W d`, any spin type `S` with a
  measurable equivalence `S ≃ᵐ IsingSpin`, and any label law whose push-forward to/from
  `uniform01` is right, a reader factor of IID (a.e. equivariance for each fixed automorphism)
  gives a frozen one and conversely (automorphisms conjugated by `e`; labels transported by
  `map_reindex`, a reindexing lemma for `Measure.infinitePi`).
* Labels: `map_val_volume_I` (`volume` on `unitInterval` pushed by `Subtype.val` is `uniform01`)
  and `map_proj_uniform01` (`uniform01` pushed by `Set.projIcc 0 1` is `volume` on `unitInterval`).
  Reader C's `unif` is literally `uniform01`.
* Spins: `spA : {s : ℤ // s = -1 ∨ s = 1} ≃ᵐ IsingSpin`, `spB : ℤˣ ≃ᵐ IsingSpin`,
  `spC : Bool ≃ᵐ IsingSpin`.
* Marginals: `marg_iff` (reader cylinder law on connected `D` ↔ frozen `HasFreeIsingLaw` of the
  transported measure), using `iso_induce_connected` + `connectedFinset_iff` (frozen
  `ConnectedFinset` = induced subgraph connected), `prod_edges` (unordered edges `D.sym2 ∩ E(G)` ↔
  frozen ordered `inducedEdges`), `prod_double` (Reader C's double product over ordered adjacent
  pairs with exponent `1/2` = product over `inducedEdges`), `edgeA`/`edgeB`/`sgnC` (the edge weight
  `(1 + θ η_u η_v)/2` = frozen `(1 + (if η_u = η_v then θ else -θ))/2`), `B_isFreeIsing_iff`
  (Reader B's `toReal` form ↔ `ofReal` form).
* Uniqueness of the law from connected cylinders: `ext_of_connected_cyl` (any connected graph,
  finite spin set; via `exists_hull` and the measurable-cylinder π-system), used for the positive
  direction of Readers B and C (their `μ` is given) and for `B_unique`.
* Threshold: `threshold_eq : (d - 1)^(-(1/2)) = 1 / √(d - 1)`.

## The missing bridges (exact statements, as Props `BridgeA`, `BridgeB`, `BridgeC`)

* `BridgeA`: every `G : SimpleGraph V` with `G.IsTree` and `(G.neighborSet v).encard = d` for all
  `v` (`d ≥ 3`) is isomorphic to `W d`.  `BridgeB`: the same with `Cardinal.mk (G.neighborSet v) = d`.
  Missing fact: uniqueness of the `d`-regular tree up to isomorphism. Mathlib has no such lemma.
  Construction to formalize: fix a root `r` and, at every vertex `x`, a bijection
  `Fin d ≃ G.neighborSet x` swapped so that the incoming letter points to the parent; map a reduced
  word to the endpoint of the walk it spells (`List.foldl`); surjectivity by induction along a
  path from `r` (`Walk.IsPath`), injectivity from uniqueness of paths in an acyclic graph
  (`IsAcyclic.path_unique`) plus "a non-backtracking walk in an acyclic graph is a path" (absent
  from Mathlib); adjacency is preserved both ways because the `d` neighbours of the image of `w`
  are the images of `w ++ [c]` (`c ≠ last w`) and of `w.dropLast`.
* `BridgeC`: `ReaderC.tree d ≃g W d` for Reader C's Cayley graph of `Monoid.CoprodI` of `d` copies
  of `ℤ/2` with left multiplication by generators. Missing fact: the normal form of
  `Monoid.CoprodI` (`Monoid.CoprodI.Word.equiv`) specialised to `ℤ/2` factors is a reduced word over
  `Fin d`, and left multiplication by `s_a` prepends/cancels `a` (frozen adjacency appends at the
  END, so the isomorphism is word reversal). Mathlib has the normal form (`CoprodI.Word`,
  `Word.equivPair`) but not this specialisation.

## Per reader theorem

Reader A (`G` any `SimpleGraph` tree, all degrees `d` via `encard`):
* `readingMain` — closed modulo `BridgeA`: `closure_A_readingMain` (from `A_iff` +
  `free_ising_factor_iff_threshold` + `threshold_eq`).
* `readingPositive` — closed modulo `BridgeA`: `closure_A_readingPositive`.
* `readingStrictConverse` — closed modulo `BridgeA`: `closure_A_readingStrictConverse`.
* `readingEveryInput` — open, NO FROZEN STATEMENT: the frozen `IsFactorOfIID` only has
  `∀ g, ∀ᵐ U, Φ (g U) = g (Φ U)` (null set depending on `g`); the paper's last sentence (one factor
  commuting with every automorphism on every input) is not derivable from it (the automorphism
  group is uncountable, so the null sets cannot be united).
Reader B (`G` any tree with `Cardinal.mk` degrees `d`, `μ` given by its connected marginals):
* `readingMain`, `readingPositive`, `readingConverse` — closed modulo `BridgeB`
  (`closure_B_readingMain`, `closure_B_readingPositive`, `closure_B_readingConverse`).
* `readingFreeIsingExists` — uniqueness proved unconditionally (`B_unique`, from `G.Connected`);
  existence closed modulo `BridgeB` for `tanh β ≤ (d-1)^(-1/2)`
  (`closure_B_readingFreeIsingExists_below`, the frozen positive direction exhibits the law);
  existence above the threshold has NO FROZEN STATEMENT (it is the broadcast / Kolmogorov
  construction, which the frozen theorem does not provide).
* `readingEverywhere` — open, NO FROZEN STATEMENT (same as Reader A's `readingEveryInput`).
Reader C (Cayley graph of `(ℤ/2)^{*d}`, `Bool` spins, labels in `ℝ` with `unif`):
* `reading_equivalence`, `reading_positive`, `reading_converse` — closed modulo `BridgeC`
  (`closure_C_reading_equivalence`, `closure_C_reading_positive`, `closure_C_reading_converse`).
* `reading_pointwise_equivariant` — open, NO FROZEN STATEMENT (as above).

No definitional gap was found: every reader definition (spins, label law, factor of IID with
a.e. equivariance per fixed automorphism, connected-cylinder marginals, edge weights, threshold)
is proved equivalent to the frozen one along any graph isomorphism.
-/


namespace ClosureIsing

open MeasureTheory OAI.Problem367

noncomputable section

/-! ### The frozen tree as a `SimpleGraph` -/

lemma treeAdj_symm {d : ℕ} {u v : TreeVertex d} (h : treeAdj u v) : treeAdj v u := by
  rcases h with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma treeAdj_len {d : ℕ} {u v : TreeVertex d} (h : treeAdj u v) :
    u.1.length ≠ v.1.length := by
  rcases h with ⟨c, h⟩ | ⟨c, h⟩ <;> simp [h]

/-- The frozen tree, as a simple graph. -/
def W (d : ℕ) : SimpleGraph (TreeVertex d) where
  Adj := treeAdj
  symm := ⟨fun _ _ h => treeAdj_symm h⟩
  loopless := ⟨fun _ h => treeAdj_len h rfl⟩

def autOfIso {d : ℕ} (g : W d ≃g W d) : TreeAut d := ⟨g.toEquiv, fun _ _ => g.map_adj_iff⟩

def isoOfAut {d : ℕ} (g : TreeAut d) : W d ≃g W d := ⟨g.toEquiv, fun {_ _} => g.map_adj _ _⟩

@[simp] lemma isoOfAut_apply {d : ℕ} (g : TreeAut d) (x : TreeVertex d) :
    isoOfAut g x = g.toEquiv x := rfl

@[simp] lemma isoOfAut_symm_apply {d : ℕ} (g : TreeAut d) (x : TreeVertex d) :
    (isoOfAut g).symm x = g.toEquiv.symm x := rfl

@[simp] lemma autOfIso_apply {d : ℕ} (g : W d ≃g W d) (x : TreeVertex d) :
    (autOfIso g).toEquiv x = g x := rfl

@[simp] lemma autOfIso_symm_apply {d : ℕ} (g : W d ≃g W d) (x : TreeVertex d) :
    (autOfIso g).toEquiv.symm x = g.symm x := rfl

lemma mem_inducedEdges {d : ℕ} (D' : Finset (TreeVertex d)) (p : TreeVertex d × TreeVertex d) :
    p ∈ inducedEdges D' ↔
      (p.1 ∈ D' ∧ p.2 ∈ D') ∧ treeAdj p.1 p.2 ∧ p.1.1.length < p.2.1.length := by
  classical
  unfold inducedEdges
  rw [Finset.mem_filter, show D'.product D' = D' ×ˢ D' from rfl, Finset.mem_product]

lemma iso_toEquiv_symm {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph X} (e : G ≃g H)
    (x : X) : e.toEquiv.symm x = e.symm x := rfl

/-! ### Product measures under reindexing -/

lemma map_reindex {ι κ X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [IsProbabilityMeasure μ] (ν : Measure Y) [IsProbabilityMeasure ν]
    (σ : κ ≃ ι) (f : X → Y) (hf : Measurable f) (hfm : μ.map f = ν) :
    (Measure.infinitePi (fun _ : ι => μ)).map (fun x k => f (x (σ k))) =
      Measure.infinitePi (fun _ : κ => ν) := by
  classical
  have hmeas : Measurable (fun (x : ι → X) (k : κ) => f (x (σ k))) := by
    fun_prop
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply hmeas (.pi s.countable_toSet fun _ _ => ht _)]
  have hpre : (fun (x : ι → X) (k : κ) => f (x (σ k))) ⁻¹' ((s : Set κ).pi t) =
      ((s.map σ.toEmbedding : Finset ι) : Set ι).pi (fun i => f ⁻¹' (t (σ.symm i))) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_map_equiv]
    exact ⟨fun h i hi => by simpa using h _ hi,
      fun h k hk => by simpa using h (σ k) (by simpa using hk)⟩
  rw [hpre, Measure.infinitePi_pi _ (fun i _ => hf (ht _)), Finset.prod_map]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [← Measure.map_apply hf (ht k), hfm]

lemma map_val_volume_I : (volume : Measure unitInterval).map Subtype.val = uniform01 := by
  rw [volume_set_coe_def, map_comap_subtype_coe measurableSet_Icc]
  rfl

lemma map_proj_uniform01 :
    uniform01.map (Set.projIcc (0 : ℝ) 1 zero_le_one) = (volume : Measure unitInterval) := by
  rw [← map_val_volume_I, Measure.map_map continuous_projIcc.measurable measurable_subtype_coe]
  have : (Set.projIcc (0 : ℝ) 1 zero_le_one ∘ Subtype.val) = id := by
    funext x; exact Set.projIcc_val zero_le_one x
  rw [this, Measure.map_id]

/-! ### Connectivity of induced subgraphs -/

lemma induce_connected_iff {X : Type*} (H : SimpleGraph X) (D : Finset X) :
    (H.induce (D : Set X)).Connected ↔
      D.Nonempty ∧ ∀ u ∈ D, ∀ v ∈ D,
        Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ H.Adj x y) u v := by
  rw [SimpleGraph.connected_iff]
  constructor
  · rintro ⟨hp, ⟨⟨x, hx⟩⟩⟩
    refine ⟨⟨x, hx⟩, fun u hu v hv => ?_⟩
    have := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (hp ⟨u, hu⟩ ⟨v, hv⟩)
    exact this.lift Subtype.val (fun a b hab => ⟨a.2, b.2, hab⟩)
  · rintro ⟨⟨x, hx⟩, h⟩
    refine ⟨fun a b => ?_, ⟨⟨x, hx⟩⟩⟩
    rw [SimpleGraph.reachable_iff_reflTransGen]
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab := h a ha b hb
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact Relation.ReflTransGen.refl
    | head hxy _ ih =>
      exact Relation.ReflTransGen.head (by exact hxy.2.2) (ih hxy.2.1)

lemma connectedFinset_iff {d : ℕ} (D : Finset (TreeVertex d)) :
    ConnectedFinset D ↔ ((W d).induce (D : Set (TreeVertex d))).Connected := by
  rw [induce_connected_iff]
  rfl

lemma iso_induce_connected {V X : Type*} {G : SimpleGraph V} {H : SimpleGraph X} (e : G ≃g H)
    (D : Finset V) :
    (G.induce (D : Set V)).Connected ↔
      (H.induce ((D.map e.toEquiv.toEmbedding : Finset X) : Set X)).Connected := by
  rw [induce_connected_iff, induce_connected_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne.map, fun u hu v hv => ?_⟩
    obtain ⟨u, rfl⟩ := e.surjective u
    obtain ⟨v, rfl⟩ := e.surjective v
    replace hu : u ∈ D := (Finset.mem_map' e.toEquiv.toEmbedding).1 hu
    replace hv : v ∈ D := (Finset.mem_map' e.toEquiv.toEmbedding).1 hv
    have key := Relation.ReflTransGen.lift
      (p := fun x y => x ∈ D.map e.toEquiv.toEmbedding ∧ y ∈ D.map e.toEquiv.toEmbedding ∧
        H.Adj x y) (fun x => e x)
      (fun a b (hab : _ ∧ _ ∧ _) => ⟨Finset.mem_map_of_mem _ hab.1, Finset.mem_map_of_mem _ hab.2.1,
        e.map_adj_iff.2 hab.2.2⟩) _ _ (h _ hu _ hv)
    simp only [Function.onFun] at key
    simpa using key
  · rintro ⟨hne, h⟩
    refine ⟨by simpa using hne, fun u hu v hv => ?_⟩
    have key := Relation.ReflTransGen.lift
      (p := fun x y => x ∈ D ∧ y ∈ D ∧ G.Adj x y) (fun x => e.symm x)
      (fun a b (hab : _ ∧ _ ∧ _) => ⟨(Finset.mem_map_equiv).1 hab.1, (Finset.mem_map_equiv).1 hab.2.1,
        e.symm.map_adj_iff.2 hab.2.2⟩) _ _
      (h (e u) (Finset.mem_map_of_mem _ hu) (e v) (Finset.mem_map_of_mem _ hv))
    simp only [Function.onFun] at key
    simpa using key


/-! ### Generic transport along a graph isomorphism `e : G ≃g W d` -/

section Transport

variable {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d)
  {S : Type} [MeasurableSpace S] (sp : S ≃ᵐ IsingSpin)
  {L : Type} [MeasurableSpace L] (lawL : Measure L) [IsProbabilityMeasure lawL]

def conjF (g : G ≃g G) : TreeAut d := autOfIso (e.symm.trans (g.trans e))

def conjR (τ : TreeAut d) : G ≃g G := e.trans ((isoOfAut τ).trans e.symm)

def TS (σ : V → S) : TreeVertex d → IsingSpin := fun w => sp (σ (e.symm w))

def TSinv (x : TreeVertex d → IsingSpin) : V → S := fun v => sp.symm (x (e v))

lemma measurable_TS : Measurable (TS e sp) := by
  unfold TS; fun_prop

lemma measurable_TSinv : Measurable (TSinv e sp) := by
  unfold TSinv; fun_prop

lemma TS_TSinv (x : TreeVertex d → IsingSpin) : TS e sp (TSinv e sp x) = x := by
  funext w; simp [TS, TSinv]

lemma labelMeasure_eq : labelMeasure d = Measure.infinitePi (fun _ : TreeVertex d => uniform01) :=
  rfl

/-- reader → frozen. -/
lemma fiid_R_to_F (a : ℝ → L) (ha : Measurable a) (hma : uniform01.map a = lawL)
    (ν : Measure (V → S)) (Φ : (V → L) → (V → S)) (hΦ : Measurable Φ)
    (heq : ∀ g : G ≃g G, ∀ᵐ x ∂(Measure.infinitePi (fun _ : V => lawL)),
      Φ (fun v => x (g.symm v)) = fun v => Φ x (g.symm v))
    (hlaw : (Measure.infinitePi (fun _ : V => lawL)).map Φ = ν) :
    ∃ Phi : (TreeVertex d → ℝ) → (TreeVertex d → IsingSpin), Measurable Phi ∧
      (labelMeasure d).map Phi = ν.map (TS e sp) ∧
      ∀ τ : TreeAut d, ∀ᵐ U ∂labelMeasure d, Phi (relabel τ U) = relabel τ (Phi U) := by
  set ψ : (TreeVertex d → ℝ) → (V → L) := fun U v => a (U (e.toEquiv v)) with hψdef
  have hψ : Measurable ψ := by fun_prop
  have hmap : (labelMeasure d).map ψ = Measure.infinitePi (fun _ : V => lawL) :=
    map_reindex uniform01 lawL e.toEquiv a ha hma
  refine ⟨fun U => TS e sp (Φ (ψ U)), (measurable_TS e sp).comp (hΦ.comp hψ), ?_, ?_⟩
  · rw [show (fun U => TS e sp (Φ (ψ U))) = TS e sp ∘ Φ ∘ ψ from rfl,
      ← Measure.map_map (measurable_TS e sp) (hΦ.comp hψ),
      ← Measure.map_map hΦ hψ, hmap, hlaw]
  · intro τ
    have h1 := heq (conjR e τ)
    rw [← hmap] at h1
    filter_upwards [ae_of_ae_map hψ.aemeasurable h1] with U hU
    have hψτ : ψ (relabel τ U) = fun v => ψ U ((conjR e τ).symm v) := by
      funext v; simp [hψdef, relabel, conjR]
    rw [hψτ, hU]
    funext w
    simp [TS, relabel, conjR]

/-- frozen → reader. -/
lemma fiid_F_to_R (b : L → ℝ) (hb : Measurable b) (hmb : lawL.map b = uniform01)
    (Phi : (TreeVertex d → ℝ) → (TreeVertex d → IsingSpin)) (hPhi : Measurable Phi)
    (heq : ∀ τ : TreeAut d, ∀ᵐ U ∂labelMeasure d, Phi (relabel τ U) = relabel τ (Phi U)) :
    ∃ Φ : (V → L) → (V → S), Measurable Φ ∧
      (∀ g : G ≃g G, ∀ᵐ x ∂(Measure.infinitePi (fun _ : V => lawL)),
        Φ (fun v => x (g.symm v)) = fun v => Φ x (g.symm v)) ∧
      (Measure.infinitePi (fun _ : V => lawL)).map Φ =
        ((labelMeasure d).map Phi).map (TSinv e sp) := by
  set χ : (V → L) → (TreeVertex d → ℝ) := fun x w => b (x (e.symm.toEquiv w)) with hχdef
  have hχ : Measurable χ := by fun_prop
  have hmap : (Measure.infinitePi (fun _ : V => lawL)).map χ = labelMeasure d :=
    map_reindex lawL uniform01 e.symm.toEquiv b hb hmb
  refine ⟨fun x => TSinv e sp (Phi (χ x)), (measurable_TSinv e sp).comp (hPhi.comp hχ), ?_, ?_⟩
  · intro g
    have h1 := heq (conjF e g)
    rw [← hmap] at h1
    filter_upwards [ae_of_ae_map hχ.aemeasurable h1] with x hx
    have hχg : χ (fun v => x (g.symm v)) = relabel (conjF e g) (χ x) := by
      funext w; simp [hχdef, relabel, conjF]
    rw [hχg, hx]
    funext v
    simp [TSinv, relabel, conjF]
  · rw [show (fun x => TSinv e sp (Phi (χ x))) = TSinv e sp ∘ Phi ∘ χ from rfl,
      ← Measure.map_map (measurable_TSinv e sp) (hPhi.comp hχ),
      ← Measure.map_map hPhi hχ, hmap]

lemma cyl_TS (ν : Measure (V → S)) (D : Finset V) (η : V → S) :
    (ν.map (TS e sp)) {x | ∀ w ∈ D.map e.toEquiv.toEmbedding, x w = sp (η (e.symm w))} =
      ν {σ | ∀ v ∈ D, σ v = η v} := by
  rw [Measure.map_apply (measurable_TS e sp) (by measurability)]
  congr 1
  ext σ
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, TS]
  constructor
  · intro h v hv
    have := h (e v) (Finset.mem_map_of_mem _ hv)
    simpa using this
  · intro h w hw
    rw [Finset.mem_map_equiv] at hw
    exact congrArg sp (h _ hw)

lemma exists_D (D' : Finset (TreeVertex d)) : ∃ D : Finset V, D' = D.map e.toEquiv.toEmbedding :=
  ⟨D'.map e.symm.toEquiv.toEmbedding, by
    ext w
    simp only [Finset.mem_map]
    constructor
    · intro h
      exact ⟨e.symm w, ⟨w, h, rfl⟩, by simp⟩
    · rintro ⟨v, ⟨w', hw', rfl⟩, rfl⟩
      simpa using hw'⟩

lemma exists_eta (η' : TreeVertex d → IsingSpin) : ∃ η : V → S, η' = fun w => sp (η (e.symm w)) :=
  ⟨fun v => sp.symm (η' (e v)), by funext w; simp⟩

/-- Marginals: reader form ↔ frozen form. -/
lemma marg_iff (θ : ℝ) (F : Finset V → (V → S) → ENNReal)
    (hF : ∀ (D : Finset V) (η : V → S), (G.induce (D : Set V)).Connected →
      F D η = freeCylinderWeight θ (D.map e.toEquiv.toEmbedding) (fun w => sp (η (e.symm w))))
    (ν : Measure (V → S)) :
    (∀ D : Finset V, (G.induce (D : Set V)).Connected → ∀ η : V → S,
      ν {σ | ∀ v ∈ D, σ v = η v} = F D η) ↔ HasFreeIsingLaw θ (ν.map (TS e sp)) := by
  constructor
  · intro h D' hD' η'
    obtain ⟨D, rfl⟩ := exists_D e D'
    obtain ⟨η, rfl⟩ := exists_eta e sp η'
    have hc : (G.induce (D : Set V)).Connected := by
      rw [iso_induce_connected e, ← connectedFinset_iff]; exact hD'
    rw [cyl_TS, h D hc η, hF D η hc]
  · intro h D hD η
    have hc : ConnectedFinset (D.map e.toEquiv.toEmbedding) := by
      rw [connectedFinset_iff, ← iso_induce_connected e]; exact hD
    rw [← cyl_TS e sp, h _ hc, hF D η hD]

/-- Edge products: unordered edges of `G` inside `D` ↔ the frozen `inducedEdges`. -/
lemma prod_edges (D : Finset V) [DecidablePred (· ∈ G.edgeSet)] (F : Sym2 V → ℝ) :
    ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet), F x =
      ∏ p ∈ inducedEdges (D.map e.toEquiv.toEmbedding), F s(e.symm p.1, e.symm p.2) := by
  classical
  symm
  have hmem : ∀ p, p ∈ inducedEdges (D.map e.toEquiv.toEmbedding) ↔
      (e.symm p.1 ∈ D ∧ e.symm p.2 ∈ D) ∧ treeAdj p.1 p.2 ∧ p.1.1.length < p.2.1.length := by
    intro p
    rw [mem_inducedEdges, Finset.mem_map_equiv, Finset.mem_map_equiv]
    rfl
  refine Finset.prod_nbij (fun p => s(e.symm p.1, e.symm p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    rw [hmem] at hp
    simp only [Finset.mem_filter, Finset.mk_mem_sym2_iff, SimpleGraph.mem_edgeSet]
    refine ⟨hp.1, ?_⟩
    have : (W d).Adj p.1 p.2 := hp.2.1
    rw [← e.symm.map_adj_iff] at this
    exact this
  · intro p hp q hq hpq
    rw [Finset.mem_coe, hmem] at hp hq
    simp only [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext (e.symm.injective h1) (e.symm.injective h2)
    · have h1 := e.symm.injective h1
      have h2 := e.symm.injective h2
      have := hp.2.2; have := hq.2.2
      rw [h1, h2] at *
      omega
  · intro x hx
    induction x using Sym2.ind with
    | h u v =>
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mk_mem_sym2_iff,
      SimpleGraph.mem_edgeSet] at hx
    have hadj : treeAdj (e u) (e v) := e.map_adj_iff.2 hx.2
    rcases lt_or_gt_of_ne (treeAdj_len hadj) with hlt | hlt
    · refine ⟨(e u, e v), ?_, by simp⟩
      rw [Finset.mem_coe, hmem]
      exact ⟨by simpa using hx.1, hadj, hlt⟩
    · refine ⟨(e v, e u), ?_, by simp [Sym2.eq_swap]⟩
      rw [Finset.mem_coe, hmem]
      exact ⟨by simpa using And.symm hx.1, treeAdj_symm hadj, hlt⟩

/-- Ordered adjacent pairs of `D` with the frozen length order ↔ `inducedEdges`. -/
lemma prod_ordered (D : Finset V) [DecidableRel G.Adj] (h : V → V → ℝ) :
    ∏ q ∈ (D ×ˢ D).filter (fun q => G.Adj q.1 q.2 ∧ (e q.1).1.length < (e q.2).1.length),
        h q.1 q.2 =
      ∏ p ∈ inducedEdges (D.map e.toEquiv.toEmbedding), h (e.symm p.1) (e.symm p.2) := by
  classical
  refine Finset.prod_nbij' (fun q => (e q.1, e q.2)) (fun p => (e.symm p.1, e.symm p.2))
    ?_ ?_ (by simp) (by simp) (by simp)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product] at hq
    rw [mem_inducedEdges, Finset.mem_map_equiv, Finset.mem_map_equiv]
    refine ⟨⟨by simpa [iso_toEquiv_symm] using hq.1.1, by simpa [iso_toEquiv_symm] using hq.1.2⟩,
      e.map_adj_iff.2 hq.2.1, hq.2.2⟩
  · intro p hp
    rw [mem_inducedEdges, Finset.mem_map_equiv, Finset.mem_map_equiv] at hp
    simp only [Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hp.1.1, hp.1.2⟩, ?_, by simpa using hp.2.2⟩
    have : (W d).Adj p.1 p.2 := hp.2.1
    rw [← e.symm.map_adj_iff] at this
    exact this

end Transport


/-! ### Uniqueness of a law from its connected cylinder marginals -/

lemma exists_hull {X : Type*} (H : SimpleGraph X) (hH : H.Connected) (s : Finset X) :
    ∃ K : Finset X, s ⊆ K ∧ (H.induce (K : Set X)).Connected := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x0⟩ := hH.nonempty
    refine ⟨{x0}, by simp, ?_⟩
    rw [induce_connected_iff]
    refine ⟨⟨x0, by simp⟩, fun u hu v hv => ?_⟩
    simp only [Finset.mem_singleton] at hu hv
    subst hu hv
    exact Relation.ReflTransGen.refl
  | insert a s _ ih =>
    obtain ⟨K, hsK, hK⟩ := ih
    obtain ⟨⟨k, hk⟩⟩ := hK.nonempty
    let p : H.Walk k a := (hH.preconnected k a).some
    refine ⟨K ∪ p.support.toFinset, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Finset.mem_union_right _ (List.mem_toFinset.2 p.end_mem_support)
      · exact Finset.mem_union_left _ (hsK hx)
    · have hcoe : ((K ∪ p.support.toFinset : Finset X) : Set X) =
          (K : Set X) ∪ {v | v ∈ p.support} := by
        ext v; simp
      rw [hcoe]
      exact SimpleGraph.induce_union_connected hK.preconnected
        p.connected_induce_support.preconnected ⟨k, hk, p.start_mem_support⟩

lemma ext_of_connected_cyl {X S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (H : SimpleGraph X) (hH : H.Connected)
    (μ ν : Measure (X → S)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ D : Finset X, (H.induce (D : Set X)).Connected → ∀ η : X → S,
      μ {x | ∀ v ∈ D, x v = η v} = ν {x | ∀ v ∈ D, x v = η v}) : μ = ν := by
  classical
  have key : ∀ K : Finset X, (H.induce (K : Set X)).Connected →
      μ.map K.restrict = ν.map K.restrict := by
    intro K hK
    rw [Measure.ext_iff_singleton]
    intro q
    rw [Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton q),
      Measure.map_apply (Finset.measurable_restrict _) (measurableSet_singleton q)]
    have hpre : (Finset.restrict K : (X → S) → (K → S)) ⁻¹' ({q} : Set (K → S)) = {x : X → S | ∀ v ∈ K, x v =
        (fun v => if hv : v ∈ K then q ⟨v, hv⟩ else Classical.arbitrary S) v} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
      constructor
      · rintro rfl v hv
        simp [hv]
      · intro hx
        funext v
        simpa [v.2] using hx v v.2
    rw [hpre, h K hK]
  refine ext_of_generate_finite (measurableCylinders fun _ : X => S)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
  · intro t ht
    obtain ⟨I, T, hT, rfl⟩ := (mem_measurableCylinders t).1 ht
    obtain ⟨K, hIK, hK⟩ := exists_hull H hH I
    have hcyl : cylinder I T = (Finset.restrict K : (X → S) → (K → S)) ⁻¹'
        (Finset.restrict₂ (π := fun _ : X => S) hIK ⁻¹' T) := by
      rw [cylinder, ← Set.preimage_comp, Finset.restrict₂_comp_restrict]
    rw [hcyl, ← Measure.map_apply (Finset.measurable_restrict _)
        ((Finset.measurable_restrict₂ (X := fun _ : X => S) hIK) hT),
      ← Measure.map_apply (Finset.measurable_restrict _)
        ((Finset.measurable_restrict₂ (X := fun _ : X => S) hIK) hT),
      key K hK]
  · obtain ⟨K, -, hK⟩ := exists_hull H hH ∅
    rw [← Set.preimage_univ (f := (Finset.restrict K : (X → S) → (K → S))),
      ← Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ,
      ← Measure.map_apply (Finset.measurable_restrict _) MeasurableSet.univ, key K hK]

/-! ### Threshold -/

lemma threshold_eq (d : ℕ) (hd : 3 ≤ d) :
    ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt ((d : ℝ) - 1) := by
  have h0 : (0 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (3 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  rw [Real.rpow_neg h0, Real.sqrt_eq_rpow, inv_eq_one_div]

lemma tanh_abs_lt (β : ℝ) : -1 < Real.tanh β ∧ Real.tanh β < 1 :=
  ⟨Real.neg_one_lt_tanh β, Real.tanh_lt_one β⟩

lemma weight_nonneg (θ : ℝ) (hθ : -1 < θ ∧ θ < 1) (c : Prop) [Decidable c] :
    0 ≤ (1 + (if c then θ else -θ)) / 2 := by
  split_ifs <;> linarith [hθ.1, hθ.2]


instance : Nonempty IsingSpin := ⟨.pos⟩

lemma W_connected (d : ℕ) : (W d).Connected := by
  let root : TreeVertex d := ⟨[], List.IsChain.nil⟩
  have hr : ∀ (l : List (Fin d)) (h : List.IsChain (fun a b : Fin d => a ≠ b) l),
      (W d).Reachable root ⟨l, h⟩ := by
    intro l
    induction l using List.reverseRecOn with
    | nil => intro h; rfl
    | append_singleton l c ih =>
      intro h
      exact (ih h.left_of_append).trans
        (SimpleGraph.Adj.reachable (G := W d) (Or.inl ⟨c, rfl⟩))
  rw [SimpleGraph.connected_iff]
  exact ⟨fun u v => (hr u.1 u.2).symm.trans (hr v.1 v.2), ⟨root⟩⟩

lemma toReal_iff {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (s : Set α)
    {r : ℝ} (hr : 0 ≤ r) : (μ s).toReal = r ↔ μ s = ENNReal.ofReal r := by
  constructor
  · rintro rfl; exact (ENNReal.ofReal_toReal (measure_ne_top μ s)).symm
  · intro h; rw [h, ENNReal.toReal_ofReal hr]

lemma frozen_prod_nonneg {d : ℕ} (θ : ℝ) (hθ : -1 < θ ∧ θ < 1) (D' : Finset (TreeVertex d))
    (η' : TreeVertex d → IsingSpin) :
    0 ≤ (1 / 2 : ℝ) * ∏ p ∈ inducedEdges D', (1 + (if η' p.1 = η' p.2 then θ else -θ)) / 2 :=
  mul_nonneg (by norm_num) (Finset.prod_nonneg fun _ _ => weight_nonneg θ hθ _)

/-! ### Reader A -/

section RA

def spA : ReaderA.Spin ≃ᵐ IsingSpin where
  toFun s := if s.1 = 1 then .pos else .neg
  invFun t := match t with
    | .neg => ⟨-1, Or.inl rfl⟩
    | .pos => ⟨1, Or.inr rfl⟩
  left_inv s := by rcases s with ⟨_, rfl | rfl⟩ <;> simp
  right_inv t := by cases t <;> simp
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_from_top

lemma edgeA {V : Type} (β : ℝ) (η : V → ReaderA.Spin) (u v : V) :
    ReaderA.edgeWeight β η s(u, v) =
      (1 + (if spA (η u) = spA (η v) then Real.tanh β else -Real.tanh β)) / 2 := by
  simp only [ReaderA.edgeWeight, Sym2.lift_mk]
  generalize η u = a
  generalize η v = b
  rcases a with ⟨_, rfl | rfl⟩ <;> rcases b with ⟨_, rfl | rfl⟩ <;>
    simp [spA, MeasurableEquiv.coe_mk]

open Classical in
lemma hF_A {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (β : ℝ) :
    ∀ (D : Finset V) (η : V → ReaderA.Spin), (G.induce (D : Set V)).Connected →
      (fun D η => ENNReal.ofReal ((1 / 2) * ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet),
        ReaderA.edgeWeight β η x) : Finset V → (V → ReaderA.Spin) → ENNReal) D η =
      freeCylinderWeight (Real.tanh β) (D.map e.toEquiv.toEmbedding)
        (fun w => spA (η (e.symm w))) := by
  intro D η _
  simp only [freeCylinderWeight]
  rw [prod_edges e D]
  congr 2
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [edgeA]

open Classical in
theorem A_iff {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (β : ℝ) :
    ReaderA.IsingIsFIID G β ↔ IsFactorOfIID d (Real.tanh β) := by
  constructor
  · rintro ⟨ν, hν, Φ, hΦ, heq, hlaw⟩
    obtain ⟨Phi, hPhi, hlawF, heqF⟩ := fiid_R_to_F e spA (volume : Measure unitInterval)
      (Set.projIcc 0 1 zero_le_one) continuous_projIcc.measurable map_proj_uniform01 ν Φ hΦ
      heq hlaw
    refine ⟨Phi, hPhi, ?_, heqF⟩
    rw [hlawF]
    exact (marg_iff e spA _ _ (hF_A e β) ν).1 hν
  · rintro ⟨Phi, hPhi, hlawF, heqF⟩
    obtain ⟨Φ, hΦ, heq, hlaw⟩ := fiid_F_to_R e spA (volume : Measure unitInterval) Subtype.val
      measurable_subtype_coe map_val_volume_I Phi hPhi heqF
    refine ⟨_, ?_, Φ, hΦ, heq, hlaw⟩
    refine (marg_iff e spA _ _ (hF_A e β) _).2 ?_
    rw [Measure.map_map (measurable_TS e spA) (measurable_TSinv e spA),
      show TS e spA ∘ TSinv e spA = id from funext (TS_TSinv e spA), Measure.map_id]
    exact hlawF

end RA

/-! ### Reader B -/

section RB

def spB : ℤˣ ≃ᵐ IsingSpin where
  toFun u := if u = 1 then .pos else .neg
  invFun t := match t with
    | .neg => -1
    | .pos => 1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv t := by cases t <;> decide
  measurable_toFun := measurable_from_top
  measurable_invFun := measurable_from_top

lemma edgeB {V : Type} (θ : ℝ) (η : V → ℤˣ) (u v : V) :
    ReaderB.edgeW θ η s(u, v) = (1 + (if spB (η u) = spB (η v) then θ else -θ)) / 2 := by
  simp only [ReaderB.edgeW, Sym2.lift_mk]
  generalize η u = a
  generalize η v = b
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
    simp [spB, MeasurableEquiv.coe_mk]

lemma formB {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (θ : ℝ)
    [DecidablePred (· ∈ G.edgeSet)] (D : Finset V) (η : V → ℤˣ) :
    (1 / 2 : ℝ) * ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet), ReaderB.edgeW θ η x =
      (1 / 2 : ℝ) * ∏ p ∈ inducedEdges (D.map e.toEquiv.toEmbedding),
        (1 + (if (fun w => spB (η (e.symm w))) p.1 = (fun w => spB (η (e.symm w))) p.2
          then θ else -θ)) / 2 := by
  rw [prod_edges e D]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [edgeB]

open Classical in
/-- Reader B's marginal predicate, in `ofReal` form. -/
lemma B_isFreeIsing_iff {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (β : ℝ)
    (μ : Measure (V → ℤˣ)) [IsProbabilityMeasure μ] :
    ReaderB.IsFreeIsing G (Real.tanh β) μ ↔ HasFreeIsingLaw (Real.tanh β) (μ.map (TS e spB)) := by
  have hθ := tanh_abs_lt β
  have hF : ∀ (D : Finset V) (η : V → ℤˣ), (G.induce (D : Set V)).Connected →
      ENNReal.ofReal ((1 / 2 : ℝ) * ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet),
        ReaderB.edgeW (Real.tanh β) η x) =
      freeCylinderWeight (Real.tanh β) (D.map e.toEquiv.toEmbedding)
        (fun w => spB (η (e.symm w))) := by
    intro D η _
    simp only [freeCylinderWeight]
    rw [formB e]
  have hM := marg_iff e spB (Real.tanh β)
    (fun D η => ENNReal.ofReal ((1 / 2 : ℝ) * ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet),
      ReaderB.edgeW (Real.tanh β) η x)) hF μ
  have h1 : ∀ (D : Finset V) (η : V → ℤˣ),
      (μ {s | ∀ v ∈ D, s v = η v}).toReal = 1 / 2 * ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet),
        ReaderB.edgeW (Real.tanh β) η x ↔
      μ {s | ∀ v ∈ D, s v = η v} = ENNReal.ofReal ((1 / 2 : ℝ) *
        ∏ x ∈ D.sym2.filter (· ∈ G.edgeSet), ReaderB.edgeW (Real.tanh β) η x) := by
    intro D η
    apply toReal_iff
    have h0 := frozen_prod_nonneg (Real.tanh β) hθ (D.map e.toEquiv.toEmbedding)
      (fun w => spB (η (e.symm w)))
    rw [← formB e] at h0
    exact h0
  constructor
  · rintro ⟨-, h⟩
    exact hM.1 fun D hD η => (h1 D η).1 (h D hD η)
  · intro h
    exact ⟨inferInstance, fun D hD η => (h1 D η).2 (hM.2 h D hD η)⟩

theorem B_conv {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (β : ℝ)
    (μ : Measure (V → ℤˣ)) (hμ : ReaderB.IsFreeIsing G (Real.tanh β) μ) :
    ReaderB.FactorOfIID G μ → IsFactorOfIID d (Real.tanh β) := by
  rintro ⟨Φ, hΦ, heq, hlaw⟩
  have := hμ.1
  obtain ⟨Phi, hPhi, hlawF, heqF⟩ := fiid_R_to_F e spB (volume : Measure unitInterval)
    (Set.projIcc 0 1 zero_le_one) continuous_projIcc.measurable map_proj_uniform01 μ Φ hΦ
    heq hlaw
  refine ⟨Phi, hPhi, ?_, heqF⟩
  rw [hlawF]
  exact (B_isFreeIsing_iff e β μ).1 hμ

theorem B_pos {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) (β : ℝ)
    (μ : Measure (V → ℤˣ)) (hμ : ReaderB.IsFreeIsing G (Real.tanh β) μ) :
    IsFactorOfIID d (Real.tanh β) → ReaderB.FactorOfIID G μ := by
  rintro ⟨Phi, hPhi, hlawF, heqF⟩
  have := hμ.1
  obtain ⟨Φ, hΦ, heq, hlaw⟩ := fiid_F_to_R e spB (volume : Measure unitInterval) Subtype.val
    measurable_subtype_coe map_val_volume_I Phi hPhi heqF
  refine ⟨Φ, hΦ, heq, ?_⟩
  change Measure.map Φ (Measure.infinitePi fun _ : V => (volume : Measure unitInterval)) = μ
  rw [hlaw]
  -- uniqueness on the frozen side
  have hTS : ((Measure.map Phi (labelMeasure d)).map (TSinv e spB)).map (TS e spB) =
      Measure.map Phi (labelMeasure d) := by
    rw [Measure.map_map (measurable_TS e spB) (measurable_TSinv e spB),
      show TS e spB ∘ TSinv e spB = id from funext (TS_TSinv e spB), Measure.map_id]
  have : IsProbabilityMeasure (labelMeasure d) := by rw [labelMeasure_eq]; infer_instance
  have hP : IsProbabilityMeasure (Measure.map Phi (labelMeasure d)) := inferInstance
  have hμF := (B_isFreeIsing_iff e β μ).1 hμ
  have heqF' : Measure.map Phi (labelMeasure d) = μ.map (TS e spB) := by
    have : IsProbabilityMeasure (μ.map (TS e spB)) := inferInstance
    refine ext_of_connected_cyl (W d) (W_connected d) _ _ fun D hD η => ?_
    rw [hlawF D ((connectedFinset_iff D).2 hD) η, hμF D ((connectedFinset_iff D).2 hD) η]
  rw [heqF', Measure.map_map (measurable_TSinv e spB) (measurable_TS e spB)]
  have : TSinv e spB ∘ TS e spB = id := by
    funext σ; funext v; simp [TS, TSinv]
  rw [this, Measure.map_id]

end RB


/-! ### Reader C -/

section RC

def spC : Bool ≃ᵐ IsingSpin where
  toFun b := if b then .pos else .neg
  invFun t := match t with
    | .neg => false
    | .pos => true
  left_inv b := by cases b <;> rfl
  right_inv t := by cases t <;> rfl
  measurable_toFun := measurable_of_countable _
  measurable_invFun := measurable_from_top

lemma prod_double {V : Type} {G : SimpleGraph V} {d : ℕ} (e : G ≃g W d) [DecidableRel G.Adj]
    (D : Finset V) (g : V → V → ℝ) (hsym : ∀ u v, g u v = g v u) (hnn : ∀ u v, 0 ≤ g u v) :
    ∏ u ∈ D, ∏ v ∈ D, (if G.Adj u v then g u v ^ (1 / 2 : ℝ) else 1) =
      ∏ p ∈ inducedEdges (D.map e.toEquiv.toEmbedding), g (e.symm p.1) (e.symm p.2) := by
  classical
  rw [← Finset.prod_product' (f := fun u v => if G.Adj u v then g u v ^ (1 / 2 : ℝ) else 1),
    ← Finset.prod_filter (fun q : V × V => G.Adj q.1 q.2) (fun q => g q.1 q.2 ^ (1 / 2 : ℝ)),
    ← Finset.prod_filter_mul_prod_filter_not _
      (fun q : V × V => (e q.1).1.length < (e q.2).1.length),
    Finset.filter_filter, Finset.filter_filter]
  have h2 : ∏ q ∈ (D ×ˢ D).filter
        (fun q => G.Adj q.1 q.2 ∧ ¬ (e q.1).1.length < (e q.2).1.length), g q.1 q.2 ^ (1 / 2 : ℝ) =
      ∏ q ∈ (D ×ˢ D).filter
        (fun q => G.Adj q.1 q.2 ∧ (e q.1).1.length < (e q.2).1.length), g q.1 q.2 ^ (1 / 2 : ℝ) := by
    refine Finset.prod_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp)
      (fun q _ => by simp only [Prod.fst_swap, Prod.snd_swap]; rw [hsym])
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      have hl := treeAdj_len (e.map_adj_iff.2 hq.2.1)
      refine ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, ?_⟩
      omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hq ⊢
      refine ⟨⟨hq.1.2, hq.1.1⟩, hq.2.1.symm, ?_⟩
      omega
  rw [h2, prod_ordered e D (fun u v => g u v ^ (1 / 2 : ℝ)), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt (hnn _ _)]

lemma sgn_cases (b : Bool) : ReaderC.sgn b = 1 ∨ ReaderC.sgn b = -1 := by
  cases b <;> simp [ReaderC.sgn]

lemma sgnC (θ : ℝ) (a b : Bool) :
    (1 + θ * ReaderC.sgn a * ReaderC.sgn b) / 2 = (1 + if spC a = spC b then θ else -θ) / 2 := by
  cases a <;> cases b <;> simp [spC, ReaderC.sgn, MeasurableEquiv.coe_mk]

open Classical in
lemma formC {d : ℕ} (e : ReaderC.tree d ≃g W d) (β : ℝ) (D : Finset (ReaderC.Word d))
    (η : ReaderC.Word d → Bool) :
    ReaderC.cylinderFormula d β D η =
      (1 / 2 : ℝ) * ∏ p ∈ inducedEdges (D.map e.toEquiv.toEmbedding),
        (1 + (if (fun w => spC (η (e.symm w))) p.1 = (fun w => spC (η (e.symm w))) p.2
          then Real.tanh β else -Real.tanh β)) / 2 := by
  have hθ := tanh_abs_lt β
  unfold ReaderC.cylinderFormula
  rw [prod_double e D (fun u v => (1 + Real.tanh β * ReaderC.sgn (η u) * ReaderC.sgn (η v)) / 2)
    (fun u v => by ring) (fun u v => by
      rcases sgn_cases (η u) with h | h <;> rcases sgn_cases (η v) with h' | h' <;>
        rw [h, h'] <;> linarith [hθ.1, hθ.2])]
  congr 1
  refine Finset.prod_congr rfl fun p _ => ?_
  exact sgnC _ _ _

lemma C_isFreeIsing_iff {d : ℕ} (e : ReaderC.tree d ≃g W d) (β : ℝ)
    (μ : Measure (ReaderC.Word d → Bool)) [IsProbabilityMeasure μ] :
    ReaderC.IsFreeIsing d β μ ↔ HasFreeIsingLaw (Real.tanh β) (μ.map (TS e spC)) := by
  have hF : ∀ (D : Finset (ReaderC.Word d)) (η : ReaderC.Word d → Bool),
      ((ReaderC.tree d).induce (D : Set (ReaderC.Word d))).Connected →
      ENNReal.ofReal (ReaderC.cylinderFormula d β D η) =
      freeCylinderWeight (Real.tanh β) (D.map e.toEquiv.toEmbedding)
        (fun w => spC (η (e.symm w))) := by
    intro D η _
    simp only [freeCylinderWeight]
    rw [formC e]
  have hM := marg_iff e spC (Real.tanh β)
    (fun D η => ENNReal.ofReal (ReaderC.cylinderFormula d β D η)) hF μ
  constructor
  · rintro ⟨-, h⟩
    exact hM.1 fun D hD η => h D η hD
  · intro h
    exact ⟨inferInstance, fun D η hD => hM.2 h D hD η⟩

lemma map_id_unif : uniform01.map id = ReaderC.unif := Measure.map_id

theorem C_conv {d : ℕ} (e : ReaderC.tree d ≃g W d) (β : ℝ)
    (μ : Measure (ReaderC.Word d → Bool)) (hμ : ReaderC.IsFreeIsing d β μ) :
    ReaderC.IsFactorOfIID d μ → IsFactorOfIID d (Real.tanh β) := by
  rintro ⟨Φ, hΦ, heq, hlaw⟩
  have := hμ.1
  obtain ⟨Phi, hPhi, hlawF, heqF⟩ := fiid_R_to_F e spC ReaderC.unif id measurable_id map_id_unif
    μ Φ hΦ heq hlaw
  refine ⟨Phi, hPhi, ?_, heqF⟩
  rw [hlawF]
  exact (C_isFreeIsing_iff e β μ).1 hμ

theorem C_pos {d : ℕ} (e : ReaderC.tree d ≃g W d) (β : ℝ)
    (μ : Measure (ReaderC.Word d → Bool)) (hμ : ReaderC.IsFreeIsing d β μ) :
    IsFactorOfIID d (Real.tanh β) → ReaderC.IsFactorOfIID d μ := by
  rintro ⟨Phi, hPhi, hlawF, heqF⟩
  have := hμ.1
  obtain ⟨Φ, hΦ, heq, hlaw⟩ := fiid_F_to_R e spC ReaderC.unif id measurable_id map_id_unif
    Phi hPhi heqF
  refine ⟨Φ, hΦ, heq, ?_⟩
  change Measure.map Φ (Measure.infinitePi fun _ : ReaderC.Word d => ReaderC.unif) = μ
  rw [hlaw]
  have : IsProbabilityMeasure (labelMeasure d) := by rw [labelMeasure_eq]; infer_instance
  have hμF := (C_isFreeIsing_iff e β μ).1 hμ
  have heqF' : Measure.map Phi (labelMeasure d) = μ.map (TS e spC) := by
    have : IsProbabilityMeasure (μ.map (TS e spC)) := inferInstance
    refine ext_of_connected_cyl (W d) (W_connected d) _ _ fun D hD η => ?_
    rw [hlawF D ((connectedFinset_iff D).2 hD) η, hμF D ((connectedFinset_iff D).2 hD) η]
  rw [heqF', Measure.map_map (measurable_TSinv e spC) (measurable_TS e spC)]
  have : TSinv e spC ∘ TS e spC = id := by
    funext σ; funext v; simp [TS, TSinv]
  rw [this, Measure.map_id]

end RC

/-! ### The missing bridges, stated as propositions -/

/-- Any `d`-regular tree in Reader A's sense is isomorphic to the frozen word tree. -/
def BridgeA : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) (G : SimpleGraph V), ReaderA.IsRegTree G d →
    Nonempty (G ≃g W d)

/-- Any `d`-regular tree in Reader B's sense is isomorphic to the frozen word tree. -/
def BridgeB : Prop :=
  ∀ (d : ℕ), 3 ≤ d → ∀ (V : Type) (G : SimpleGraph V), ReaderB.IsRegularTree G d →
    Nonempty (G ≃g W d)

/-- Reader C's Cayley graph of `(ℤ/2)^{*d}` is isomorphic to the frozen word tree. -/
def BridgeC : Prop := ∀ (d : ℕ), 3 ≤ d → Nonempty (ReaderC.tree d ≃g W d)

/-! ### Closures (conditional on the tree bridge) -/

theorem closure_A_readingMain (hA : BridgeA) : type_of% @ReaderA.readingMain := by
  intro d hd β hβ V G hG
  obtain ⟨e⟩ := hA d hd V G hG
  rw [A_iff e β, ReaderA.BelowThreshold, threshold_eq d hd]
  exact free_ising_factor_iff_threshold d β hd hβ

theorem closure_A_readingPositive (hA : BridgeA) : type_of% @ReaderA.readingPositive := by
  intro d hd β hβ V G hG h
  exact (closure_A_readingMain hA d hd β hβ V G hG).2 h

theorem closure_A_readingStrictConverse (hA : BridgeA) :
    type_of% @ReaderA.readingStrictConverse := by
  intro d hd β hβ V G hG h hF
  exact absurd ((closure_A_readingMain hA d hd β hβ V G hG).1 hF) (not_le.2 h)

theorem closure_B_readingMain (hB : BridgeB) : type_of% @ReaderB.readingMain := by
  intro d hd β hβ V G hG μ hμ
  obtain ⟨e⟩ := hB d hd V G hG
  rw [threshold_eq d hd, ← free_ising_factor_iff_threshold d β hd hβ]
  exact ⟨B_conv e β μ hμ, B_pos e β μ hμ⟩

theorem closure_B_readingPositive (hB : BridgeB) : type_of% @ReaderB.readingPositive := by
  intro d hd β hβ V G hG μ hμ h
  exact (closure_B_readingMain hB d hd β hβ G hG μ hμ).2 h

theorem closure_B_readingConverse (hB : BridgeB) : type_of% @ReaderB.readingConverse := by
  intro d hd β hβ V G hG μ hμ h
  exact (closure_B_readingMain hB d hd β hβ G hG μ hμ).1 h

theorem closure_C_reading_equivalence (hC : BridgeC) :
    type_of% @ReaderC.reading_equivalence := by
  intro d hd β hβ μ hμ
  obtain ⟨e⟩ := hC d hd
  rw [ReaderC.threshold, ← free_ising_factor_iff_threshold d β hd hβ]
  exact ⟨C_conv e β μ hμ, C_pos e β μ hμ⟩

theorem closure_C_reading_positive (hC : BridgeC) : type_of% @ReaderC.reading_positive := by
  intro d hd β hβ μ hμ h
  exact (closure_C_reading_equivalence hC d hd β hβ μ hμ).2 h

theorem closure_C_reading_converse (hC : BridgeC) : type_of% @ReaderC.reading_converse := by
  intro d hd β hβ μ hμ h
  exact (closure_C_reading_equivalence hC d hd β hβ μ hμ).1 h

/-! ### Reader B: uniqueness of the free Ising law, existence below the threshold -/

instance : MeasurableSingletonClass ℤˣ := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

theorem B_unique {V : Type} {G : SimpleGraph V} (hG : G.Connected) (θ : ℝ)
    (μ ν : Measure (V → ℤˣ)) (hμ : ReaderB.IsFreeIsing G θ μ)
    (hν : ReaderB.IsFreeIsing G θ ν) : μ = ν := by
  have := hμ.1
  have := hν.1
  refine ext_of_connected_cyl G hG μ ν fun D hD η => ?_
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1
    ((hμ.2 D hD η).trans (hν.2 D hD η).symm)

theorem closure_B_readingFreeIsingExists_below (hB : BridgeB) :
    ∀ (d : ℕ) (hd : 3 ≤ d) (β : ℝ) (hβ : 0 ≤ β) {V : Type} (G : SimpleGraph V)
      (hG : ReaderB.IsRegularTree G d), Real.tanh β ≤ ((d : ℝ) - 1) ^ (-(1 / 2 : ℝ)) →
      ∃! μ, ReaderB.IsFreeIsing G (Real.tanh β) μ := by
  intro d hd β hβ V G hG hle
  obtain ⟨e⟩ := hB d hd V G hG
  rw [threshold_eq d hd, ← free_ising_factor_iff_threshold d β hd hβ] at hle
  obtain ⟨Phi, hPhi, hlawF, -⟩ := hle
  have : IsProbabilityMeasure (labelMeasure d) := by rw [labelMeasure_eq]; infer_instance
  refine ⟨((labelMeasure d).map Phi).map (TSinv e spB), ?_, fun ν hν => ?_⟩
  · show ReaderB.IsFreeIsing G _ _
    rw [B_isFreeIsing_iff e β, Measure.map_map (measurable_TS e spB) (measurable_TSinv e spB),
      show TS e spB ∘ TSinv e spB = id from funext (TS_TSinv e spB), Measure.map_id]
    exact hlawF
  · refine B_unique hG.1.connected _ _ _ hν ?_
    rw [B_isFreeIsing_iff e β, Measure.map_map (measurable_TS e spB) (measurable_TSinv e spB),
      show TS e spB ∘ TSinv e spB = id from funext (TS_TSinv e spB), Measure.map_id]
    exact hlawF

end

end ClosureIsing

#print axioms ClosureIsing.closure_A_readingMain
#print axioms ClosureIsing.closure_A_readingPositive
#print axioms ClosureIsing.closure_A_readingStrictConverse
#print axioms ClosureIsing.closure_B_readingMain
#print axioms ClosureIsing.closure_B_readingPositive
#print axioms ClosureIsing.closure_B_readingConverse
#print axioms ClosureIsing.closure_B_readingFreeIsingExists_below
#print axioms ClosureIsing.B_unique
#print axioms ClosureIsing.closure_C_reading_equivalence
#print axioms ClosureIsing.closure_C_reading_positive
#print axioms ClosureIsing.closure_C_reading_converse
#print axioms ClosureIsing.A_iff
#print axioms ClosureIsing.B_conv
#print axioms ClosureIsing.B_pos
#print axioms ClosureIsing.C_conv
#print axioms ClosureIsing.C_pos
