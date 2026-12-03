import Readings.percolation
import ComparatorChallenges.CriticalZ3
import ComparatorChallenges.CriticalPercolation

/-!
# Closure of the `percolation` family (target O, run 2026-12-03T1228Z)

Frozen statements: `OAI.CriticalZ3.critical_no_infinite` (ℤ³ bond and site) and
`OAI.CriticalPercolation.BondGraph.no_percolation_at_criticality` (quasi-transitive bond
graphs). Scope document 213 names only these two results.

## Bridges proved here
* `bondEquiv`: the frozen bond index `Vertex × Fin 3`, `(x,i) ↦ {x, x+e_i}`, is a bijection onto
  any type of nearest-neighbour unordered pairs (readers A, B, C have three different adjacency
  definitions: `∑|xᵢ-yᵢ| = 1`, `fromRel (y = x + Pi.single i 1)`, `∑ natAbs = 1`; `nnA`, `nnB`, `nnC`);
  `infinitePi_reindex` transports the product law (outer measure, every set).
* `parameter_coe`: the frozen clamp is the identity on `[0,1]`.
* `law_apply`: the frozen `setBernoulli Set.univ p` is the product of Bernoulli(p) per bond read
  through `ω ↦ {e | ω e = true}` (every set).
* `F_reach_iff`: `fromEdgeSet` (loops discarded) reachability = `ReflTransGen` of open incidence.
* `crit_eq`, `I_coe_sInf`: the readers' real `sInf` equals the frozen `sInf` in `unitInterval`
  once the set is nonempty (`audit_F_one_mem`, `audit_bond_one_mem`, `audit_site_one_mem`).
* Reader B's simple-graph automorphisms/local finiteness/quasi-transitivity → frozen multigraph
  forms (`B_quasi`, `B_locfin`, `B_full`).

## Auditor results on the frozen statements
* `audit_bond_one_mem`, `audit_site_one_mem`: `p = 1` lies in both frozen critical sets (Dirac
  mass at the all-open configuration), so `bondCritical`, `siteCritical ∈ [0,1]` are genuine
  infima (`audit_bondCritical_mem`, `audit_siteCritical_mem`), not the junk `sInf ∅ = 0`.
* `audit_bondCritical_lt_one`, `audit_siteCritical_lt_one`: the frozen ℤ³ theorem itself forces
  `p_c < 1` for both models (so its content is not carried by a degenerate `p_c = 1`).
* `audit_site_closed`: frozen `SiteConnected` requires `x` open (closed vertex: empty cluster).
* `audit_bond_bijection`: frozen `Bond` ≃ nearest-neighbour edges.
* `audit_F_one_mem`: for infinite connected `G`, `1` is in the frozen critical set, so
  `criticalProbability` is a genuine infimum; when the set is empty (`sInf ∅ = 1`) `hpc` is false.
* `audit_F_vertex`: the vertex form `P_{p_c}(|C_x| = ∞) = 0` follows by monotonicity.
* `law_apply`: `setBernoulli Set.univ p` retains each bond independently with probability `p`.
* Outer measure: all closures transport sets through measurable equivalences
  (`MeasurableEquiv.map_apply`), so no measurability is needed anywhere.

## LINKS (reader theorem → frozen theorem / status)
Reader A
* `reading_cubic_thm_main_bond` → `critical_no_infinite.1`: closed.
* `reading_cubic_thm_main_site` → `critical_no_infinite.2`: closed.
* `reading_cubic_continuity_bond`/`_site` → `critical_no_infinite` + named bridge
  `BondThetaUSC`/`SiteThetaUSC` (upper semicontinuity of `θ`: decreasing limit of the box
  polynomials `P_p(0 ↔ ∂B_n)`): open modulo the bridge (closure proved modulo it).
* `reading_qt_thm_main`, `reading_qt_thm_main_vertex` → `no_percolation_at_criticality`: closed.
* `reading_qt_joint_gluing`: no frozen statement; not mentioned in scope document 213:
  undisclosed.
* `reading_qt_joint_gluing_min`: closed (order theory, no frozen theorem needed).
* `reading_qt_cor_lattices` → `no_percolation_at_criticality` + named bridges `LatticeStructA d`
  (connected, locally finite, quasi-transitive: elementary, not done) and `PeierlsA d`
  (`p_c(ℤ^d) < 1`). Scope document 213 discloses only ℤ³ and the general theorem.
Reader B
* `readingBondSetNonempty`, `readingSiteSetNonempty`, `readingPcIsGLB`: closed directly.
* `readingEventsMeasurable`, `readingConnMeasurable`: no frozen statement (reader auxiliary claims,
  true; missing: countability of walks and measurability of `Set.Infinite` of a countable union of
  cylinder events); open, not needed by any closure (outer measure used throughout).
* `readingCubicBond`, `readingCubicSite`, `readingCubicBondOrigin`, `readingCubicSiteOrigin` →
  `critical_no_infinite`: closed.
* `readingCubicSameThreshold`: named bridge `BondTranslationInvariance`,
  `SiteTranslationInvariance` (translation invariance of `θ_x`); closed modulo them.
* `readingCubicBondContinuity`/`SiteContinuity`: modulo `BondThetaUSC`/`SiteThetaUSC`.
* `readingQTMain`, `readingQTMainVertex` → `no_percolation_at_criticality`: closed.
* `readingLattices`, `readingLatticeHypotheses`: modulo `LatticeStructB`, `PeierlsB`.
* `readingJointGluing`: no frozen statement, undisclosed. `readingJointGluingMin`: closed.
Reader C
* `reading_cubic_bond`, `reading_cubic_site` → `critical_no_infinite`: closed.
* `reading_cubic_bond_continuity`/`_site_continuity`: modulo `BondThetaUSC`/`SiteThetaUSC`
  (reader C's `θ` is `0` off `[0,1]`; squeezed below the frozen `θ`).
* `reading_qt_no_infinite_cluster`, `reading_qt_each_vertex` → `no_percolation_at_criticality`:
  closed.
* `reading_joint_gluing`: no frozen statement, undisclosed.
* `reading_lattices`: modulo `LatticeStructC`, `PeierlsC`.
-/

namespace PercClosure

open MeasureTheory ProbabilityTheory Filter Topology

/-! ## General tools -/

/-- Reindexing a product of one fixed probability measure along a bijection of the index types
(outer measure, arbitrary sets). -/
theorem infinitePi_reindex {α ι β : Type*} [MeasurableSpace β] (ν : Measure β)
    [IsProbabilityMeasure ν] (e : α ≃ ι) (S : Set (ι → β)) :
    Measure.infinitePi (fun _ : ι => ν) S =
      Measure.infinitePi (fun _ : α => ν) ((fun ω : α → β => fun i => ω (e.symm i)) ⁻¹' S) := by
  rw [← Measure.infinitePi_map_piCongrLeft (X := fun _ : ι => β) (fun _ : ι => ν) e,
    MeasurableEquiv.map_apply]
  congr 1
  ext ω
  simp only [Set.mem_preimage]
  have : (MeasurableEquiv.piCongrLeft (fun _ : ι => β) e) ω = fun i => ω (e.symm i) := by
    funext i
    obtain ⟨a, rfl⟩ := e.surjective i
    rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, Equiv.symm_apply_apply]
  rw [this]

/-- The real infimum of the coercion of a nonempty subset of `[0,1]` is the coercion of its
infimum in `unitInterval`. -/
theorem I_coe_sInf (S : Set unitInterval) (hS : S.Nonempty) :
    ((sInf S : unitInterval) : ℝ) = sInf ((↑) '' S : Set ℝ) := by
  have hb : BddBelow ((↑) '' S : Set ℝ) := ⟨0, fun _ ⟨q, _, h⟩ => h ▸ q.2.1⟩
  apply le_antisymm
  · apply le_csInf (hS.image _)
    rintro _ ⟨q, hq, rfl⟩
    exact Subtype.coe_le_coe.mpr (sInf_le hq)
  · have h0 : (0 : ℝ) ≤ sInf ((↑) '' S : Set ℝ) := le_csInf (hS.image _) (fun _ ⟨q, _, h⟩ => h ▸ q.2.1)
    obtain ⟨q0, hq0⟩ := hS
    have h1 : sInf ((↑) '' S : Set ℝ) ≤ 1 := (csInf_le hb ⟨q0, hq0, rfl⟩).trans q0.2.2
    have : (⟨_, h0, h1⟩ : unitInterval) ≤ sInf S :=
      le_sInf (fun q hq => Subtype.coe_le_coe.mp (csInf_le hb ⟨q, hq, rfl⟩))
    exact Subtype.coe_le_coe.mpr this

/-- Product of Bernoulli laws at `p = 1`: the Dirac mass at the all-open configuration. -/
theorem infinitePi_ber_one {ι : Type*} :
    Measure.infinitePi (fun _ : ι => bernoulliMeasure true false (1 : unitInterval)) =
      Measure.dirac (fun _ => true) := by
  simp only [bernoulliMeasure_one]
  exact Measure.infinitePi_dirac (fun _ : ι => true)

/-- `ReflTransGen` is unchanged by deleting loops. -/
theorem rtg_mono {V : Type*} {R R' : V → V → Prop} (h : ∀ a b, R a b → R' a b) {x y : V}
    (hx : Relation.ReflTransGen R x y) : Relation.ReflTransGen R' x y := by
  induction hx with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (h _ _ hbc)

theorem rtg_ne_iff {V : Type*} (R : V → V → Prop) (x y : V) :
    Relation.ReflTransGen (fun a b => R a b ∧ a ≠ b) x y ↔ Relation.ReflTransGen R x y := by
  constructor
  · exact rtg_mono (fun a b h => h.1)
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail ⟨hbc, hb⟩

theorem rtg_congr {V : Type*} {R R' : V → V → Prop} (h : ∀ a b, R a b ↔ R' a b) (x y : V) :
    Relation.ReflTransGen R x y ↔ Relation.ReflTransGen R' x y :=
  ⟨rtg_mono (fun a b => (h a b).1), rtg_mono (fun a b => (h a b).2)⟩

/-- Open walks (edge predicate) are the `ReflTransGen` of open adjacency. -/
theorem walk_edges_iff {V : Type*} (G : SimpleGraph V) (Q : Sym2 V → Prop) (x y : V) :
    (∃ w : G.Walk x y, ∀ e ∈ w.edges, Q e) ↔
      Relation.ReflTransGen (fun a b => G.Adj a b ∧ Q s(a, b)) x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact Relation.ReflTransGen.refl
    | cons h p ih =>
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, forall_eq_or_imp] at hw
      exact Relation.ReflTransGen.head ⟨h, hw.1⟩ (ih hw.2)
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨SimpleGraph.Walk.nil, by simp⟩
    | head hab _ ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨SimpleGraph.Walk.cons hab.1 w, ?_⟩
      simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hab.2, hw⟩

/-- Open walks (vertex predicate, endpoints included). -/
theorem walk_support_iff {V : Type*} (G : SimpleGraph V) (Q : V → Prop) (x y : V) :
    (∃ w : G.Walk x y, ∀ v ∈ w.support, Q v) ↔
      Q x ∧ Relation.ReflTransGen (fun a b => G.Adj a b ∧ Q b) x y := by
  constructor
  · rintro ⟨w, hw⟩
    induction w with
    | nil => exact ⟨hw _ (by simp), Relation.ReflTransGen.refl⟩
    | cons h p ih =>
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hw
      obtain ⟨hq, hr⟩ := ih hw.2
      exact ⟨hw.1, Relation.ReflTransGen.head ⟨h, hq⟩ hr⟩
  · rintro ⟨hx, h⟩
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨SimpleGraph.Walk.nil, by simpa using hx⟩
    | head hab _ ih =>
      obtain ⟨w, hw⟩ := ih hab.2
      refine ⟨SimpleGraph.Walk.cons hab.1 w, ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨hx, hw⟩

/-- Site paths: requiring both endpoints open at each step is the same as requiring the target
open, given the start open. -/
theorem rtg_site_iff {V : Type*} (N : V → V → Prop) (ω : V → Bool) (x y : V) (hx : ω x = true) :
    Relation.ReflTransGen (fun a b => N a b ∧ ω a = true ∧ ω b = true) x y ↔
      Relation.ReflTransGen (fun a b => N a b ∧ ω b = true) x y := by
  constructor
  · exact rtg_mono (fun a b h => ⟨h.1, h.2.2⟩)
  · intro h
    have key : ω y = true ∧
        Relation.ReflTransGen (fun a b => N a b ∧ ω a = true ∧ ω b = true) x y := by
      induction h with
      | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
      | tail _ hbc ih => exact ⟨hbc.2, ih.2.tail ⟨hbc.1, ih.1, hbc.2⟩⟩
    exact key.2

/-! ## Part 1: the cubic lattice (`OAI.CriticalZ3`) -/

section Cubic
open OAI.CriticalZ3

/-- `parameter` is the identity on `[0,1]` (the clamp only acts outside). -/
theorem parameter_coe (p : unitInterval) : parameter (p : ℝ) = p := by
  apply Subtype.ext
  simp only [parameter]
  rw [min_eq_right p.2.2, max_eq_right p.2.1]

theorem parameter_of_mem (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) : parameter p = ⟨p, hp⟩ :=
  parameter_coe ⟨p, hp⟩

theorem step_apply (x : Vertex) (i j : Fin 3) : step x i j = x j + if i = j then 1 else 0 := rfl

theorem step_ne (x : Vertex) (i : Fin 3) : step x i ≠ x := by
  intro h
  have := congrFun h i
  simp [step] at this

theorem step_step_ne (x : Vertex) (i j : Fin 3) : step (step x i) j ≠ x := by
  intro h
  have := congrFun h i
  simp only [step] at this
  split_ifs at this <;> omega

theorem step_inj (x : Vertex) {i j : Fin 3} (h : step x i = step x j) : i = j := by
  have := congrFun h i
  simp only [step] at this
  by_contra hij
  simp [Ne.symm hij] at this

/-- The frozen bond index: `(x, i)` is the edge `{x, x + e_i}`; this is a bijection onto any
type of nearest-neighbour unordered pairs. -/
noncomputable def bondEquiv (P : Sym2 Vertex → Prop) (hP : ∀ x y, P s(x, y) ↔ NearestNeighbor x y) :
    Bond ≃ {e // P e} :=
  Equiv.ofBijective (fun b => ⟨s(b.1, step b.1 b.2), (hP _ _).2 ⟨b.2, Or.inl rfl⟩⟩) <| by
    constructor
    · rintro ⟨x, i⟩ ⟨y, j⟩ h
      simp only [Subtype.mk.injEq, Sym2.eq_iff] at h
      rcases h with ⟨rfl, h⟩ | ⟨h1, h2⟩
      · rw [step_inj x h]
      · exact absurd (h1 ▸ h2 : step (step y j) i = y) (step_step_ne y j i)
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨i, h | h⟩ := (hP x y).1 he
        · exact ⟨(x, i), by simp [h]⟩
        · exact ⟨(y, i), by simp [h, Sym2.eq_swap]⟩

/-- Transport of configurations from the frozen bond index to a reader's edge type. -/
noncomputable def toEdges (P : Sym2 Vertex → Prop) (hP : ∀ x y, P s(x, y) ↔ NearestNeighbor x y)
    (ω : BondConfig) : {e // P e} → Bool :=
  fun e => ω ((bondEquiv P hP).symm e)

theorem open_iff (P : Sym2 Vertex → Prop) (hP : ∀ x y, P s(x, y) ↔ NearestNeighbor x y)
    (ω : BondConfig) (a b : Vertex) :
    (∃ e : {e // P e}, e.1 = s(a, b) ∧ toEdges P hP ω e = true) ↔ BondOpen ω a b := by
  have key : ∀ (x : Vertex) (i : Fin 3) (h : P s(x, step x i)),
      (bondEquiv P hP).symm ⟨s(x, step x i), h⟩ = (x, i) := by
    intro x i h
    rw [Equiv.symm_apply_eq]
    rfl
  constructor
  · rintro ⟨⟨e, he⟩, rfl, hω⟩
    obtain ⟨i, h | h⟩ := (hP a b).1 he
    · subst h
      left; exact ⟨i, rfl, by simpa [toEdges, key] using hω⟩
    · subst h
      right
      refine ⟨i, rfl, ?_⟩
      have he' : P s(b, step b i) := by rwa [Sym2.eq_swap]
      have : (⟨s(step b i, b), he⟩ : {e // P e}) = ⟨s(b, step b i), he'⟩ :=
        Subtype.ext Sym2.eq_swap
      simpa [toEdges, this, key] using hω
  · rintro (⟨i, rfl, hω⟩ | ⟨i, rfl, hω⟩)
    · have h := (hP a (step a i)).2 ⟨i, Or.inl rfl⟩
      exact ⟨⟨_, h⟩, rfl, by simpa [toEdges, key] using hω⟩
    · have h := (hP b (step b i)).2 ⟨i, Or.inl rfl⟩
      have h' : P s(step b i, b) := by rwa [Sym2.eq_swap]
      refine ⟨⟨_, h'⟩, rfl, ?_⟩
      have : (⟨s(step b i, b), h'⟩ : {e // P e}) = ⟨s(b, step b i), h⟩ :=
        Subtype.ext Sym2.eq_swap
      simpa [toEdges, this, key] using hω

theorem conn_iff (P : Sym2 Vertex → Prop) (hP : ∀ x y, P s(x, y) ↔ NearestNeighbor x y)
    (ω : BondConfig) (x y : Vertex) :
    Relation.ReflTransGen (fun a b => ∃ e : {e // P e}, e.1 = s(a, b) ∧ toEdges P hP ω e = true)
      x y ↔ BondConnected ω x y :=
  rtg_congr (open_iff P hP ω) x y

/-- Law transport: a reader's product law on its edge type, at `p ∈ [0,1]`, is the frozen
`bondLaw p` pulled back along `toEdges` (for every set, outer measure). -/
theorem bondLaw_transport (P : Sym2 Vertex → Prop) (hP : ∀ x y, P s(x, y) ↔ NearestNeighbor x y)
    (p : unitInterval) (S : Set ({e // P e} → Bool)) :
    Measure.infinitePi (fun _ : {e // P e} => bernoulliMeasure true false p) S =
      bondLaw (p : ℝ) (toEdges P hP ⁻¹' S) := by
  rw [infinitePi_reindex _ (bondEquiv P hP), bondLaw, parameter_coe]
  rfl

theorem siteLaw_coe (p : unitInterval) :
    siteLaw (p : ℝ) = Measure.infinitePi (fun _ : Vertex => bernoulliMeasure true false p) := by
  rw [siteLaw, parameter_coe]

/-! ### Auditor: the frozen critical sets contain `p = 1` (no junk `sInf ∅ = 0`) -/

/-- The points `n • e_0`. -/
def ray (n : ℕ) : Vertex := fun j => if j = 0 then (n : ℤ) else 0

theorem ray_injective : Function.Injective ray := by
  intro m n h
  have := congrFun h 0
  simp [ray] at this
  exact_mod_cast this

theorem step_ray (n : ℕ) : step (ray n) 0 = ray (n + 1) := by
  funext j
  simp only [step, ray]
  by_cases h : j = 0
  · subst h; simp
  · simp [h, Ne.symm h]

theorem bond_allOpen_infinite : (bondCluster (fun _ => true) 0).Infinite := by
  refine Set.infinite_of_injective_forall_mem ray_injective (fun n => ?_)
  change BondConnected (fun _ => true) 0 (ray n)
  induction n with
  | zero =>
    have : ray 0 = 0 := by funext j; simp [ray]
    rw [this]
    first | done | exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail (Or.inl ⟨0, (step_ray n).symm, rfl⟩)

theorem site_allOpen_infinite : (siteCluster (fun _ => true) 0).Infinite := by
  refine Set.infinite_of_injective_forall_mem ray_injective (fun n => ?_)
  change SiteConnected (fun _ => true) 0 (ray n)
  refine ⟨rfl, ?_⟩
  induction n with
  | zero =>
    have : ray 0 = 0 := by funext j; simp [ray]
    rw [this]
    first | done | exact Relation.ReflTransGen.refl
  | succ n ih => exact ih.tail ⟨⟨0, Or.inl (step_ray n).symm⟩, rfl, rfl⟩

theorem bondLaw_one : bondLaw 1 = Measure.dirac (fun _ => true) := by
  have : parameter 1 = 1 := parameter_coe 1
  rw [bondLaw, this]; exact infinitePi_ber_one

theorem siteLaw_one : siteLaw 1 = Measure.dirac (fun _ => true) := by
  have : parameter 1 = 1 := parameter_coe 1
  rw [siteLaw, this]; exact infinitePi_ber_one

/-- Auditor: `1` belongs to the set whose infimum is `bondCritical`. -/
theorem audit_bond_one_mem :
    (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < bondLaw p (bondInfiniteAt 0)} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [bondLaw_one, Measure.dirac_apply_of_mem bond_allOpen_infinite]
  exact one_pos

theorem audit_site_one_mem :
    (1 : ℝ) ∈ {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ 0 < siteLaw p (siteInfiniteAt 0)} := by
  refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [siteLaw_one, Measure.dirac_apply_of_mem site_allOpen_infinite]
  exact one_pos

theorem audit_bondCritical_mem : bondCritical ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, audit_bond_one_mem⟩ (fun _ h => h.1.1),
    csInf_le ⟨0, fun _ h => h.1.1⟩ audit_bond_one_mem⟩

theorem audit_siteCritical_mem : siteCritical ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csInf ⟨1, audit_site_one_mem⟩ (fun _ h => h.1.1),
    csInf_le ⟨0, fun _ h => h.1.1⟩ audit_site_one_mem⟩

/-- Auditor: in the frozen site model a closed vertex has an empty cluster (zero-length paths
need the vertex open, as printed). -/
theorem audit_site_closed (ω : SiteConfig) (x : Vertex) (hx : ω x = false) :
    siteCluster ω x = ∅ := by
  ext y; simp [siteCluster, SiteConnected, hx]

/-- Auditor: the frozen bond index `Vertex × Fin 3` is in bijection with the nearest-neighbour
edges (`bondEquiv` with `P = fun e => ∃ x y, e = s(x,y) ∧ NearestNeighbor x y`). -/
theorem audit_bond_bijection :
    Nonempty (Bond ≃ {e : Sym2 Vertex // ∃ x y, e = s(x, y) ∧ NearestNeighbor x y}) := by
  refine ⟨bondEquiv _ (fun x y => ⟨?_, fun h => ⟨x, y, rfl, h⟩⟩)⟩
  rintro ⟨a, b, hab, h⟩
  rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h
  · obtain ⟨i, h | h⟩ := h
    · exact ⟨i, Or.inr h⟩
    · exact ⟨i, Or.inl h⟩

/-- The frozen theorem, as null sets. -/
theorem frozen_bond_null :
    bondLaw bondCritical {ω | ¬ ∀ x : Vertex, (bondCluster ω x).Finite} = 0 :=
  ae_iff.1 critical_no_infinite.1

theorem frozen_site_null :
    siteLaw siteCritical {ω | ¬ ∀ x : Vertex, (siteCluster ω x).Finite} = 0 :=
  ae_iff.1 critical_no_infinite.2

theorem frozen_bond_theta_zero : bondLaw bondCritical (bondInfiniteAt 0) = 0 :=
  measure_mono_null (fun ω (h : ω ∈ bondInfiniteAt 0)
    (hall : ∀ x : Vertex, (bondCluster ω x).Finite) => h (hall 0)) frozen_bond_null

theorem frozen_site_theta_zero : siteLaw siteCritical (siteInfiniteAt 0) = 0 :=
  measure_mono_null (fun ω (h : ω ∈ siteInfiniteAt 0)
    (hall : ∀ x : Vertex, (siteCluster ω x).Finite) => h (hall 0)) frozen_site_null

/-- Auditor: the frozen theorem itself forces `p_c^bond(ℤ³) < 1` (at `p = 1` every bond is open
and the cluster of the origin is infinite, so `p_c = 1` would contradict `critical_no_infinite`). -/
theorem audit_bondCritical_lt_one : bondCritical < 1 := by
  rcases lt_or_eq_of_le audit_bondCritical_mem.2 with h | h
  · exact h
  · exfalso
    have := frozen_bond_null
    have hm : (fun _ => true : BondConfig) ∈ {ω : BondConfig | ¬ ∀ x : Vertex, (bondCluster ω x).Finite} :=
      fun hall => bond_allOpen_infinite (hall 0)
    rw [h, bondLaw_one, Measure.dirac_apply_of_mem hm] at this
    exact one_ne_zero this

theorem audit_siteCritical_lt_one : siteCritical < 1 := by
  rcases lt_or_eq_of_le audit_siteCritical_mem.2 with h | h
  · exact h
  · exfalso
    have := frozen_site_null
    have hm : (fun _ => true : SiteConfig) ∈ {ω : SiteConfig | ¬ ∀ x : Vertex, (siteCluster ω x).Finite} :=
      fun hall => site_allOpen_infinite (hall 0)
    rw [h, siteLaw_one, Measure.dirac_apply_of_mem hm] at this
    exact one_ne_zero this

/-! ### Named bridge for the continuity consequence (not proved here)

`θ(p) = P_p(0 ↔ ∞)` is the decreasing limit of the box probabilities `P_p(0 ↔ ∂B_n)`, each a
polynomial in `p`, hence upper semicontinuous; with `θ(p_c) = 0` (frozen theorem) this gives
`θ(p) → 0` as `p → p_c`. The missing Lean fact is the upper semicontinuity (cylinder events of
`Measure.infinitePi` are polynomials in `p`, continuity from above of the measure). -/
def BondThetaUSC : Prop :=
  UpperSemicontinuous (fun p : ℝ => bondLaw p (bondInfiniteAt 0))

def SiteThetaUSC : Prop :=
  UpperSemicontinuous (fun p : ℝ => siteLaw p (siteInfiniteAt 0))

theorem tendsto_of_usc_zero {f : ℝ → ENNReal} {a : ℝ} (hf : UpperSemicontinuousAt f a)
    (h0 : f a = 0) : Tendsto f (𝓝 a) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have := hf ε (by show f a < ε; rw [h0]; exact hε)
  filter_upwards [this] with x hx using hx.le

theorem frozen_bond_continuity (h : BondThetaUSC) :
    Tendsto (fun p : ℝ => bondLaw p (bondInfiniteAt 0)) (𝓝 bondCritical) (𝓝 0) :=
  tendsto_of_usc_zero (h bondCritical) frozen_bond_theta_zero

theorem frozen_site_continuity (h : SiteThetaUSC) :
    Tendsto (fun p : ℝ => siteLaw p (siteInfiniteAt 0)) (𝓝 siteCritical) (𝓝 0) :=
  tendsto_of_usc_zero (h siteCritical) frozen_site_theta_zero

/-! ### Nearest-neighbour adjacencies of the three readers -/

theorem nn_iff_coords (x y : Vertex) : NearestNeighbor x y ↔
    (y 0 = x 0 + 1 ∧ y 1 = x 1 ∧ y 2 = x 2) ∨ (x 0 = y 0 + 1 ∧ y 1 = x 1 ∧ y 2 = x 2) ∨
    (y 1 = x 1 + 1 ∧ y 0 = x 0 ∧ y 2 = x 2) ∨ (x 1 = y 1 + 1 ∧ y 0 = x 0 ∧ y 2 = x 2) ∨
    (y 2 = x 2 + 1 ∧ y 0 = x 0 ∧ y 1 = x 1) ∨ (x 2 = y 2 + 1 ∧ y 0 = x 0 ∧ y 1 = x 1) := by
  constructor
  · rintro ⟨i, h | h⟩ <;> subst h <;> fin_cases i <;> simp [step]
  · intro h
    rcases h with h | h | h | h | h | h
    · refine ⟨0, Or.inl ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega
    · refine ⟨0, Or.inr ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega
    · refine ⟨1, Or.inl ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega
    · refine ⟨1, Or.inr ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega
    · refine ⟨2, Or.inl ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega
    · refine ⟨2, Or.inr ?_⟩; funext j; fin_cases j <;> simp [step] <;> omega

theorem nn_symm {x y : Vertex} (h : NearestNeighbor x y) : NearestNeighbor y x := by
  obtain ⟨i, h | h⟩ := h
  · exact ⟨i, Or.inr h⟩
  · exact ⟨i, Or.inl h⟩

theorem abs3_aux (a b c : ℤ) (h : |a| + |b| + |c| = 1) :
    (a = -1 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b = -1 ∧ c = 0) ∨
    (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1) ∨ (a = 0 ∧ b = 0 ∧ c = 1) := by
  have ha : |a| ≤ 1 := by have := abs_nonneg b; have := abs_nonneg c; linarith
  have hb : |b| ≤ 1 := by have := abs_nonneg a; have := abs_nonneg c; linarith
  have hc : |c| ≤ 1 := by have := abs_nonneg a; have := abs_nonneg b; linarith
  rw [abs_le] at ha hb hc
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  obtain ⟨hc1, hc2⟩ := hc
  interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all

theorem abs3_aux2 (a b c : ℤ) (h : (a = -1 ∧ b = 0 ∧ c = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0) ∨
    (a = 0 ∧ b = -1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 0 ∧ c = -1) ∨
    (a = 0 ∧ b = 0 ∧ c = 1)) : |a| + |b| + |c| = 1 := by
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> norm_num

/-- Reader A (and C after casting): `∑ |x i - y i| = 1`. -/
theorem nnA (x y : Fin 3 → ℤ) : (∑ i, |x i - y i| = 1) ↔ NearestNeighbor x y := by
  rw [nn_iff_coords, Fin.sum_univ_three]
  constructor
  · intro h
    rcases abs3_aux _ _ _ h with h | h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · intro h
    apply abs3_aux2
    rcases h with h | h | h | h | h | h
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (Or.inl (by omega)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))

theorem nnC (x y : Fin 3 → ℤ) : ReaderC.NN x y ↔ NearestNeighbor x y := by
  rw [ReaderC.NN, ← nnA]
  have key : ((∑ i, (x i - y i).natAbs : ℕ) : ℤ) = ∑ i, |x i - y i| := by
    push_cast [Int.natCast_natAbs]; rfl
  constructor
  · intro h
    rw [← key, h]; rfl
  · intro h
    rw [← key] at h
    exact_mod_cast h

theorem single_eq_step (x : Vertex) (i : Fin 3) : x + Pi.single i 1 = step x i := by
  funext j
  simp only [Pi.add_apply, Pi.single_apply, step]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem nnB (x y : Fin 3 → ℤ) : (ReaderB.latticeGraph 3).Adj x y ↔ NearestNeighbor x y := by
  simp only [ReaderB.latticeGraph, SimpleGraph.fromRel_adj, single_eq_step]
  constructor
  · rintro ⟨_, ⟨i, h⟩ | ⟨i, h⟩⟩
    · exact ⟨i, Or.inl h⟩
    · exact ⟨i, Or.inr h⟩
  · rintro ⟨i, h | h⟩
    · exact ⟨fun hxy => by subst hxy; exact step_ne _ i h.symm, Or.inl ⟨i, h⟩⟩
    · exact ⟨fun hxy => by subst hxy; exact step_ne _ i h.symm, Or.inr ⟨i, h⟩⟩

theorem edgeP_of_adj (G : SimpleGraph Vertex) (hG : ∀ x y, G.Adj x y ↔ NearestNeighbor x y) :
    ∀ x y, (s(x, y) ∈ G.edgeSet) ↔ NearestNeighbor x y := fun x y =>
  (SimpleGraph.mem_edgeSet G).trans (hG x y)

theorem symP (N : Vertex → Vertex → Prop) (hN : ∀ x y, N x y ↔ NearestNeighbor x y) :
    ∀ x y, (∃ a b, s(x, y) = s(a, b) ∧ N a b) ↔ NearestNeighbor x y := by
  intro x y
  constructor
  · rintro ⟨a, b, hab, h⟩
    rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (hN _ _).1 h
    · exact nn_symm ((hN _ _).1 h)
  · intro h; exact ⟨x, y, rfl, (hN _ _).2 h⟩

/-! ### Generic bond and site connection lemmas -/

theorem edge_rel_iff {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet → Bool) (a b : V) :
    (G.Adj a b ∧ ∃ h : s(a, b) ∈ G.edgeSet, ω ⟨_, h⟩ = true) ↔
      ∃ e : G.edgeSet, e.1 = s(a, b) ∧ ω e = true := by
  constructor
  · rintro ⟨_, h, hω⟩; exact ⟨⟨_, h⟩, rfl, hω⟩
  · rintro ⟨⟨e, he⟩, rfl, hω⟩; exact ⟨(SimpleGraph.mem_edgeSet G).1 he, he, hω⟩

theorem walkconn_iff {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x y : V) :
    (∃ w : G.Walk x y, ∀ e ∈ w.edges, ∃ h : e ∈ G.edgeSet, ω ⟨e, h⟩ = true) ↔
      Relation.ReflTransGen (fun a b => ∃ e : G.edgeSet, e.1 = s(a, b) ∧ ω e = true) x y :=
  (walk_edges_iff G _ x y).trans (rtg_congr (edge_rel_iff G ω) x y)

theorem walkconnA_iff {V : Type*} (G : SimpleGraph V) (ω : G.edgeSet → Bool) (x y : V) :
    (∃ w : G.Walk x y, ∀ e (he : e ∈ w.edges), ω ⟨e, w.edges_subset_edgeSet he⟩ = true) ↔
      Relation.ReflTransGen (fun a b => ∃ e : G.edgeSet, e.1 = s(a, b) ∧ ω e = true) x y := by
  rw [← walkconn_iff]
  constructor
  · rintro ⟨w, hw⟩; exact ⟨w, fun e he => ⟨_, hw e he⟩⟩
  · rintro ⟨w, hw⟩; exact ⟨w, fun e he => by obtain ⟨h, hω⟩ := hw e he; exact hω⟩

theorem site_rtg_iff (N : Vertex → Vertex → Prop) (hN : ∀ x y, N x y ↔ NearestNeighbor x y)
    (ω : SiteConfig) (x y : Vertex) :
    (ω x = true ∧ Relation.ReflTransGen (fun a b => N a b ∧ ω b = true) x y) ↔
      SiteConnected ω x y := by
  unfold SiteConnected SiteOpen
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, (rtg_site_iff NearestNeighbor ω x y hx).2 ?_⟩
    exact rtg_mono (fun a b h => ⟨(hN a b).1 h.1, h.2⟩) h
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    exact rtg_mono (fun a b h => ⟨(hN a b).2 h.1, h.2⟩) ((rtg_site_iff NearestNeighbor ω x y hx).1 h)

theorem site_walk_iff (G : SimpleGraph Vertex) (hG : ∀ x y, G.Adj x y ↔ NearestNeighbor x y)
    (ω : SiteConfig) (x y : Vertex) :
    (∃ w : G.Walk x y, ∀ v ∈ w.support, ω v = true) ↔ SiteConnected ω x y :=
  (walk_support_iff G (fun v => ω v = true) x y).trans (site_rtg_iff G.Adj hG ω x y)

/-! ### Reader A, cubic -/

theorem hPA : ∀ x y, (s(x, y) ∈ ReaderA.cubic.edgeSet) ↔ NearestNeighbor x y :=
  edgeP_of_adj ReaderA.cubic nnA

theorem A_bondCluster (ω : BondConfig) (x : Vertex) :
    ReaderA.bondCluster (toEdges (· ∈ ReaderA.cubic.edgeSet) hPA ω) x = bondCluster ω x := by
  ext y
  exact (walkconnA_iff ReaderA.cubic _ x y).trans (conn_iff _ hPA ω x y)

theorem A_bondLaw (p : unitInterval) (S : Set (ReaderA.CubicEdge → Bool)) :
    ReaderA.bondLaw p S = bondLaw (p : ℝ) (toEdges (· ∈ ReaderA.cubic.edgeSet) hPA ⁻¹' S) :=
  bondLaw_transport (· ∈ ReaderA.cubic.edgeSet) hPA p S

theorem A_bondTheta (p : unitInterval) : ReaderA.bondTheta p = bondLaw (p : ℝ) (bondInfiniteAt 0) := by
  rw [ReaderA.bondTheta, A_bondLaw]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq, A_bondCluster, bondInfiniteAt]

theorem A_bondPc : ((ReaderA.bondPc : unitInterval) : ℝ) = bondCritical := by
  show ReaderA.critReal ReaderA.bondTheta = bondCritical
  unfold ReaderA.critReal bondCritical
  congr 1
  ext p
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [A_bondTheta] at h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [A_bondTheta]⟩

theorem closure_A_cubic_thm_main_bond : type_of% @ReaderA.reading_cubic_thm_main_bond := by
  rw [ae_iff, A_bondLaw, A_bondPc]
  convert frozen_bond_null using 2
  ext ω
  simp only [Set.mem_preimage, Set.mem_setOf_eq, A_bondCluster]

theorem closure_A_cubic_continuity_bond (hUSC : BondThetaUSC) :
    type_of% @ReaderA.reading_cubic_continuity_bond := by
  have h1 : Tendsto (fun p : unitInterval => (p : ℝ)) (𝓝[>] ReaderA.bondPc) (𝓝 bondCritical) := by
    rw [← A_bondPc]
    exact (continuous_subtype_val.tendsto _).mono_left nhdsWithin_le_nhds
  have := (frozen_bond_continuity hUSC).comp h1
  refine this.congr (fun p => ?_)
  simp only [Function.comp_apply, A_bondTheta]

theorem A_siteCluster (ω : SiteConfig) (x : Vertex) :
    ReaderA.siteCluster ω x = siteCluster ω x := by
  ext y
  exact site_walk_iff ReaderA.cubic nnA ω x y

theorem A_siteTheta (p : unitInterval) : ReaderA.siteTheta p = siteLaw (p : ℝ) (siteInfiniteAt 0) := by
  rw [ReaderA.siteTheta, siteLaw_coe]
  show Measure.infinitePi _ _ = _
  congr 1
  ext ω
  simp only [Set.mem_setOf_eq, A_siteCluster, siteInfiniteAt]

theorem A_sitePc : ((ReaderA.sitePc : unitInterval) : ℝ) = siteCritical := by
  show ReaderA.critReal ReaderA.siteTheta = siteCritical
  unfold ReaderA.critReal siteCritical
  congr 1
  ext p
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [A_siteTheta] at h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [A_siteTheta]⟩

theorem closure_A_cubic_thm_main_site : type_of% @ReaderA.reading_cubic_thm_main_site := by
  rw [ae_iff]
  have : ReaderA.siteLaw ReaderA.sitePc = siteLaw siteCritical := by
    rw [← A_sitePc, siteLaw_coe]; rfl
  rw [this]
  convert frozen_site_null using 2
  ext ω
  simp only [Set.mem_setOf_eq, A_siteCluster]

theorem closure_A_cubic_continuity_site (hUSC : SiteThetaUSC) :
    type_of% @ReaderA.reading_cubic_continuity_site := by
  have h1 : Tendsto (fun p : unitInterval => (p : ℝ)) (𝓝[>] ReaderA.sitePc) (𝓝 siteCritical) := by
    rw [← A_sitePc]
    exact (continuous_subtype_val.tendsto _).mono_left nhdsWithin_le_nhds
  have := (frozen_site_continuity hUSC).comp h1
  refine this.congr (fun p => ?_)
  simp only [Function.comp_apply, A_siteTheta]

/-! ### Reader B, cubic -/

theorem hPB : ∀ x y, (s(x, y) ∈ ReaderB.Z3.edgeSet) ↔ NearestNeighbor x y :=
  edgeP_of_adj ReaderB.Z3 nnB

theorem B_bondCluster (ω : BondConfig) (x : Vertex) :
    ReaderB.bondCluster (G := ReaderB.Z3) (toEdges (· ∈ ReaderB.Z3.edgeSet) hPB ω) x =
      bondCluster ω x := by
  ext y
  exact (walkconn_iff ReaderB.Z3 _ x y).trans (conn_iff _ hPB ω x y)

theorem B_bondLaw (p : unitInterval) (S : Set (ReaderB.BondConfig ReaderB.Z3)) :
    ReaderB.bondMeasure ReaderB.Z3 p S = bondLaw (p : ℝ) (toEdges (· ∈ ReaderB.Z3.edgeSet) hPB ⁻¹' S) :=
  bondLaw_transport (· ∈ ReaderB.Z3.edgeSet) hPB p S

theorem B_bondAt (p : unitInterval) (x : Vertex) :
    ReaderB.bondMeasure ReaderB.Z3 p (ReaderB.bondInfAt ReaderB.Z3 x) =
      bondLaw (p : ℝ) (bondInfiniteAt x) := by
  rw [B_bondLaw]
  congr 1
  ext ω
  simp only [Set.mem_preimage, ReaderB.bondInfAt, Set.mem_setOf_eq, B_bondCluster, bondInfiniteAt]

theorem B_bondAny (p : unitInterval) :
    ReaderB.bondMeasure ReaderB.Z3 p (ReaderB.bondInfAny ReaderB.Z3) =
      bondLaw (p : ℝ) {ω | ∃ x, (bondCluster ω x).Infinite} := by
  rw [B_bondLaw]
  congr 1
  ext ω
  simp only [Set.mem_preimage, ReaderB.bondInfAny, Set.mem_setOf_eq, B_bondCluster]

theorem B_pcBondAt : ((ReaderB.pcBondAt ReaderB.Z3 0 : unitInterval) : ℝ) = bondCritical := by
  unfold ReaderB.pcBondAt
  rw [I_coe_sInf _ ⟨1, by
    show 0 < ReaderB.bondMeasure ReaderB.Z3 1 (ReaderB.bondInfAt ReaderB.Z3 0)
    rw [B_bondAt]; exact audit_bond_one_mem.2⟩]
  unfold bondCritical
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.2, ?_⟩
    have : 0 < ReaderB.bondMeasure ReaderB.Z3 q (ReaderB.bondInfAt ReaderB.Z3 0) := hq
    rwa [B_bondAt] at this
  · rintro ⟨hp, h⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    show 0 < ReaderB.bondMeasure ReaderB.Z3 _ (ReaderB.bondInfAt ReaderB.Z3 0)
    rw [B_bondAt]; exact h

theorem closure_B_cubic_bond : type_of% @ReaderB.readingCubicBond := by
  rw [B_bondAny, B_pcBondAt]
  refine measure_mono_null ?_ frozen_bond_null
  rintro ω ⟨x, hx⟩ hall
  exact hx (hall x)

theorem closure_B_cubic_bond_origin : type_of% @ReaderB.readingCubicBondOrigin := by
  refine measure_mono_null ?_ closure_B_cubic_bond
  intro ω h
  exact ⟨0, h⟩

theorem B_siteMeasure (p : unitInterval) :
    ReaderB.siteMeasure ReaderB.Z3 p = siteLaw (p : ℝ) := by
  rw [siteLaw_coe]; rfl

theorem B_siteCluster (ω : SiteConfig) (x : Vertex) :
    ReaderB.siteCluster ReaderB.Z3 ω x = siteCluster ω x := by
  ext y
  exact site_walk_iff ReaderB.Z3 nnB ω x y

theorem B_siteAt (p : unitInterval) (x : Vertex) :
    ReaderB.siteMeasure ReaderB.Z3 p (ReaderB.siteInfAt ReaderB.Z3 x) =
      siteLaw (p : ℝ) (siteInfiniteAt x) := by
  rw [B_siteMeasure]
  congr 1
  ext ω
  simp only [ReaderB.siteInfAt, Set.mem_setOf_eq, B_siteCluster, siteInfiniteAt]

theorem B_siteAny (p : unitInterval) :
    ReaderB.siteMeasure ReaderB.Z3 p (ReaderB.siteInfAny ReaderB.Z3) =
      siteLaw (p : ℝ) {ω | ∃ x, (siteCluster ω x).Infinite} := by
  rw [B_siteMeasure]
  congr 1
  ext ω
  simp only [ReaderB.siteInfAny, Set.mem_setOf_eq, B_siteCluster]

theorem B_pcSiteAt : ((ReaderB.pcSiteAt ReaderB.Z3 0 : unitInterval) : ℝ) = siteCritical := by
  unfold ReaderB.pcSiteAt
  rw [I_coe_sInf _ ⟨1, by
    show 0 < ReaderB.siteMeasure ReaderB.Z3 1 (ReaderB.siteInfAt ReaderB.Z3 0)
    rw [B_siteAt]; exact audit_site_one_mem.2⟩]
  unfold siteCritical
  congr 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.2, ?_⟩
    have : 0 < ReaderB.siteMeasure ReaderB.Z3 q (ReaderB.siteInfAt ReaderB.Z3 0) := hq
    rwa [B_siteAt] at this
  · rintro ⟨hp, h⟩
    refine ⟨⟨p, hp⟩, ?_, rfl⟩
    show 0 < ReaderB.siteMeasure ReaderB.Z3 _ (ReaderB.siteInfAt ReaderB.Z3 0)
    rw [B_siteAt]; exact h

theorem closure_B_cubic_site : type_of% @ReaderB.readingCubicSite := by
  rw [B_siteAny, B_pcSiteAt]
  refine measure_mono_null ?_ frozen_site_null
  rintro ω ⟨x, hx⟩ hall
  exact hx (hall x)

theorem closure_B_cubic_site_origin : type_of% @ReaderB.readingCubicSiteOrigin := by
  refine measure_mono_null ?_ closure_B_cubic_site
  intro ω h
  exact ⟨0, h⟩

/-- Named bridge for `readingCubicSameThreshold`: translation invariance of `θ_x` (the
translations of `ℤ³` permute the bonds; `infinitePi_reindex` gives the measure part, the cluster
part is the translation of open paths). Not proved here. -/
def BondTranslationInvariance : Prop :=
  ∀ (p : unitInterval) (x : Vertex), bondLaw (p : ℝ) (bondInfiniteAt x) = bondLaw (p : ℝ) (bondInfiniteAt 0)

def SiteTranslationInvariance : Prop :=
  ∀ (p : unitInterval) (x : Vertex), siteLaw (p : ℝ) (siteInfiniteAt x) = siteLaw (p : ℝ) (siteInfiniteAt 0)

theorem closure_B_cubic_same_threshold (hb : BondTranslationInvariance)
    (hs : SiteTranslationInvariance) : type_of% @ReaderB.readingCubicSameThreshold := by
  constructor
  · unfold ReaderB.pcBondAt ReaderB.pcBondAny
    congr 1
    ext p
    simp only [ReaderB.pcSetBondAt, ReaderB.pcSetBondAny, Set.mem_setOf_eq]
    constructor
    · intro h; exact lt_of_lt_of_le h (measure_mono (fun ω h => ⟨0, h⟩))
    · intro h
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero, B_bondAt] at h0
      rw [B_bondAny] at h
      have : bondLaw (p : ℝ) {ω | ∃ x, (bondCluster ω x).Infinite} = 0 := by
        have e : {ω : BondConfig | ∃ x, (bondCluster ω x).Infinite} = ⋃ x, bondInfiniteAt x := by
          ext ω; simp [bondInfiniteAt]
        rw [e]
        exact measure_iUnion_null (fun x => (hb p x).trans h0)
      exact (ne_of_gt h) this
  · unfold ReaderB.pcSiteAt ReaderB.pcSiteAny
    congr 1
    ext p
    simp only [ReaderB.pcSetSiteAt, ReaderB.pcSetSiteAny, Set.mem_setOf_eq]
    constructor
    · intro h; exact lt_of_lt_of_le h (measure_mono (fun ω h => ⟨0, h⟩))
    · intro h
      by_contra h0
      rw [not_lt, nonpos_iff_eq_zero, B_siteAt] at h0
      rw [B_siteAny] at h
      have : siteLaw (p : ℝ) {ω | ∃ x, (siteCluster ω x).Infinite} = 0 := by
        have e : {ω : SiteConfig | ∃ x, (siteCluster ω x).Infinite} = ⋃ x, siteInfiniteAt x := by
          ext ω; simp [siteInfiniteAt]
        rw [e]
        exact measure_iUnion_null (fun x => (hs p x).trans h0)
      exact (ne_of_gt h) this

theorem closure_B_cubic_bond_continuity (hUSC : BondThetaUSC) :
    type_of% @ReaderB.readingCubicBondContinuity := by
  have h1 : Tendsto (fun p : unitInterval => (p : ℝ)) (𝓝[>] (ReaderB.pcBondAt ReaderB.Z3 0))
      (𝓝 bondCritical) := by
    rw [← B_pcBondAt]
    exact (continuous_subtype_val.tendsto _).mono_left nhdsWithin_le_nhds
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((frozen_bond_continuity hUSC).comp h1)
  rw [ENNReal.toReal_zero] at this
  refine this.congr (fun p => ?_)
  simp only [Function.comp_apply, ReaderB.thetaBond, B_bondAt]

theorem closure_B_cubic_site_continuity (hUSC : SiteThetaUSC) :
    type_of% @ReaderB.readingCubicSiteContinuity := by
  have h1 : Tendsto (fun p : unitInterval => (p : ℝ)) (𝓝[>] (ReaderB.pcSiteAt ReaderB.Z3 0))
      (𝓝 siteCritical) := by
    rw [← B_pcSiteAt]
    exact (continuous_subtype_val.tendsto _).mono_left nhdsWithin_le_nhds
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ((frozen_site_continuity hUSC).comp h1)
  rw [ENNReal.toReal_zero] at this
  refine this.congr (fun p => ?_)
  simp only [Function.comp_apply, ReaderB.thetaSite, B_siteAt]

/-! ### Reader C, cubic -/

theorem hPC : ∀ x y, (∃ a b, s(x, y) = s(a, b) ∧ ReaderC.NN a b) ↔ NearestNeighbor x y :=
  symP ReaderC.NN nnC

theorem C_bondLaw (p : unitInterval) (S : Set (ReaderC.NNEdge 3 → Bool)) :
    ReaderC.bondMeas 3 p S =
      bondLaw (p : ℝ) (toEdges (fun e => ∃ a b, e = s(a, b) ∧ ReaderC.NN a b) hPC ⁻¹' S) :=
  bondLaw_transport (fun e => ∃ a b, e = s(a, b) ∧ ReaderC.NN a b) hPC p S

theorem C_bondConn (ω : BondConfig) (x y : Vertex) :
    ReaderC.bondConn (d := 3) (toEdges (fun e => ∃ a b, e = s(a, b) ∧ ReaderC.NN a b) hPC ω) x y ↔
      BondConnected ω x y :=
  conn_iff _ hPC ω x y

theorem C_bondOrigin (p : unitInterval) :
    ReaderC.bondMeas 3 p ReaderC.bondOrigin = bondLaw (p : ℝ) (bondInfiniteAt 0) := by
  rw [C_bondLaw]
  congr 1
  ext ω
  show Set.Infinite {y | ReaderC.bondConn (d := 3) _ 0 y} ↔ (bondCluster ω 0).Infinite
  rw [show {y | ReaderC.bondConn (d := 3) _ 0 y} = bondCluster ω 0 from
    Set.ext (fun y => C_bondConn ω 0 y)]

theorem C_pcBond : ReaderC.pcBond 3 = bondCritical := by
  unfold ReaderC.pcBond bondCritical
  congr 1
  ext p
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [C_bondOrigin] at h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [C_bondOrigin]⟩

theorem closure_C_cubic_bond : type_of% @ReaderC.reading_cubic_bond := by
  intro h
  rw [C_bondLaw]
  show bondLaw (ReaderC.pcBond 3) _ = 0
  rw [C_pcBond]
  refine measure_mono_null ?_ frozen_bond_null
  rintro ω ⟨x, hx⟩ hall
  exact hx ((hall x).subset (fun y hy => (C_bondConn ω x y).1 hy))

theorem C_thetaBond_le (p : ℝ) : ReaderC.thetaBond 3 p ≤ bondLaw p (bondInfiniteAt 0) := by
  unfold ReaderC.thetaBond
  split_ifs with h
  · rw [C_bondOrigin]
  · simp

theorem closure_C_cubic_bond_continuity (hUSC : BondThetaUSC) :
    type_of% @ReaderC.reading_cubic_bond_continuity := by
  intro _
  rw [C_pcBond]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((frozen_bond_continuity hUSC).mono_left nhdsWithin_le_nhds) (fun _ => by simp) C_thetaBond_le

theorem C_siteConn (ω : SiteConfig) (x y : Vertex) :
    ReaderC.siteConn (d := 3) ω x y ↔ SiteConnected ω x y :=
  site_rtg_iff ReaderC.NN nnC ω x y

theorem C_siteMeas (p : unitInterval) : ReaderC.siteMeas 3 p = siteLaw (p : ℝ) := by
  rw [siteLaw_coe]; rfl

theorem C_siteOrigin (p : unitInterval) :
    ReaderC.siteMeas 3 p ReaderC.siteOrigin = siteLaw (p : ℝ) (siteInfiniteAt 0) := by
  rw [C_siteMeas]
  congr 1
  ext ω
  show Set.Infinite {y | ReaderC.siteConn (d := 3) ω 0 y} ↔ (siteCluster ω 0).Infinite
  rw [show {y | ReaderC.siteConn (d := 3) ω 0 y} = siteCluster ω 0 from
    Set.ext (fun y => C_siteConn ω 0 y)]

theorem C_pcSite : ReaderC.pcSite 3 = siteCritical := by
  unfold ReaderC.pcSite siteCritical
  congr 1
  ext p
  constructor
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [C_siteOrigin] at h⟩
  · rintro ⟨hp, h⟩; exact ⟨hp, by rwa [C_siteOrigin]⟩

theorem closure_C_cubic_site : type_of% @ReaderC.reading_cubic_site := by
  intro h
  rw [C_siteMeas]
  show siteLaw (ReaderC.pcSite 3) _ = 0
  rw [C_pcSite]
  refine measure_mono_null ?_ frozen_site_null
  rintro ω ⟨x, hx⟩ hall
  exact hx ((hall x).subset (fun y hy => (C_siteConn ω x y).1 hy))

theorem C_thetaSite_le (p : ℝ) : ReaderC.thetaSite 3 p ≤ siteLaw p (siteInfiniteAt 0) := by
  unfold ReaderC.thetaSite
  split_ifs with h
  · rw [C_siteOrigin]
  · simp

theorem closure_C_cubic_site_continuity (hUSC : SiteThetaUSC) :
    type_of% @ReaderC.reading_cubic_site_continuity := by
  intro _
  rw [C_pcSite]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((frozen_site_continuity hUSC).mono_left nhdsWithin_le_nhds) (fun _ => by simp) C_thetaSite_le

end Cubic

/-! ## Part 2: quasi-transitive graphs (`OAI.CriticalPercolation`) -/

section QT
open OAI.CriticalPercolation

/-- `Bool ≃ᵐ Prop`, `b ↦ (b = true)`. -/
noncomputable def boolProp : Bool ≃ᵐ Prop where
  toFun b := b = true
  invFun q := @decide q (Classical.propDecidable q)
  left_inv b := by cases b <;> simp
  right_inv q := propext (@decide_eq_true_iff q (Classical.propDecidable q))
  measurable_toFun := by
    first | exact measurable_of_countable _ | exact Measurable.of_discrete | exact measurable_of_finite _
  measurable_invFun := by
    first | exact measurable_of_countable _ | exact Measurable.of_discrete | exact measurable_of_finite _

/-- Auditor: the frozen `law` (Mathlib's `setBernoulli Set.univ p`) is the product of Bernoulli(p)
laws, one per bond, read through `ω ↦ {e | ω e = true}` (every set, outer measure). -/
theorem law_apply {V E : Type*} (G : BondGraph V E) (p : unitInterval) (S : Set (Set E)) :
    G.law p S = Measure.infinitePi (fun _ : E => bernoulliMeasure true false p)
      {ω | {e | ω e = true} ∈ S} := by
  rw [BondGraph.law, setBernoulli_apply']
  have hmap : Measure.infinitePi (fun i : E => bernoulliMeasure (i ∈ Set.univ) False p) =
      (Measure.infinitePi (fun _ : E => bernoulliMeasure true false p)).map
        (MeasurableEquiv.piCongrRight (fun _ : E => boolProp)) := by
    rw [show ⇑(MeasurableEquiv.piCongrRight (fun _ : E => boolProp)) =
      fun (x : E → Bool) i => boolProp (x i) from rfl,
      Measure.infinitePi_map_pi (μ := fun _ : E => bernoulliMeasure true false p)
        (hf := fun _ => boolProp.measurable)]
    congr 1
    funext i
    rw [map_bernoulliMeasure' _ _ boolProp.measurable]
    have h1 : boolProp true = (i ∈ Set.univ) := propext ⟨fun _ => Set.mem_univ i, fun _ => rfl⟩
    have h2 : boolProp false = False := propext ⟨fun h => Bool.false_ne_true h, False.elim⟩
    rw [h1, h2]
  rw [hmap, MeasurableEquiv.map_apply]
  rfl

theorem F_reach_iff {V E : Type*} (G : BondGraph V E) (ω : E → Bool) (v w : V) :
    (G.openGraph {e | ω e = true}).Reachable v w ↔
      Relation.ReflTransGen (fun a b => ∃ e, G.ends e = s(a, b) ∧ ω e = true) v w := by
  rw [SimpleGraph.reachable_iff_reflTransGen,
    ← rtg_ne_iff (fun a b => ∃ e, G.ends e = s(a, b) ∧ ω e = true)]
  apply rtg_congr
  intro a b
  rw [BondGraph.openGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, he, h⟩, hne⟩; exact ⟨⟨e, h, he⟩, hne⟩
  · rintro ⟨⟨e, h, he⟩, hne⟩; exact ⟨⟨e, he, h⟩, hne⟩

theorem F_full_reach_iff {V E : Type*} (G : BondGraph V E) (v w : V) :
    G.fullGraph.Reachable v w ↔
      Relation.ReflTransGen (fun a b => ∃ e, G.ends e = s(a, b)) v w := by
  rw [BondGraph.fullGraph, SimpleGraph.reachable_iff_reflTransGen,
    ← rtg_ne_iff (fun a b => ∃ e, G.ends e = s(a, b))]
  apply rtg_congr
  intro a b
  rw [BondGraph.openGraph, SimpleGraph.fromEdgeSet_adj]
  constructor
  · rintro ⟨⟨e, _, h⟩, hne⟩; exact ⟨⟨e, h⟩, hne⟩
  · rintro ⟨⟨e, h⟩, hne⟩; exact ⟨⟨e, Set.mem_univ e, h⟩, hne⟩

/-- The percolation event in configuration coordinates. -/
theorem F_percolates {V E : Type*} (G : BondGraph V E) :
    {ω : E → Bool | {e | ω e = true} ∈ G.percolates} =
      {ω | ∃ v, {w | Relation.ReflTransGen (fun a b => ∃ e, G.ends e = s(a, b) ∧ ω e = true) v w}.Infinite} := by
  ext ω
  simp only [Set.mem_setOf_eq, BondGraph.percolates, BondGraph.cluster, F_reach_iff]

/-- Auditor: for an infinite connected bond graph, `1` belongs to the set whose infimum is
`criticalProbability` (so the value is not the junk `sInf ∅ = 1`). -/
theorem audit_F_one_mem {V E : Type*} (G : BondGraph V E) [Infinite V]
    (hc : G.fullGraph.Connected) : (1 : unitInterval) ∈ {p | 0 < G.law p G.percolates} := by
  show 0 < setBernoulli Set.univ (1 : unitInterval) G.percolates
  rw [setBernoulli_one]
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  have hmem : (Set.univ : Set E) ∈ G.percolates := by
    refine ⟨v, ?_⟩
    have : G.cluster Set.univ v = Set.univ :=
      Set.eq_univ_of_forall (fun w => hc.preconnected v w)
    rw [this]
    exact Set.infinite_univ
  rw [Measure.dirac_apply_of_mem hmem]
  exact zero_lt_one

/-- Auditor: the frozen theorem in the vertex form `P_{p_c}(|C_x| = ∞) = 0`. -/
theorem audit_F_vertex {V E : Type*} (G : BondGraph V E) [Infinite V]
    (hconnected : G.fullGraph.Connected) (hlocal : G.LocallyFinite) (hquasi : G.QuasiTransitive)
    (hpc : G.criticalProbability < 1) (x : V) :
    G.law G.criticalProbability {ω | (G.cluster ω x).Infinite} = 0 := by
  refine measure_mono_null ?_
    (BondGraph.no_percolation_at_criticality G hconnected hlocal hquasi hpc)
  intro ω h
  exact ⟨x, h⟩

/-- The real `sInf` used by readers A and C agrees with the frozen `sInf` in `unitInterval`. -/
theorem crit_eq {V E : Type*} (G : BondGraph V E) [Infinite V] (hc : G.fullGraph.Connected)
    (θ : unitInterval → ENNReal) (hθ : ∀ p, θ p = G.law p G.percolates) :
    sInf {p : ℝ | ∃ hp : p ∈ unitInterval, 0 < θ ⟨p, hp⟩} = (G.criticalProbability : ℝ) := by
  rw [BondGraph.criticalProbability, I_coe_sInf _ ⟨1, audit_F_one_mem G hc⟩]
  congr 1
  ext p
  constructor
  · rintro ⟨hp, h⟩; exact ⟨⟨p, hp⟩, by rw [hθ] at h; exact h, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, by rw [hθ]; exact hq⟩

/-! ### Reader A, quasi-transitive -/

def toBG {V E : Type*} (G : ReaderA.MultiGraph V E) : BondGraph V E := ⟨G.ends⟩

theorem A_qt_event {V E : Type*} (G : ReaderA.MultiGraph V E) (p : unitInterval) :
    G.percProb p = (toBG G).law p (toBG G).percolates := by
  rw [law_apply, F_percolates]
  rfl

theorem A_qt_pc {V E : Type*} (G : ReaderA.MultiGraph V E) [Infinite V]
    (hc : (toBG G).fullGraph.Connected) : G.pc = (toBG G).criticalProbability := by
  apply Subtype.ext
  exact crit_eq (toBG G) hc _ (A_qt_event G)

theorem A_qt_conn {V E : Type*} (G : ReaderA.MultiGraph V E) [Infinite V] (hconn : G.Connected) :
    (toBG G).fullGraph.Connected := by
  haveI : Nonempty V := inferInstance
  exact ⟨fun v w => (F_full_reach_iff (toBG G) v w).2 (hconn v w)⟩

theorem A_qt_quasi {V E : Type*} (G : ReaderA.MultiGraph V E) (hqt : G.QuasiTransitive) :
    (toBG G).QuasiTransitive := by
  obtain ⟨S, hS⟩ := hqt
  refine ⟨S, S.finite_toSet, fun v => ?_⟩
  obtain ⟨s, hs, a, ha⟩ := hS v
  exact ⟨s, hs, ⟨a.vmap, a.emap, a.ends_emap⟩, ha⟩

theorem closure_A_qt_thm_main : type_of% @ReaderA.reading_qt_thm_main := by
  intro V E G _ hconn hlf hqt hpc
  have hc := A_qt_conn G hconn
  have hpcI : (toBG G).criticalProbability < 1 := by
    rw [← A_qt_pc G hc]; exact Subtype.coe_lt_coe.mp hpc
  have := BondGraph.no_percolation_at_criticality (toBG G) hc hlf (A_qt_quasi G hqt) hpcI
  rw [← A_qt_pc G hc, law_apply, F_percolates] at this
  exact this

theorem closure_A_qt_thm_main_vertex : type_of% @ReaderA.reading_qt_thm_main_vertex := by
  intro V E G _ hconn hlf hqt hpc x
  refine measure_mono_null ?_ (closure_A_qt_thm_main G hconn hlf hqt hpc)
  intro ω h
  exact ⟨x, h⟩

/-- Reader A, `thm:joint-gluing` last sentence: pure order theory (finite nonempty index set),
no frozen statement needed. -/
theorem closure_A_qt_joint_gluing_min : type_of% @ReaderA.reading_qt_joint_gluing_min := by
  intro V E _ _ G p A T hA hAfin
  obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A
    (fun a => ReaderA.productLaw p {ω | G.OpenConnSet ω a T}) hAfin hA
  exact ⟨a₀, ha₀, le_antisymm (le_iInf₂ fun a ha => hmin a ha) (iInf₂_le a₀ ha₀)⟩

/-! ### Reader C, quasi-transitive -/

def toBGC {V E : Type} (G : ReaderC.MGraph V E) : BondGraph V E := ⟨G.ends⟩

theorem C_qt_event {V E : Type} (G : ReaderC.MGraph V E) (p : unitInterval) :
    G.bondMeas p {ω | G.HasInfCluster ω} = (toBGC G).law p (toBGC G).percolates := by
  rw [law_apply, F_percolates]
  rfl

theorem C_qt_pc {V E : Type} (G : ReaderC.MGraph V E) [Infinite V]
    (hc : (toBGC G).fullGraph.Connected) : G.pc = ((toBGC G).criticalProbability : ℝ) :=
  crit_eq (toBGC G) hc (fun p => G.bondMeas p {ω | G.HasInfCluster ω}) (C_qt_event G)

theorem closure_C_qt_no_infinite_cluster : type_of% @ReaderC.reading_qt_no_infinite_cluster := by
  intro V E G hV hconn hloc hqt hpc h
  haveI := hV
  have hc : (toBGC G).fullGraph.Connected :=
    ⟨fun v w => (F_full_reach_iff (toBGC G) v w).2 (hconn v w)⟩
  have hq : (toBGC G).QuasiTransitive := by
    obtain ⟨S, hS⟩ := hqt
    refine ⟨S, S.finite_toSet, fun v => ?_⟩
    obtain ⟨s, hs, σ, ⟨τ, hτ⟩, hσ⟩ := hS v
    exact ⟨s, hs, ⟨σ, τ, hτ⟩, hσ⟩
  have hpcI : (toBGC G).criticalProbability < 1 := by
    rw [C_qt_pc G hc] at hpc; exact Subtype.coe_lt_coe.mp hpc
  have := BondGraph.no_percolation_at_criticality (toBGC G) hc hloc hq hpcI
  have e : (⟨G.pc, h⟩ : unitInterval) = (toBGC G).criticalProbability :=
    Subtype.ext (C_qt_pc G hc)
  rw [e, C_qt_event]
  exact this

theorem closure_C_qt_each_vertex : type_of% @ReaderC.reading_qt_each_vertex := by
  intro V E G hV hconn hloc hqt hpc h x
  refine measure_mono_null ?_ (closure_C_qt_no_infinite_cluster G hV hconn hloc hqt hpc h)
  intro ω hω
  exact ⟨x, hω⟩

/-! ### Reader B, quasi-transitive (simple graphs, `G ≃g G` automorphisms) -/

def toBGB {V : Type} (G : SimpleGraph V) : BondGraph V G.edgeSet := ⟨Subtype.val⟩

theorem B_bondConn_iff {V : Type} (G : SimpleGraph V) (ω : ReaderB.BondConfig G) (x y : V) :
    ReaderB.BondConn ω x y ↔
      Relation.ReflTransGen (fun a b => ∃ e, (toBGB G).ends e = s(a, b) ∧ ω e = true) x y :=
  walkconn_iff G ω x y

theorem B_qt_any {V : Type} (G : SimpleGraph V) (p : unitInterval) :
    ReaderB.bondMeasure G p (ReaderB.bondInfAny G) = (toBGB G).law p (toBGB G).percolates := by
  rw [law_apply, F_percolates]
  show Measure.infinitePi _ _ = Measure.infinitePi _ _
  congr 1
  ext ω
  simp only [ReaderB.bondInfAny, ReaderB.bondCluster, Set.mem_setOf_eq, B_bondConn_iff]

theorem B_qt_pc {V : Type} (G : SimpleGraph V) :
    ReaderB.pcBondAny G = (toBGB G).criticalProbability := by
  unfold ReaderB.pcBondAny BondGraph.criticalProbability
  congr 1
  ext p
  simp only [ReaderB.pcSetBondAny, Set.mem_setOf_eq, B_qt_any]

theorem B_full {V : Type} (G : SimpleGraph V) : (toBGB G).fullGraph = G := by
  rw [BondGraph.fullGraph, BondGraph.openGraph, Set.image_univ]
  show SimpleGraph.fromEdgeSet (Set.range (Subtype.val : G.edgeSet → Sym2 V)) = G
  rw [Subtype.range_coe]
  exact SimpleGraph.fromEdgeSet_edgeSet G

theorem B_locfin {V : Type} (G : SimpleGraph V) (hlf : ReaderB.LocFinite G) :
    (toBGB G).LocallyFinite := by
  classical
  intro v
  haveI : Finite (G.neighborSet v) := (hlf v).to_subtype
  haveI : Finite (G.incidenceSet v) := Finite.of_equiv _ (G.incidenceSetEquivNeighborSet v).symm
  have hfin : (G.incidenceSet v).Finite := Set.toFinite _
  exact hfin.preimage (Subtype.val_injective.injOn) |>.subset (fun e he => ⟨e.2, he⟩)

theorem B_quasi {V : Type} (G : SimpleGraph V) (hqt : ReaderB.QuasiTransitive G) :
    (toBGB G).QuasiTransitive := by
  haveI : Finite (Set.range (ReaderB.orbitOf G)) := hqt.to_subtype
  refine ⟨Set.range (Set.rangeSplitting (ReaderB.orbitOf G)), Set.finite_range _, fun v => ?_⟩
  set O : Set.range (ReaderB.orbitOf G) := ⟨ReaderB.orbitOf G v, Set.mem_range_self v⟩
  have hO : ReaderB.orbitOf G (Set.rangeSplitting (ReaderB.orbitOf G) O) = ReaderB.orbitOf G v :=
    Set.apply_rangeSplitting _ O
  have hv : v ∈ ReaderB.orbitOf G v := ⟨SimpleGraph.Iso.refl, rfl⟩
  rw [← hO] at hv
  obtain ⟨φ, hφ⟩ := hv
  exact ⟨_, Set.mem_range_self O, ⟨φ.toEquiv, φ.mapEdgeSet, fun e => rfl⟩, hφ⟩

theorem closure_B_qt_main : type_of% @ReaderB.readingQTMain := by
  intro V G _ hconn hlf hqt hpc
  have hc : (toBGB G).fullGraph.Connected := by rw [B_full]; exact hconn
  rw [B_qt_pc] at hpc ⊢
  rw [B_qt_any]
  exact BondGraph.no_percolation_at_criticality (toBGB G) hc (B_locfin G hlf) (B_quasi G hqt) hpc

theorem closure_B_qt_main_vertex : type_of% @ReaderB.readingQTMainVertex := by
  intro V G _ hconn hlf hqt hpc x
  refine measure_mono_null ?_ (closure_B_qt_main G hconn hlf hqt hpc)
  intro ω h
  exact ⟨x, h⟩

theorem closure_B_joint_gluing_min : type_of% @ReaderB.readingJointGluingMin := by
  intro V E _ _ M pe T A hA hfin
  obtain ⟨a₀, ha₀, hmin⟩ := Set.exists_min_image A
    (fun a => ReaderB.edgeMeasure pe (ReaderB.ConnTo M a T)) hfin hA
  exact ⟨a₀, ha₀, le_antisymm (iInf₂_le a₀ ha₀) (le_iInf₂ fun a ha => hmin a ha)⟩

theorem closure_B_pc_isGLB : type_of% @ReaderB.readingPcIsGLB := by
  intro V G _ _ x
  exact ⟨isGLB_sInf _, isGLB_sInf _, isGLB_sInf _, isGLB_sInf _⟩

theorem B_bond_one {V : Type} (G : SimpleGraph V) :
    ReaderB.bondMeasure G 1 = Measure.dirac (fun _ => true) :=
  infinitePi_ber_one

theorem B_site_one {V : Type} (G : SimpleGraph V) :
    ReaderB.siteMeasure G 1 = Measure.dirac (fun _ => true) :=
  infinitePi_ber_one

theorem closure_B_bond_set_nonempty : type_of% @ReaderB.readingBondSetNonempty := by
  intro V G _ hG x
  have hall : ∀ y, (ReaderB.bondCluster (G := G) (fun _ => true) y) = Set.univ := by
    intro y
    refine Set.eq_univ_of_forall (fun z => ?_)
    obtain ⟨w⟩ := hG.preconnected y z
    exact ⟨w, fun e he => ⟨w.edges_subset_edgeSet he, rfl⟩⟩
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · show 0 < ReaderB.bondMeasure G 1 (ReaderB.bondInfAt G x)
    rw [B_bond_one, Measure.dirac_apply_of_mem (show (fun _ => true) ∈ ReaderB.bondInfAt G x from
      by show (ReaderB.bondCluster _ x).Infinite; rw [hall]; exact Set.infinite_univ)]
    exact zero_lt_one
  · show 0 < ReaderB.bondMeasure G 1 (ReaderB.bondInfAny G)
    rw [B_bond_one, Measure.dirac_apply_of_mem (show (fun _ => true) ∈ ReaderB.bondInfAny G from
      ⟨x, by rw [hall]; exact Set.infinite_univ⟩)]
    exact zero_lt_one

theorem closure_B_site_set_nonempty : type_of% @ReaderB.readingSiteSetNonempty := by
  intro V G _ hG x
  have hall : ∀ y, ReaderB.siteCluster G (fun _ => true) y = Set.univ := by
    intro y
    refine Set.eq_univ_of_forall (fun z => ?_)
    obtain ⟨w⟩ := hG.preconnected y z
    exact ⟨w, fun v _ => rfl⟩
  refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
  · show 0 < ReaderB.siteMeasure G 1 (ReaderB.siteInfAt G x)
    rw [B_site_one, Measure.dirac_apply_of_mem (show (fun _ => true) ∈ ReaderB.siteInfAt G x from
      by show (ReaderB.siteCluster G _ x).Infinite; rw [hall]; exact Set.infinite_univ)]
    exact zero_lt_one
  · show 0 < ReaderB.siteMeasure G 1 (ReaderB.siteInfAny G)
    rw [B_site_one, Measure.dirac_apply_of_mem (show (fun _ => true) ∈ ReaderB.siteInfAny G from
      ⟨x, by rw [hall]; exact Set.infinite_univ⟩)]
    exact zero_lt_one

end QT

/-! ## Part 3: `cor:lattices` (every `d ≥ 2`), modulo named bridges

The frozen `no_percolation_at_criticality` needs `p_c(ℤ^d) < 1`; this is the Peierls bound
(`PeierlsX d`, not proved here; for `d = 3` in the origin form it follows from the frozen
`CriticalZ3`, see `audit_bondCritical_lt_one`). The elementary structural facts (connected,
locally finite, transitive under translations) are bundled as `LatticeStructX d`: not done in the
time box. -/

section Lattices

theorem infinite_Zd (d : ℕ) (hd : 2 ≤ d) : Infinite (Fin d → ℤ) :=
  Infinite.of_injective (fun n : ℤ => fun _ : Fin d => n) (fun a b h => congrFun h ⟨0, by omega⟩)

def LatticeStructA (d : ℕ) : Prop :=
  (ReaderA.latticeMG d).Connected ∧ (ReaderA.latticeMG d).LocallyFinite ∧
    (ReaderA.latticeMG d).QuasiTransitive

def PeierlsA (d : ℕ) : Prop := ((ReaderA.latticeMG d).pc : ℝ) < 1

theorem closure_A_qt_cor_lattices (hS : ∀ d, 2 ≤ d → LatticeStructA d)
    (hP : ∀ d, 2 ≤ d → PeierlsA d) : type_of% @ReaderA.reading_qt_cor_lattices := by
  intro d hd
  haveI := infinite_Zd d hd
  obtain ⟨h1, h2, h3⟩ := hS d hd
  have := closure_A_qt_thm_main (ReaderA.latticeMG d) h1 h2 h3 (hP d hd)
  rw [ae_iff]
  refine measure_mono_null ?_ this
  intro ω hω
  simp only [Set.mem_setOf_eq, not_forall] at hω
  obtain ⟨x, hx⟩ := hω
  exact ⟨x, hx⟩

def LatticeStructB (d : ℕ) : Prop :=
  (ReaderB.latticeGraph d).Connected ∧ ReaderB.LocFinite (ReaderB.latticeGraph d) ∧
    ReaderB.QuasiTransitive (ReaderB.latticeGraph d)

def PeierlsB (d : ℕ) : Prop := ReaderB.pcBondAny (ReaderB.latticeGraph d) < 1

theorem closure_B_lattices (hS : ∀ d, 2 ≤ d → LatticeStructB d)
    (hP : ∀ d, 2 ≤ d → PeierlsB d) : type_of% @ReaderB.readingLattices := by
  intro d hd
  haveI := infinite_Zd d hd
  obtain ⟨h1, h2, h3⟩ := hS d hd
  exact closure_B_qt_main (ReaderB.latticeGraph d) h1 h2 h3 (hP d hd)

theorem closure_B_lattice_hypotheses (hS : ∀ d, 2 ≤ d → LatticeStructB d)
    (hP : ∀ d, 2 ≤ d → PeierlsB d) : type_of% @ReaderB.readingLatticeHypotheses := by
  intro d hd
  obtain ⟨h1, h2, h3⟩ := hS d hd
  exact ⟨infinite_Zd d hd, h1, h2, h3, hP d hd⟩

def LatticeStructC (d : ℕ) : Prop :=
  (ReaderC.latticeGraph d).IsConnectedG ∧ (ReaderC.latticeGraph d).LocallyFinite ∧
    (ReaderC.latticeGraph d).QuasiTransitive

def PeierlsC (d : ℕ) : Prop := (ReaderC.latticeGraph d).pc < 1

theorem closure_C_lattices (hS : ∀ d, 2 ≤ d → LatticeStructC d)
    (hP : ∀ d, 2 ≤ d → PeierlsC d) : type_of% @ReaderC.reading_lattices := by
  intro d hd h
  obtain ⟨h1, h2, h3⟩ := hS d hd
  exact closure_C_qt_no_infinite_cluster (ReaderC.latticeGraph d) (infinite_Zd d hd) h1 h2 h3
    (hP d hd) h

end Lattices

end PercClosure

#print axioms PercClosure.audit_bond_one_mem
#print axioms PercClosure.audit_site_one_mem
#print axioms PercClosure.audit_bondCritical_mem
#print axioms PercClosure.audit_siteCritical_mem
#print axioms PercClosure.audit_bondCritical_lt_one
#print axioms PercClosure.audit_siteCritical_lt_one
#print axioms PercClosure.audit_site_closed
#print axioms PercClosure.audit_bond_bijection
#print axioms PercClosure.parameter_coe
#print axioms PercClosure.law_apply
#print axioms PercClosure.audit_F_one_mem
#print axioms PercClosure.audit_F_vertex
#print axioms PercClosure.closure_A_cubic_thm_main_bond
#print axioms PercClosure.closure_A_cubic_continuity_bond
#print axioms PercClosure.closure_A_cubic_thm_main_site
#print axioms PercClosure.closure_A_cubic_continuity_site
#print axioms PercClosure.closure_A_qt_thm_main
#print axioms PercClosure.closure_A_qt_thm_main_vertex
#print axioms PercClosure.closure_A_qt_joint_gluing_min
#print axioms PercClosure.closure_A_qt_cor_lattices
#print axioms PercClosure.closure_B_bond_set_nonempty
#print axioms PercClosure.closure_B_site_set_nonempty
#print axioms PercClosure.closure_B_pc_isGLB
#print axioms PercClosure.closure_B_cubic_bond
#print axioms PercClosure.closure_B_cubic_site
#print axioms PercClosure.closure_B_cubic_bond_origin
#print axioms PercClosure.closure_B_cubic_site_origin
#print axioms PercClosure.closure_B_cubic_same_threshold
#print axioms PercClosure.closure_B_cubic_bond_continuity
#print axioms PercClosure.closure_B_cubic_site_continuity
#print axioms PercClosure.closure_B_qt_main
#print axioms PercClosure.closure_B_qt_main_vertex
#print axioms PercClosure.closure_B_lattices
#print axioms PercClosure.closure_B_lattice_hypotheses
#print axioms PercClosure.closure_B_joint_gluing_min
#print axioms PercClosure.closure_C_cubic_bond
#print axioms PercClosure.closure_C_cubic_site
#print axioms PercClosure.closure_C_cubic_bond_continuity
#print axioms PercClosure.closure_C_cubic_site_continuity
#print axioms PercClosure.closure_C_qt_no_infinite_cluster
#print axioms PercClosure.closure_C_qt_each_vertex
#print axioms PercClosure.closure_C_lattices
