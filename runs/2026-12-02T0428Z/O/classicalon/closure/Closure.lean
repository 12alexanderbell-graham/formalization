import Readings.classicalon
import ComparatorChallenges.ClassicalON

/-! # Target O, family O80 (scope document 215): Theorem 1.1 of readers A, B, C closed against the frozen statement
`OAI.ClassicalON.main` (run 2026-12-02T0428Z).

Links: the readers' edges are unordered pairs (`Sym2`) of lattice neighbours (`|Δx₁| + |Δx₂| = 1`); the frozen edges
are ordered pairs in a positive coordinate direction. Every unordered neighbour pair has exactly one positive
orientation (`adj_cases`, `not_pos_both`), so a reader's graph `G` and strengths `b` give a frozen graph `graphOf E`
on the same vertex set with strengths `b {x, y}` on the oriented edges, and the two interaction sums agree
(`sum_edges`). The sphere measure, the product measure and the two-point quotient are the frozen ones (readers B and C
write the Gibbs measure as a density `exp H / Z`; `integral_gibbs` turns it into the frozen quotient). Distances agree
after casting. Reader B asks `0 ≤ A`: the frozen `A` is replaced by `max A 0`. Corollary 1.2 (the limsup) has no frozen
statement (coverage gap, not closed). -/

open MeasureTheory OAI.ClassicalON
open scoped InnerProductSpace

namespace TargetO.ClassicalON

/-! ## Edges -/

def Adj (p q : Site) : Prop := |p.1 - q.1| + |p.2 - q.2| = 1

theorem adj_cases {p q : Site} (h : |p.1 - q.1| + |p.2 - q.2| = 1) : PositiveNeighbor p q ∨ PositiveNeighbor q p := by
  unfold PositiveNeighbor
  rcases abs_cases (p.1 - q.1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases abs_cases (p.2 - q.2) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    omega

theorem not_pos_both {p q : Site} (h : PositiveNeighbor p q) : ¬ PositiveNeighbor q p := by
  unfold PositiveNeighbor at *; omega

variable {V : Finset Site}

open Classical in
/-- The positively oriented edges of an unordered edge set. -/
noncomputable def edgesOf (E : Finset (Sym2 V)) : Finset (V × V) :=
  Finset.univ.filter (fun pq => PositiveNeighbor pq.1.1 pq.2.1 ∧ s(pq.1, pq.2) ∈ E)

noncomputable def graphOf (E : Finset (Sym2 V)) : LatticeGraph where
  vertices := V
  edges := edgesOf E
  nearest e he := by
    classical
    exact (Finset.mem_filter.1 he).2.1

theorem sum_edges (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, ∃ p q : V, e = s(p, q) ∧ |p.1.1 - q.1.1| + |p.1.2 - q.1.2| = 1)
    (F : Sym2 V → ℝ) :
    ∑ e ∈ E, F e = ∑ pq : (graphOf E).edges, F s(pq.1.1, pq.1.2) := by
  classical
  rw [Finset.sum_coe_sort (graphOf E).edges (fun pq => F s(pq.1, pq.2))]
  symm
  refine Finset.sum_bij (fun pq _ => s(pq.1, pq.2)) (fun pq hpq => ?_) (fun a ha b hb hab => ?_)
    (fun e he => ?_) (fun _ _ => rfl)
  · exact (Finset.mem_filter.1 hpq).2.2
  · have ha' := (Finset.mem_filter.1 ha).2.1
    have hb' := (Finset.mem_filter.1 hb).2.1
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      rw [h1, h2] at ha'
      exact not_pos_both hb' ha'
  · obtain ⟨p, q, rfl, hadj⟩ := hE e he
    rcases adj_cases hadj with h | h
    · exact ⟨(p, q), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, he⟩, rfl⟩
    · refine ⟨(q, p), Finset.mem_filter.2 ⟨Finset.mem_univ _, h, by rw [Sym2.eq_swap]; exact he⟩, ?_⟩
      exact Sym2.eq_swap

/-- Strengths on the oriented edges. -/
def strengthOf (E : Finset (Sym2 V)) (b : Sym2 V → ℝ) : (graphOf E).edges → ℝ := fun pq => b s(pq.1.1, pq.1.2)

theorem strength_bounds (E : Finset (Sym2 V)) (b : Sym2 V → ℝ) (β : ℝ) (hb : ∀ e ∈ E, 0 ≤ b e ∧ b e ≤ β)
    (pq : (graphOf E).edges) : 0 ≤ strengthOf E b pq ∧ strengthOf E b pq ≤ β := by
  classical
  exact hb _ (Finset.mem_filter.1 pq.2).2.2

/-! ## Measures and integrals -/

theorem integral_gibbs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (g : Ω → ℝ) (hg : Measurable g)
    (hpos : ∀ ω, 0 ≤ g ω) (Z : ℝ) (hZ : 0 ≤ Z) (f : Ω → ℝ) :
    ∫ ω, f ω ∂(μ.withDensity (fun ω => ENNReal.ofReal (g ω / Z))) = (∫ ω, f ω * g ω ∂μ) / Z := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ (hg.div_const Z).ennreal_ofReal.aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (div_nonneg (hpos ω) hZ)]
  ring

theorem continuous_spin {n : ℕ} {W : Type*} (x : W) :
    Continuous fun σ : W → Spin n => ((σ x : Spin n) : EuclideanSpace ℝ (Fin n)) :=
  continuous_subtype_val.comp (continuous_apply x)

theorem measurable_interaction (n : ℕ) (G : LatticeGraph) (b : G.edges → ℝ) :
    Measurable (fun σ => interaction n G b σ) := by
  apply Continuous.measurable
  unfold interaction
  exact continuous_finset_sum _ fun e _ => continuous_const.mul ((continuous_spin _).inner (continuous_spin _))

theorem partition_nonneg (n : ℕ) (G : LatticeGraph) (b : G.edges → ℝ) : 0 ≤ partition n G b :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem dist_eq (x y : Site) : siteDistance x y = Real.sqrt (((x.1 - y.1 : ℤ) : ℝ) ^ 2 + ((x.2 - y.2 : ℤ) : ℝ) ^ 2) := by
  simp [siteDistance]

/-! ## Reader B -/

theorem energy_B {n : ℕ} (G : ReaderB.Sub) (b : Sym2 G.V → ℝ) (σ : G.V → Spin n) :
    ReaderB.energy G b σ = interaction n (graphOf G.E) (strengthOf G.E b) σ := by
  unfold ReaderB.energy interaction
  rw [sum_edges G.E (fun e he => by obtain ⟨x, y, h1, h2⟩ := G.nn e he; exact ⟨x, y, h1, h2⟩)]
  rfl

theorem corr_B {n : ℕ} (G : ReaderB.Sub) (b : Sym2 G.V → ℝ) (x y : G.V) :
    ReaderB.corr n G b x y = correlation n (graphOf G.E) (strengthOf G.E b) x y := by
  have hE : ∀ σ : G.V → Spin n, ReaderB.energy G b σ = interaction n (graphOf G.E) (strengthOf G.E b) σ :=
    energy_B G b
  have hZ : ReaderB.partition n G b = partition n (graphOf G.E) (strengthOf G.E b) := by
    unfold ReaderB.partition partition; simp only [hE]; rfl
  unfold ReaderB.corr ReaderB.gibbs
  simp only [hE, hZ]
  exact integral_gibbs (ReaderB.refMeasure n G) (fun σ => Real.exp (interaction n (graphOf G.E) (strengthOf G.E b) σ))
    (measurable_interaction n (graphOf G.E) _).exp (fun _ => (Real.exp_pos _).le) _ (partition_nonneg _ _ _) _

theorem closure_B (hF : type_of% @main) : type_of% @ReaderB.readingMain := by
  intro n hn β hβ
  obtain ⟨A, m, hm, h⟩ := hF n hn β hβ
  refine ⟨max A 0, m, le_max_right _ _, hm, fun G b hb x y => ?_⟩
  have := h (graphOf G.E) (strengthOf G.E b) (strength_bounds G.E b β hb) x y
  rw [corr_B]
  refine ⟨this.1, this.2.trans ?_⟩
  rw [dist_eq]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-! ## Readers A and C (edges as unordered pairs of lattice points) -/

open Classical in
/-- Lift an edge set on `ℤ²` to unordered pairs of vertices. -/
noncomputable def liftE (V : Finset Site) (E : Finset (Sym2 Site)) : Finset (Sym2 V) :=
  Finset.univ.filter (fun e => e.map Subtype.val ∈ E)

theorem sum_liftE (V : Finset Site) (E : Finset (Sym2 Site))
    (hE : ∀ e ∈ E, ∃ p q : Site, e = s(p, q) ∧ p ∈ V ∧ q ∈ V) (F : Sym2 Site → ℝ) :
    ∑ e ∈ E, F e = ∑ e ∈ liftE V E, F (e.map Subtype.val) := by
  classical
  symm
  refine Finset.sum_bij (fun e _ => e.map Subtype.val) (fun e he => (Finset.mem_filter.1 he).2)
    (fun a _ b _ hab => Sym2.map.injective Subtype.val_injective hab) (fun e he => ?_) (fun _ _ => rfl)
  obtain ⟨p, q, rfl, hp, hq⟩ := hE e he
  exact ⟨s(⟨p, hp⟩, ⟨q, hq⟩), Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using he⟩, by simp⟩

theorem liftE_adj (V : Finset Site) (E : Finset (Sym2 Site))
    (hE : ∀ e ∈ E, ∃ p q : Site, e = s(p, q) ∧ |p.1 - q.1| + |p.2 - q.2| = 1) :
    ∀ e ∈ liftE V E, ∃ p q : V, e = s(p, q) ∧ |p.1.1 - q.1.1| + |p.1.2 - q.1.2| = 1 := by
  classical
  intro e he
  have he' := (Finset.mem_filter.1 he).2
  induction e using Sym2.ind with
  | h p q =>
    obtain ⟨p', q', hpq, hadj⟩ := hE _ he'
    rw [show Sym2.map Subtype.val s(p, q) = s(p.1, q.1) from rfl] at hpq
    refine ⟨p, q, rfl, ?_⟩
    rcases Sym2.eq_iff.1 hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hadj
    · rw [h1, h2, abs_sub_comm q'.1, abs_sub_comm q'.2]; exact hadj

/-- Reader A's graph, frozen. -/
noncomputable def gA (G : ReaderA.LatticeSubgraph) : LatticeGraph := graphOf (liftE G.V G.E)

theorem hE_A (G : ReaderA.LatticeSubgraph) : ∀ e ∈ G.E, ∃ p q : Site, e = s(p, q) ∧ p ∈ G.V ∧ q ∈ G.V := by
  intro e he; obtain ⟨p, q, h, hp, hq, -⟩ := G.edge_spec e he; exact ⟨p, q, h, hp, hq⟩

theorem hA_A (G : ReaderA.LatticeSubgraph) : ∀ e ∈ G.E, ∃ p q : Site, e = s(p, q) ∧ |p.1 - q.1| + |p.2 - q.2| = 1 := by
  intro e he; obtain ⟨p, q, h, -, -, hadj⟩ := G.edge_spec e he; exact ⟨p, q, h, hadj⟩

theorem spinAt_A {n : ℕ} {G : ReaderA.LatticeSubgraph} (σ : ReaderA.Config n G) (p : G.V) :
    ReaderA.spinAt σ p.1 = ((σ p : Spin n) : EuclideanSpace ℝ (Fin n)) := by
  simp [ReaderA.spinAt]

theorem edgeDot_A {n : ℕ} {G : ReaderA.LatticeSubgraph} (σ : ReaderA.Config n G) (p q : G.V) :
    ReaderA.edgeDot σ (Sym2.map Subtype.val s(p, q)) = ⟪((σ p : Spin n) : EuclideanSpace ℝ (Fin n)), (σ q : Spin n)⟫_ℝ := by
  show ReaderA.edgeDot σ s(p.1, q.1) = _
  simp only [ReaderA.edgeDot, Sym2.lift_mk, spinAt_A]

theorem interaction_A {n : ℕ} (G : ReaderA.LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ) (σ : ReaderA.Config n G) :
    ReaderA.interaction G b σ = interaction n (gA G) (strengthOf (liftE G.V G.E) (fun e => b (e.map Subtype.val))) σ := by
  unfold ReaderA.interaction interaction
  rw [sum_liftE G.V G.E (hE_A G), sum_edges _ (liftE_adj G.V G.E (hA_A G))]
  refine Finset.sum_congr rfl fun pq _ => ?_
  exact congrArg _ (edgeDot_A σ pq.1.1 pq.1.2)

theorem twoPoint_A {n : ℕ} (G : ReaderA.LatticeSubgraph) (b : Sym2 (ℤ × ℤ) → ℝ) (x y : G.V) :
    ReaderA.twoPoint n G b x.1 y.1 =
      correlation n (gA G) (strengthOf (liftE G.V G.E) (fun e => b (e.map Subtype.val))) x y := by
  unfold ReaderA.twoPoint ReaderA.gibbsExpect ReaderA.partitionFn correlation partition
  simp only [interaction_A, spinAt_A]
  rfl

theorem closure_A (hF : type_of% @main) : type_of% @ReaderA.reading_thm_main := by
  intro n hn β hβ
  obtain ⟨A, m, hm, h⟩ := hF n hn β hβ
  refine ⟨A, m, hm, fun G b hb x hx y hy => ?_⟩
  have hb' : ∀ e ∈ liftE G.V G.E, 0 ≤ b (e.map Subtype.val) ∧ b (e.map Subtype.val) ≤ β := by
    classical
    intro e he; exact hb _ (Finset.mem_filter.1 he).2
  have := h (gA G) _ (strength_bounds _ _ β hb') ⟨x, hx⟩ ⟨y, hy⟩
  rw [show ReaderA.twoPoint n G b x y = _ from twoPoint_A G b ⟨x, hx⟩ ⟨y, hy⟩]
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  rw [dist_eq] at h2
  exact h2

/-! ## Reader C -/

noncomputable def gC (G : ReaderC.LatticeSub) : LatticeGraph := graphOf (liftE G.V G.E)

theorem hE_C (G : ReaderC.LatticeSub) : ∀ e ∈ G.E, ∃ p q : Site, e = s(p, q) ∧ p ∈ G.V ∧ q ∈ G.V := by
  intro e he
  induction e using Sym2.ind with
  | h p q => obtain ⟨hp, hq, -⟩ := G.edge_mem _ he p q rfl; exact ⟨p, q, rfl, hp, hq⟩

theorem hA_C (G : ReaderC.LatticeSub) : ∀ e ∈ G.E, ∃ p q : Site, e = s(p, q) ∧ |p.1 - q.1| + |p.2 - q.2| = 1 := by
  intro e he
  induction e using Sym2.ind with
  | h p q => obtain ⟨-, -, hadj⟩ := G.edge_mem _ he p q rfl; exact ⟨p, q, rfl, hadj⟩

theorem spinAt_C {n : ℕ} {G : ReaderC.LatticeSub} (τ : G.V → Spin n) (p : G.V) :
    ReaderC.spinAt G τ p.1 = ((τ p : Spin n) : EuclideanSpace ℝ (Fin n)) := by
  simp [ReaderC.spinAt]

theorem edgeTerm_C {n : ℕ} {G : ReaderC.LatticeSub} (τ : G.V → Spin n) (p q : G.V) :
    ReaderC.edgeTerm G τ (Sym2.map Subtype.val s(p, q)) = ⟪((τ p : Spin n) : EuclideanSpace ℝ (Fin n)), (τ q : Spin n)⟫_ℝ := by
  show ReaderC.edgeTerm G τ s(p.1, q.1) = _
  simp only [ReaderC.edgeTerm, Sym2.lift_mk, spinAt_C]

theorem ham_C {n : ℕ} (G : ReaderC.LatticeSub) (b : Sym2 (ℤ × ℤ) → ℝ) (τ : G.V → Spin n) :
    ReaderC.ham G b τ = interaction n (gC G) (strengthOf (liftE G.V G.E) (fun e => b (e.map Subtype.val))) τ := by
  unfold ReaderC.ham interaction
  rw [sum_liftE G.V G.E (hE_C G), sum_edges _ (liftE_adj G.V G.E (hA_C G))]
  refine Finset.sum_congr rfl fun pq _ => ?_
  exact congrArg _ (edgeTerm_C τ pq.1.1 pq.1.2)

theorem corr_C {n : ℕ} (G : ReaderC.LatticeSub) (b : Sym2 (ℤ × ℤ) → ℝ) (x y : G.V) :
    ReaderC.corr (n := n) G b x.1 y.1 =
      correlation n (gC G) (strengthOf (liftE G.V G.E) (fun e => b (e.map Subtype.val))) x y := by
  have hZ : ReaderC.partition n G b = partition n (gC G) (strengthOf (liftE G.V G.E) (fun e => b (e.map Subtype.val))) := by
    unfold ReaderC.partition partition; simp only [ham_C]; rfl
  unfold ReaderC.corr ReaderC.expect ReaderC.gibbs
  simp only [ham_C, hZ, spinAt_C]
  exact integral_gibbs (ReaderC.piMeasure n G)
    (fun τ => Real.exp (interaction n (gC G) (strengthOf (liftE G.V G.E) fun e => b (Sym2.map Subtype.val e)) τ))
    (measurable_interaction n (gC G) _).exp (fun _ => (Real.exp_pos _).le) _ (partition_nonneg _ _ _) _

theorem closure_C (hF : type_of% @main) : type_of% @ReaderC.reading_O80_thm11 := by
  intro n hn β hβ
  obtain ⟨A, m, hm, h⟩ := hF n hn β hβ
  refine ⟨A, m, hm, fun G b hb x y hx hy => ?_⟩
  have hb' : ∀ e ∈ liftE G.V G.E, 0 ≤ b (e.map Subtype.val) ∧ b (e.map Subtype.val) ≤ β := by
    classical
    intro e he; exact hb _ (Finset.mem_filter.1 he).2
  have := h (gC G) _ (strength_bounds _ _ β hb') ⟨x, hx⟩ ⟨y, hy⟩
  rw [show ReaderC.corr (n := n) G b x y = _ from corr_C G b ⟨x, hx⟩ ⟨y, hy⟩]
  refine ⟨this.1, ?_⟩
  have h2 := this.2
  rw [dist_eq, neg_mul] at h2
  exact h2

end TargetO.ClassicalON

#print axioms TargetO.ClassicalON.closure_A
#print axioms TargetO.ClassicalON.closure_B
#print axioms TargetO.ClassicalON.closure_C
