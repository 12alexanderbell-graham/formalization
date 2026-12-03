import Mathlib

namespace ReaderB

/-! ## Hyperbolic groups, via the word metric on vertices of the Cayley graph -/

section Hyperbolic

variable {G : Type*} [Group G]

/-- Adjacency in the Cayley graph for the finite generating set `S` (right multiplication
by `s` or `s⁻¹`, `s ∈ S`). -/
def Adj (S : Finset G) (a b : G) : Prop := a⁻¹ * b ∈ (S : Set G) ∪ (S : Set G)⁻¹

/-- `p 0, ..., p n` is an edge path from `a` to `b` (values of `p` beyond `n` are irrelevant). -/
def IsPath (S : Finset G) (n : ℕ) (p : ℕ → G) (a b : G) : Prop :=
  p 0 = a ∧ p n = b ∧ ∀ i < n, Adj S (p i) (p (i + 1))

/-- A geodesic: an edge path of length `n` such that no edge path from `a` to `b` is shorter. -/
def IsGeodesic (S : Finset G) (n : ℕ) (p : ℕ → G) (a b : G) : Prop :=
  IsPath S n p a b ∧ ∀ (m : ℕ) (q : ℕ → G), IsPath S m q a b → n ≤ m

/-- `a` and `b` are at word distance at most `δ`. -/
def Near (S : Finset G) (δ : ℕ) (a b : G) : Prop := ∃ (m : ℕ) (q : ℕ → G), m ≤ δ ∧ IsPath S m q a b

/-- Geodesic triangles with vertices in `G` are `δ`-thin: every vertex of a side is within `δ`
of a vertex of one of the two other sides. -/
def IsThinWith (S : Finset G) (δ : ℕ) : Prop :=
  ∀ (a b c : G) (n₁ n₂ n₃ : ℕ) (p q r : ℕ → G),
    IsGeodesic S n₁ p a b → IsGeodesic S n₂ q b c → IsGeodesic S n₃ r c a →
    ∀ i ≤ n₁, (∃ j ≤ n₂, Near S δ (p i) (q j)) ∨ (∃ j ≤ n₃, Near S δ (p i) (r j))

/-- Hyperbolic group: some finite generating set has a uniformly thin Cayley graph. -/
def IsHyperbolicGroup (G : Type*) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℕ, IsThinWith S δ

/-! ## Gromov boundary: asymptotic classes of geodesic rays from `1`, with the quotient of the
topology of pointwise convergence (product of discrete topologies). -/

/-- Geodesic rays from the identity vertex. -/
def IsRay (S : Finset G) (r : ℕ → G) : Prop := r 0 = 1 ∧ ∀ n, IsGeodesic S n r 1 (r n)

def GeodRay (S : Finset G) : Type _ := {r : ℕ → G // IsRay S r}

/-- Asymptotic: at uniformly bounded distance at every time. -/
def AsymRel (S : Finset G) (r r' : GeodRay S) : Prop := ∃ K : ℕ, ∀ n, Near S K (r.1 n) (r'.1 n)

@[instance_reducible] def rayTop (S : Finset G) : TopologicalSpace (GeodRay S) :=
  TopologicalSpace.induced (fun r : GeodRay S => r.1)
    (@Pi.topologicalSpace ℕ (fun _ => G) (fun _ => ⊥))

/-- The Gromov boundary `∂G` (for the generating set `S`). -/
def Bdry (S : Finset G) : Type _ := Quot (AsymRel S)

instance instBdryTop (S : Finset G) : TopologicalSpace (Bdry S) :=
  TopologicalSpace.coinduced (Quot.mk (AsymRel S) : GeodRay S → Bdry S) (rayTop S)

end Hyperbolic

/-! ## Hyperbolic 3-space: upper half-space model, metric through `cosh d` -/

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Upper half-space `{(x, y, t) : t > 0}` with the subspace topology. -/
abbrev H3 : Type := {p : E3 // 0 < p 2}

/-- `cosh` of the hyperbolic distance between two points. -/
noncomputable def coshDist (p q : H3) : ℝ := 1 + ‖p.1 - q.1‖ ^ 2 / (2 * p.1 2 * q.1 2)

/-- The isometry group: bijections preserving `cosh d` (equivalently `d`). -/
def HypIsom : Subgroup (Equiv.Perm H3) where
  carrier := {f | ∀ p q, coshDist (f p) (f q) = coshDist p q}
  mul_mem' := by
    intro f g hf hg p q
    show coshDist (f (g p)) (f (g q)) = coshDist p q
    rw [hf, hg]
  one_mem' := by intro p q; rfl
  inv_mem' := by
    intro f hf p q
    have := hf (f⁻¹ p) (f⁻¹ q)
    simpa using this.symm

section Action

variable {G : Type*} [Group G]

/-- Properness: `{g | ρ g K ∩ K ≠ ∅}` is finite for every compact `K`. -/
def IsProperAction (ρ : G →* HypIsom) : Prop :=
  ∀ K : Set H3, IsCompact K → {g : G | (((fun p => (ρ g).1 p) '' K) ∩ K).Nonempty}.Finite

/-- Cocompactness: one compact set has translates covering `H3`. -/
def IsCocompactAction (ρ : G →* HypIsom) : Prop :=
  ∃ K : Set H3, IsCompact K ∧ ∀ p : H3, ∃ g : G, ∃ q ∈ K, (ρ g).1 q = p

/-- Freeness. -/
def IsFreeAction (ρ : G →* HypIsom) : Prop := ∀ g : G, g ≠ 1 → ∀ p : H3, (ρ g).1 p ≠ p

/-- Orbit relation, whose quotient is `H3 / ρ(G)`. -/
def orbitSetoid (ρ : G →* HypIsom) : Setoid H3 where
  r p q := ∃ g : G, (ρ g).1 p = q
  iseqv := ⟨fun p => ⟨1, by simp⟩,
    fun ⟨g, h⟩ => ⟨g⁻¹, by rw [← h]; simp⟩,
    fun ⟨g, h⟩ ⟨g', h'⟩ => ⟨g' * g, by rw [← h', ← h]; simp⟩⟩

/-- Closed (compact, boundaryless) topological 3-manifold: compact, Hausdorff, second countable,
and every point has an open neighbourhood homeomorphic to `ℝ³`. -/
def IsClosedThreeManifold (X : Type*) [TopologicalSpace X] : Prop :=
  CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
    ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ E3)

/-- `G` is hyperbolic and `∂G` is homeomorphic to the two-sphere (for one, hence every,
finite generating set). -/
def IsHypWithSphereBoundary (G : Type*) [Group G] : Prop :=
  ∃ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ ∧ (∃ δ : ℕ, IsThinWith S δ) ∧
    Nonempty (Bdry S ≃ₜ Metric.sphere (0 : E3) 1)

/-- Theorem 1.1 (Cannon's conjecture). -/
theorem readingTheorem1_1 (G : Type*) [Group G] (h : IsHypWithSphereBoundary G) :
    ∃ ρ : G →* HypIsom, IsProperAction ρ ∧ IsCocompactAction ρ ∧ (ρ.ker : Set G).Finite :=
  sorry

/-- Corollary `cor:torsion-free`: through a free proper cocompact isometric action whose
quotient is a closed 3-manifold with fundamental group `G`. -/
theorem readingCorollaryTorsionFree (G : Type*) [Group G] (h : IsHypWithSphereBoundary G)
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    ∃ ρ : G →* HypIsom, IsFreeAction ρ ∧ IsProperAction ρ ∧ IsCocompactAction ρ ∧
      IsClosedThreeManifold (Quotient (orbitSetoid ρ)) ∧
      ∃ x : Quotient (orbitSetoid ρ), Nonempty (FundamentalGroup (Quotient (orbitSetoid ρ)) x ≃* G) :=
  sorry

/-- Fundamental group of the closed orientable surface of genus `g`, by the standard presentation. -/
abbrev surfaceGroup (g : ℕ) : Type :=
  PresentedGroup ({(List.ofFn fun i : Fin g =>
    (FreeGroup.of (i, false) : FreeGroup (Fin g × Bool)) * FreeGroup.of (i, true) *
      (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹).prod} :
    Set (FreeGroup (Fin g × Bool)))

/-- Corollary `cor:virtual-structure`, without "virtually compact special". -/
theorem readingCorollaryVirtualStructure (G : Type*) [Group G] (h : IsHypWithSphereBoundary G)
    (htf : ∀ g : G, IsOfFinOrder g → g = 1) :
    (∃ H : Subgroup G, H.FiniteIndex ∧ ∃ (g : ℕ) (φ : Multiplicative ℤ →* MulAut (surfaceGroup g)),
        Nonempty (H ≃* (surfaceGroup g ⋊[φ] Multiplicative ℤ))) ∧
    (∃ H : Subgroup G, H.FiniteIndex ∧ 0 < Module.rank ℤ (Additive (Abelianization H))) ∧
    Group.ResiduallyFinite G :=
  sorry

end Action

/-
AMBIGUITIES AND CHOICES

* Mathlib has no Gromov-hyperbolic metric spaces nor Cayley graphs as metric spaces that I used;
  everything is defined from scratch.
* Hyperbolic group: G a group, S a finite generating set (Finset), word metric on VERTICES via
  edge paths in the Cayley graph (generators s and s^-1, right multiplication). Geodesic = edge
  path of minimal length (no sInf: minimality stated as a universal). Triangles have vertices in G
  and sides geodesic edge paths; thin means every vertex of a side is within δ (word distance, as
  existence of a path of length ≤ δ) of a vertex of one of the other two sides. LOST: points in
  the interior of edges and triangles with non-vertex corners (equivalent up to changing δ by a
  constant). "Some generating set" is used in the definition; independence of S is a theorem.
* Boundary: classes of geodesic rays r : ℕ → G with r 0 = 1 (basepoint the identity), r n at
  word distance n; asymptotic iff ∃ K bounded distance at all times (the relation is a genuine
  equivalence, so the `Quot` is the set of classes). Visual topology = quotient of the topology of
  pointwise convergence on rays (product of discrete topologies; for the proper Cayley graph this
  is the compact-open topology of Bridson-Haefliger III.H.3). LOST: I do not prove it agrees
  with the Gromov-product topology. The quotient relation is an equivalence so `Quot` is not junk.
  Rays from the identity only: these represent each class of the boundary, as the graph is proper.
* "Homeomorphic to the two-sphere": `Bdry S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`
  (subspace topology) for some finite generating set S that makes G hyperbolic (equivalent to all).
* H^3: upper half-space {(x,y,t) : t > 0} ⊂ ℝ³ with the subspace topology, metric d defined
  implicitly through cosh d = 1 + |p-q|²/(2 t t') (positive denominator, no junk). I do not define
  d itself (no arcosh); the isometry group is the group of bijections preserving cosh d, which are
  exactly the bijections preserving d since cosh is injective on [0,∞). The topology of the metric
  coincides with the Euclidean subspace one (not proved), used for "compact".
* Isom(H^3) includes orientation reversing isometries (all distance preserving bijections).
* Proper and cocompact exactly as in the excerpt: finiteness of {g | ρ g K ∩ K ≠ ∅} for every
  compact K; one compact K with translates covering. Finite kernel: `(ρ.ker : Set G).Finite`
  (Set.Finite, not Nat.card).
* Corollary torsion-free: Mathlib has no hyperbolic (Riemannian) manifolds. I state it through:
  an isometric free proper cocompact action ρ (so H^3/ρ(G) is by construction hyperbolic),
  the orbit space (a Quotient with the quotient topology) is a closed topological 3-manifold
  (compact, T2, second countable, locally homeomorphic to ℝ³), and its fundamental group
  (Mathlib's `FundamentalGroup`, at some basepoint) is isomorphic to G as a monoid-with-mul
  (`≃*`). The Riemannian structure of the quotient is not formalized; ρ injective follows from
  freeness. "Torsion-free" is: every element of finite order is 1.
* Corollary virtual structure: written: finite index subgroup ≅ π₁(Σ) ⋊ ℤ with Σ a closed
  orientable surface of genus g (g : ℕ arbitrary; surface group by standard presentation,
  not via topological surfaces; connectedness and orientability are encoded by this
  presentation; genus 0 gives the trivial group), ℤ acting through any hom ℤ → Aut; positive
  virtual first Betti number: some finite-index H has Module.rank ℤ (H^ab) > 0 (torsion-free rank,
  cardinal-valued, no junk); residually finite via Mathlib's `ResiduallyFinite`.
  CANNOT write: "virtually compact special" (needs compact special cube complexes, not in
  Mathlib); that conjunct is omitted.
-/

end ReaderB
