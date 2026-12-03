import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Reader A: Cannon's conjecture (O130)

Hyperbolic groups via discrete geodesic triangles in a Cayley graph (Mathlib's
`SimpleGraph.dist`), the Gromov boundary as asymptotic classes of geodesic rays with the
visual topology given by Gromov-product neighbourhoods, and hyperbolic three-space as the
upper half-space with the hyperbolic distance encoded by its hyperbolic cosine.
-/

namespace ReaderA

open Set

section Hyperbolic

variable {G : Type*} [Group G]

/-- The Cayley graph of `G` for `S`: `g ~ h` iff `g ≠ h` and `g⁻¹ h ∈ S` or `h⁻¹ g ∈ S`
(right multiplication by generators, so that `G` acts on the left by graph automorphisms). -/
def cayleyGraph (S : Set G) : SimpleGraph G :=
  SimpleGraph.fromRel (fun g h => g⁻¹ * h ∈ S)

/-- Word distance: the graph distance of the Cayley graph (only used for connected graphs). -/
noncomputable def wdist (S : Set G) (g h : G) : ℕ := (cayleyGraph S).dist g h

/-- `γ 0, …, γ n` is a (vertex) geodesic of the Cayley graph from `a` to `b`. -/
def IsGeodesicSeg (S : Set G) (γ : ℕ → G) (n : ℕ) (a b : G) : Prop :=
  γ 0 = a ∧ γ n = b ∧ ∀ i j, i ≤ j → j ≤ n → wdist S (γ i) (γ j) + i = j

/-- Uniformly `δ`-thin (slim) geodesic triangles: each vertex of one side is within `δ` of a
vertex of one of the two other sides. -/
def ThinTriangles (S : Set G) (δ : ℕ) : Prop :=
  ∀ (a b c : G) (α β γ : ℕ → G) (nα nβ nγ : ℕ),
    IsGeodesicSeg S α nα a b → IsGeodesicSeg S β nβ b c → IsGeodesicSeg S γ nγ c a →
    ∀ i ≤ nα, ∃ j, (j ≤ nβ ∧ wdist S (α i) (β j) ≤ δ) ∨ (j ≤ nγ ∧ wdist S (α i) (γ j) ≤ δ)

/-- `S` is a finite generating set (connected Cayley graph) whose Cayley graph has uniformly
thin geodesic triangles. -/
def IsHyperbolicWRT (S : Set G) : Prop :=
  S.Finite ∧ (cayleyGraph S).Connected ∧ ∃ δ : ℕ, ThinTriangles S δ

/-- `G` is hyperbolic: some Cayley graph for a finite generating set has thin triangles. -/
def IsHyperbolicGroup (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, IsHyperbolicWRT S

/-- Geodesic rays `γ : ℕ → G` (arbitrary start point). -/
def GeodesicRay (S : Set G) : Type _ :=
  {γ : ℕ → G // ∀ i j, i ≤ j → wdist S (γ i) (γ j) + i = j}

/-- Asymptotic rays: bounded distance at equal times. -/
def Asymptotic (S : Set G) (γ γ' : GeodesicRay S) : Prop :=
  ∃ K : ℕ, ∀ n, wdist S (γ.1 n) (γ'.1 n) ≤ K

/-- The Gromov boundary `∂G` (for the generating set `S`): asymptotic classes of rays. -/
def Boundary (S : Set G) : Type _ := Quot (Asymptotic S)

/-- Visual neighbourhood: classes `η` with representatives `γ ∈ ξ`, `γ' ∈ η` based at `1`
whose Gromov product `(γ i · γ' j)_1 = (i + j - d(γ i, γ' j))/2` is eventually `≥ R`. -/
def visualNbhd (S : Set G) (ξ : Boundary S) (R : ℕ) : Set (Boundary S) :=
  {η | ∃ γ γ' : GeodesicRay S, γ.1 0 = 1 ∧ γ'.1 0 = 1 ∧
    Quot.mk _ γ = ξ ∧ Quot.mk _ γ' = η ∧
    ∃ N : ℕ, ∀ i j, N ≤ i → N ≤ j → 2 * R + wdist S (γ.1 i) (γ'.1 j) ≤ i + j}

/-- The visual topology: the sets `visualNbhd S ξ R` form a neighbourhood basis at `ξ`. -/
instance boundaryTopology (S : Set G) : TopologicalSpace (Boundary S) :=
  TopologicalSpace.mkOfNhds (fun ξ => ⨅ R : ℕ, Filter.principal (visualNbhd S ξ R))

end Hyperbolic

/-- The round two-sphere. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Hyperbolic three-space, upper half-space model: points of `ℝ³` with last coordinate
positive (topology: subspace of `ℝ³`, which is the hyperbolic-metric topology). -/
def H3 : Type := {p : Fin 3 → ℝ // 0 < p 2}

instance : TopologicalSpace H3 := inferInstanceAs (TopologicalSpace {p : Fin 3 → ℝ // 0 < p 2})

/-- `cosh` of the hyperbolic distance in the upper half-space:
`cosh d(p,q) = 1 + |p - q|² / (2 p₃ q₃)`; the denominators are positive. -/
noncomputable def coshDist (p q : H3) : ℝ :=
  1 + (∑ i, (p.1 i - q.1 i) ^ 2) / (2 * p.1 2 * q.1 2)

/-- `ρ` acts by isometries of `H³` (`cosh` is injective on `[0, ∞)`). -/
def IsIsometric {G : Type*} [Group G] (ρ : G →* Equiv.Perm H3) : Prop :=
  ∀ g p q, coshDist (ρ g p) (ρ g q) = coshDist p q

/-- Properness as in the excerpt. -/
def IsProperAction {G : Type*} [Group G] (ρ : G →* Equiv.Perm H3) : Prop :=
  ∀ K : Set H3, IsCompact K → {g : G | ((ρ g) '' K ∩ K).Nonempty}.Finite

/-- Cocompactness as in the excerpt. -/
def IsCocompactAction {G : Type*} [Group G] (ρ : G →* Equiv.Perm H3) : Prop :=
  ∃ K : Set H3, IsCompact K ∧ (⋃ g : G, (ρ g) '' K) = univ

/-- Theorem 1.1 (Cannon's conjecture). -/
theorem reading_main {G : Type*} [Group G] (S : Set G) (_hS : IsHyperbolicWRT S)
    (_hbd : Nonempty (Boundary S ≃ₜ Sphere2)) :
    ∃ ρ : G →* Equiv.Perm H3, IsIsometric ρ ∧ IsProperAction ρ ∧ IsCocompactAction ρ ∧
      (ρ.ker : Set G).Finite := sorry

/-- Corollary `cor:torsion-free`: for torsion-free `G`, the action is free, and `H³/G` is a
closed hyperbolic three-manifold with fundamental group `G`, written as a compact space `X`
with a surjective covering map `π : H³ → X` whose fibres are exactly the `G`-orbits of an
isometric action, and `π₁(X, x) ≅ G`. -/
theorem reading_cor_torsion_free {G : Type} [Group G] (S : Set G) (_hS : IsHyperbolicWRT S)
    (_htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (_hbd : Nonempty (Boundary S ≃ₜ Sphere2)) :
    ∃ ρ : G →* Equiv.Perm H3, IsIsometric ρ ∧ IsProperAction ρ ∧ IsCocompactAction ρ ∧
      (∀ g p, ρ g p = p → g = 1) ∧
      ∃ (X : Type) (_ : TopologicalSpace X) (π : H3 → X),
        Continuous π ∧ Function.Surjective π ∧ IsCoveringMap π ∧ CompactSpace X ∧
        (∀ p q, π p = π q ↔ ∃ g, ρ g p = q) ∧
        ∀ x : X, Nonempty (FundamentalGroup X x ≃* G) := sorry

/-- The relator `∏ᵢ [aᵢ, bᵢ]` of the closed orientable surface of genus `g`. -/
def surfaceRel (g : ℕ) : FreeGroup (Fin g ⊕ Fin g) :=
  ((List.finRange g).map fun i =>
    FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
      (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹).prod

/-- `π₁(Σ_g)` for the closed connected orientable surface of genus `g`, by presentation. -/
abbrev SurfaceGroup (g : ℕ) : Type := PresentedGroup ({surfaceRel g} : Set (FreeGroup (Fin g ⊕ Fin g)))

/-- Residual finiteness. -/
def ResiduallyFinite (G : Type*) [Group G] : Prop :=
  ∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N

/-- Corollary `cor:virtual-structure`, the parts that can be written: a finite-index subgroup
isomorphic to `π₁(Σ) ⋊ ℤ`; positive virtual first Betti number (a finite-index subgroup with a
nontrivial homomorphism to `ℤ`); residual finiteness. -/
theorem reading_cor_virtual_structure {G : Type} [Group G] (S : Set G)
    (_hS : IsHyperbolicWRT S) (_htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (_hbd : Nonempty (Boundary S ≃ₜ Sphere2)) :
    (∃ H : Subgroup G, H.FiniteIndex ∧ ∃ (genus : ℕ)
        (φ : Multiplicative ℤ →* MulAut (SurfaceGroup genus)),
        Nonempty (H ≃* (SurfaceGroup genus ⋊[φ] Multiplicative ℤ))) ∧
    (∃ H : Subgroup G, H.FiniteIndex ∧ ∃ f : H →* Multiplicative ℤ, f ≠ 1) ∧
    ResiduallyFinite G := sorry

/-- Right-angled Artin group of a finite simple graph. -/
abbrev RAAG {m : ℕ} (Γ : SimpleGraph (Fin m)) : Type :=
  PresentedGroup {r : FreeGroup (Fin m) | ∃ i j, Γ.Adj i j ∧
    r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of i)⁻¹ * (FreeGroup.of j)⁻¹}

/-- Proxy (strictly weaker) for "virtually compact special": a finite-index subgroup embeds
in a right-angled Artin group. -/
theorem reading_cor_virtual_structure_special_proxy {G : Type} [Group G] (S : Set G)
    (_hS : IsHyperbolicWRT S) (_htf : ∀ g : G, IsOfFinOrder g → g = 1)
    (_hbd : Nonempty (Boundary S ≃ₜ Sphere2)) :
    ∃ H : Subgroup G, H.FiniteIndex ∧ ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)) (f : H →* RAAG Γ),
      Function.Injective f := sorry

end ReaderA

/-
AMBIGUITIES AND CHOICES (Reader A)

1. Hyperbolic group. Mathlib has the Gromov product (`gromovProduct`) but no Gromov-hyperbolic
   spaces or hyperbolic groups, so I define them. Cayley graph: `SimpleGraph.fromRel` with
   `g ~ h` iff `g⁻¹ h ∈ S` (either direction); distance is Mathlib's `SimpleGraph.dist`, which
   is a genuine graph distance because connectedness (i.e. `S` generates `G`) is part of the
   hypothesis `IsHyperbolicWRT`; the `0` junk value for disconnected vertices never arises.
   "A Cayley graph for a finite generating set" is read existentially (`IsHyperbolicGroup`);
   the theorems take the generating set `S` as a parameter with `IsHyperbolicWRT S`, which is
   equivalent because both hyperbolicity and the boundary are independent of `S`.
2. Thin triangles: Rips' slim-triangle condition, on vertex geodesics (maps from
   `{0, …, n}` that are isometric for the word metric) rather than on the metric graph with
   edges as unit segments. Points interior to edges are within one half of a vertex, so this
   is equivalent up to changing `δ`. "Thin" vs "slim" (insize/tripod) definitions are
   equivalent up to constants; I used slim.
3. Boundary: rays are vertex geodesic rays `ℕ → G` with arbitrary start; asymptotic means
   bounded distance at equal times (`∃ K, ∀ n, d(γ n, γ' n) ≤ K`). The quotient uses `Quot`
   (no equivalence proof needed; the relation is an equivalence anyway).
4. Visual topology: neighbourhood basis at `ξ` given by `visualNbhd S ξ R`, the classes having
   representatives based at `1` whose Gromov product (based at `1`, doubled to avoid
   division, and using `|γ i| = i`) is eventually at least `R`; the topology is
   `TopologicalSpace.mkOfNhds`. This is the usual (Bridson–Haefliger) visual topology for
   hyperbolic spaces. What is lost: I do not prove the sets form a neighbourhood basis of the
   resulting topology, that every class has a representative based at `1`, nor
   independence of `S`; also the boundary is built only from vertex rays, not rays in the
   metric graph (equivalent classes).
5. "Homeomorphic to the two-sphere": `Boundary S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
6. H³: upper half-space `{p : Fin 3 → ℝ | p 2 > 0}` with the subspace topology of `ℝ³` (equal
   to the hyperbolic-metric topology; used for "compact"). The hyperbolic metric is given by
   its hyperbolic cosine `1 + |p - q|²/(2 p₃ q₃)` (positive denominators, no arcosh); I do not
   build a `MetricSpace` instance. `Isom(H³)` is the set of permutations preserving this
   quantity; ρ is a homomorphism into `Equiv.Perm H3` together with `IsIsometric ρ`.
   Orientation-reversing isometries are allowed, as the excerpt says.
7. Proper and cocompact exactly as the excerpt defines them; finite kernel as finiteness of
   the set `ρ.ker`.
8. cor:torsion-free: torsion-free written as "every element of finite order is `1`". "Closed
   hyperbolic three-manifold with fundamental group G" is written as: the action is free, and
   there is a compact space `X` with a surjective continuous covering map `π : H³ → X` whose
   fibres are the orbits of the isometric action (so `X = H³/G` carries the descended
   hyperbolic structure and is a topological 3-manifold without boundary), and
   `π₁(X, x) ≅ G` for every `x`. I do not use Mathlib's `ChartedSpace`/`IsManifold` or a
   Riemannian metric (Mathlib has no sectional curvature); the hyperbolic structure is
   recorded through the isometric covering by `H³`. Nonorientable `X` is allowed.
9. cor:virtual-structure: `π₁(Σ)` is written by the standard one-relator presentation of the
   genus-`g` closed orientable surface group (classification of surfaces is used to replace
   the space Σ by its genus; `g = 0, 1` included as the text does not exclude them);
   semidirect product with `ℤ` as `Multiplicative ℤ` via Mathlib's `⋊[φ]`, any action `φ`.
   Positive virtual first Betti number: some finite-index subgroup has a nontrivial
   homomorphism to `ℤ` (equivalent to `b₁ > 0` for finitely generated groups; avoids
   `Module.finrank` junk). Residually finite: written by hand.
   NOT written: "virtually compact special" (needs cube complexes, hyperplanes and Haglund–Wise
   specialness, absent from Mathlib). As a separate, strictly weaker proxy I state that a
   finite-index subgroup embeds in a right-angled Artin group (a consequence of virtual
   compact specialness).
10. Universe: the corollaries take `G : Type` (so `X : Type` and the group isomorphisms live in
   one universe); Theorem 1.1 is universe-polymorphic.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of the excerpt `cannon.tex` (Cannon's conjecture: a hyperbolic group
with boundary S^2 acts properly and cocompactly on H^3 with finite kernel).
Everything is written here from the excerpt; Mathlib has no Gromov boundary and no
hyperbolic 3-space, so both are defined below.
-/

namespace ReaderC

/-- Word length of g with respect to a finite set S (the generators; inverses are
allowed as letters). Junk value 0 for elements not generated by S; the hyperbolic
predicate below requires S to generate, so this is not used at junk inputs. -/
noncomputable def wordLen {G : Type} [Group G] (S : Finset G) (g : G) : ℕ :=
  sInf {n : ℕ | ∃ l : List G, l.length = n ∧ (∀ s ∈ l, s ∈ S ∨ s⁻¹ ∈ S) ∧ l.prod = g}

/-- Cayley-graph distance on vertices: d(g, h) = |g⁻¹ h|_S (left-invariant). -/
noncomputable def wordDist {G : Type} [Group G] (S : Finset G) (g h : G) : ℕ :=
  wordLen S (g⁻¹ * h)

/-- Vertex p is within δ of some vertex P j with j ≤ m. -/
def NearSide {G : Type} [Group G] (S : Finset G) (δ : ℕ) (p : G) (P : ℕ → G) (m : ℕ) : Prop :=
  ∃ j ≤ m, wordDist S p (P j) ≤ δ

/-- σ is a geodesic segment in the Cayley graph (on vertices) from x to y of length n:
σ 0 = x, σ n = y, and d(σ i, σ j) = |i - j| for i, j ≤ n. -/
def IsGeodesicSeg {G : Type} [Group G] (S : Finset G) (x y : G) (n : ℕ) (σ : ℕ → G) : Prop :=
  σ 0 = x ∧ σ n = y ∧ ∀ i ≤ n, ∀ j ≤ n, wordDist S (σ i) (σ j) = Nat.dist i j

/-- δ-thin geodesic triangles: for every geodesic triangle with sides σ (x→y),
τ (y→z), ρ (z→x), every point of each side is within δ of some point of the other two. -/
def IsThinTriangles {G : Type} [Group G] (S : Finset G) (δ : ℕ) : Prop :=
  ∀ (x y z : G) (n m k : ℕ) (σ τ ρ : ℕ → G),
    IsGeodesicSeg S x y n σ → IsGeodesicSeg S y z m τ → IsGeodesicSeg S z x k ρ →
    (∀ i ≤ n, NearSide S δ (σ i) τ m ∨ NearSide S δ (σ i) ρ k) ∧
    (∀ j ≤ m, NearSide S δ (τ j) σ n ∨ NearSide S δ (τ j) ρ k) ∧
    (∀ l ≤ k, NearSide S δ (ρ l) σ n ∨ NearSide S δ (ρ l) τ m)

/-- G is hyperbolic: it has a finite generating set S for which the Cayley graph has
uniformly thin geodesic triangles (on vertices; see the comment block). -/
def IsHyperbolicGroup (G : Type) [Group G] : Prop :=
  ∃ S : Finset G, Subgroup.closure (S : Set G) = ⊤ ∧ ∃ δ : ℕ, IsThinTriangles S δ

/-- Geodesic ray from the identity vertex in the Cayley graph. -/
def IsGeodesicRay {G : Type} [Group G] (S : Finset G) (γ : ℕ → G) : Prop :=
  γ 0 = 1 ∧ ∀ i j : ℕ, wordDist S (γ i) (γ j) = Nat.dist i j

/-- Two rays are asymptotic when they stay at bounded distance: sup_n d(γ n, γ' n) < ∞. -/
def RayAsymp {G : Type} [Group G] (S : Finset G) (γ γ' : ℕ → G) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, wordDist S (γ n) (γ' n) ≤ C

/-- The Gromov boundary as the set of asymptotic classes of geodesic rays (each class is
recorded as the set of all rays asymptotic to a given ray). No topology is built in. -/
def Boundary {G : Type} [Group G] (S : Finset G) : Type :=
  {c : Set (ℕ → G) // ∃ γ : ℕ → G, IsGeodesicRay S γ ∧
    c = {γ' | IsGeodesicRay S γ' ∧ RayAsymp S γ γ'}}

/-- The round two-sphere, as in the brief. -/
abbrev Sphere2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Upper half-space model of H^3: points (x, y, t) with t > 0. -/
abbrev H3 : Type := {p : EuclideanSpace ℝ (Fin 3) // 0 < p 2}

/-- Hyperbolic distance in the upper half-space model:
cosh d = 1 + |p - q|^2 / (2 p_t q_t), with d = arcosh(·) = log(a + sqrt(a^2 - 1)).
The argument of log is positive because a ≥ 1. -/
noncomputable def hdist (p q : H3) : ℝ :=
  let a : ℝ := 1 + ‖p.1 - q.1‖ ^ 2 / (2 * p.1 2 * q.1 2)
  Real.log (a + Real.sqrt (a ^ 2 - 1))

/-- f is an isometry of H^3 (bijective and distance-preserving). -/
def IsH3Isometry (f : H3 → H3) : Prop :=
  Function.Bijective f ∧ ∀ p q : H3, hdist (f p) (f q) = hdist p q

/-- ρ is a homomorphism G → Isom(H^3) (written as a map into bijective isometries
with composition). -/
def IsH3ActionHom {G : Type} [Group G] (ρ : G → H3 → H3) : Prop :=
  (∀ g : G, IsH3Isometry (ρ g)) ∧ ∀ g h : G, ρ (g * h) = ρ g ∘ ρ h

/-- The action is proper: for each compact K, only finitely many g move K to meet K. -/
def IsProperAction {G : Type} [Group G] (ρ : G → H3 → H3) : Prop :=
  ∀ K : Set H3, IsCompact K → {g : G | ∃ p ∈ K, ρ g p ∈ K}.Finite

/-- The action is cocompact: one compact set K has translates covering H^3. -/
def IsCocompactAction {G : Type} [Group G] (ρ : G → H3 → H3) : Prop :=
  ∃ K : Set H3, IsCompact K ∧ ∀ p : H3, ∃ g : G, ∃ q ∈ K, ρ g q = p

/-- Theorem 1.1 (Cannon's conjecture). Let S be a finite generating set of G with
δ-thin geodesic triangles, and let ∂G (the Gromov boundary of the Cayley graph for S)
carry any topology that makes it homeomorphic to the 2-sphere. Then there is a
homomorphism ρ : G → Isom(H^3) acting properly and cocompactly with finite kernel.
(The topology is an instance argument: the visual topology is NOT encoded.) -/
theorem reading_thm_1_1 {G : Type} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (δ : ℕ) (hthin : IsThinTriangles S δ)
    [TopologicalSpace (Boundary S)]
    (hS2 : Nonempty (Boundary S ≃ₜ Sphere2)) :
    ∃ ρ : G → H3 → H3, IsH3ActionHom ρ ∧ IsProperAction ρ ∧ IsCocompactAction ρ ∧
      Set.Finite {g : G | ρ g = fun p => p} := sorry

/-- Corollary (cor:torsion-free): for torsion-free G, the action is free (every point
stabilizer is trivial), so H^3/G is a closed hyperbolic 3-manifold with fundamental group G.
Stated through the free proper cocompact action; orientability is not assumed. -/
theorem reading_cor_torsion_free {G : Type} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (δ : ℕ) (hthin : IsThinTriangles S δ)
    (htf : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1)
    [TopologicalSpace (Boundary S)]
    (hS2 : Nonempty (Boundary S ≃ₜ Sphere2)) :
    ∃ ρ : G → H3 → H3, IsH3ActionHom ρ ∧ IsProperAction ρ ∧ IsCocompactAction ρ ∧
      ∀ g : G, ∀ p : H3, ρ g p = p → g = 1 := sorry

/-- Surface group of a closed connected orientable surface of genus g (g = 0 gives the
sphere, trivial group), as a one-relator presentation with generators a_i = inl i,
b_i = inr i and relator ∏ [a_i, b_i]. -/
noncomputable abbrev SurfaceGroup (g : ℕ) : Type :=
  PresentedGroup
    ({(List.ofFn (fun i : Fin g =>
        FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
          (FreeGroup.of (Sum.inl i))⁻¹ * (FreeGroup.of (Sum.inr i))⁻¹)).prod} :
      Set (FreeGroup (Fin g ⊕ Fin g)))

/-- Corollary (cor:virtual-structure), written in part. Virtual surface-by-Z structure:
some finite-index subgroup H is isomorphic to π_1(Σ) ⋊ ℤ for an automorphism α of
π_1(Σ). Positive virtual first Betti number: some finite-index H has a nonzero
homomorphism from its abelianization to ℤ. Residual finiteness: for g ≠ 1 there is a
finite group Q and a homomorphism to Q not killing g. Virtually compact special is
NOT written (no Mathlib notion). -/
theorem reading_cor_virtual_structure {G : Type} [Group G] (S : Finset G)
    (hgen : Subgroup.closure (S : Set G) = ⊤) (δ : ℕ) (hthin : IsThinTriangles S δ)
    (htf : ∀ g : G, g ≠ 1 → ∀ n : ℕ, 0 < n → g ^ n ≠ 1)
    [TopologicalSpace (Boundary S)]
    (hS2 : Nonempty (Boundary S ≃ₜ Sphere2)) :
    (∃ H : Subgroup G, H.FiniteIndex ∧ ∃ g : ℕ, ∃ α : MulAut (SurfaceGroup g),
      Nonempty (H ≃* SemidirectProduct (SurfaceGroup g) (Multiplicative ℤ)
        (zpowersHom (MulAut (SurfaceGroup g)) α))) ∧
    (∃ H : Subgroup G, H.FiniteIndex ∧
      ∃ φ : Additive (Abelianization H) →+ ℤ, φ ≠ 0) ∧
    (∀ g : G, g ≠ 1 → ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (φ : G →* Q), φ g ≠ 1) := sorry

end ReaderC

/-!
## Ambiguities and choices (reader C, cannon)

1. Hyperbolic group. I do not use Mathlib (none for Gromov hyperbolicity). A group is
   hyperbolic here if there is a finite S with Subgroup.closure S = ⊤ and some δ such that
   the Cayley graph has δ-thin geodesic triangles. The Cayley graph is taken on VERTICES
   only (geodesics are sequences of group elements whose pairwise word distances are
   |i - j|), not on the metric realization with edge points. This is not literally the
   excerpt's "Cayley graph" and I did not prove that the two notions agree (the standard
   fact is that they do, up to changing δ); it is a loss.
   The word metric is the sInf over words in S ∪ S⁻¹; sInf of the empty set would be 0,
   so the generation hypothesis `closure S = ⊤` is present in every statement that uses
   wordDist, and I rely on it to rule out the junk value.

2. Gromov boundary. Mathlib has none. I define ∂G as the set of asymptotic classes of
   geodesic rays from the identity vertex, each class recorded as the set of rays
   asymptotic to a fixed ray (RayAsymp: bounded distance sup_n d(γ n, γ' n) < ∞). The
   class of a ray is then a Set (ℕ → G), so no quotient or setoid proof is needed. I did
   not prove that RayAsymp is an equivalence relation, so "class" is only the intended
   notion when it is; this is a loss. The boundary depends on the chosen S, which is the
   excerpt's implicit convention.

3. Visual topology: NOT encoded. The theorem takes an arbitrary instance
   [TopologicalSpace (Boundary S)] and the hypothesis Nonempty (Boundary S ≃ₜ Sphere2).
   The excerpt's boundary carries the visual topology; my reading does not pin the
   topology down, so the statement quantifies over whatever topology is supplied. This
   is a mismatch: when the supplied topology is the visual one the reading matches the
   excerpt, and for any other topology the reading's hypothesis is a different claim,
   so the reading can be wrong in either direction. The main session should treat this
   as a known gap.

4. Sphere. `Sphere2 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` with the subtype
   topology, as the brief specifies.

5. Hyperbolic 3-space. I use the upper half-space model H3 = {p ∈ ℝ³ : p_t > 0} with the
   standard hyperbolic distance cosh d = 1 + |p - q|² / (2 p_t q_t). The distance is
   defined by hdist (arcosh via Real.log and Real.sqrt; the argument a ≥ 1 so log is of a
   positive number). I do not prove hdist is a metric; the theorem uses only the
   isometry condition on hdist, so the metric axioms are not needed for the reading.
   H3 has the subtype topology from ℝ³, which agrees with the hyperbolic metric topology.

6. Isometry group and actions. Isom(H³) is replaced by bijective distance-preserving maps
   (IsH3Isometry), and a "homomorphism G → Isom(H³)" by a map ρ : G → (H3 → H3) with
   ρ(gh) = ρ g ∘ ρ h and each ρ g an isometry (IsH3ActionHom). Since composition of
   bijective isometries is a bijective isometry, this is the usual action; no group
   structure on Isom is built.

7. Proper and cocompact, as the excerpt states: proper means for every compact K the set
   {g | ∃ p ∈ K, ρ g p ∈ K} is finite; cocompact means some compact K has ⋃_g ρ g(K) = H³
   (written as: every p is ρ g q for some g and q ∈ K). Finite kernel: {g | ρ g = id} is
   finite. Orientation-reversing isometries are allowed (no orientation hypothesis).

8. Corollary cor:torsion-free. Torsion-free means: g ≠ 1 implies g^n ≠ 1 for n > 0. The
   conclusion is stated through the free proper cocompact action: every stabilizer
   {g | ρ g p = p} is trivial. I did NOT encode "H³/G is a closed hyperbolic 3-manifold
   with fundamental group G", since Mathlib has no manifold quotient notion; the free
   action is the stated proxy. Nonorientability is not excluded.

9. Corollary cor:virtual-structure. Written in part:
   - surface group: a one-relator presentation ⟨a_i, b_i | ∏[a_i, b_i]⟩ of genus g ≥ 0
     (g = 0 is the trivial group, the sphere);
   - virtual surface-by-Z: some finite-index H ≅ π_1(Σ) ⋊_α ℤ, with ℤ acting through
     zpowersHom of an automorphism α (MulAut). Note this allows any automorphism α;
   - positive virtual first Betti number: some finite-index H with a nonzero hom from
     the abelianization to ℤ (equivalent to b_1 ≥ 1 for finitely generated abelianization);
   - residually finite: for g ≠ 1 some finite group Q and a hom G → Q with φ g ≠ 1.
   NOT written: "virtually compact special" (no Mathlib notion, and I did not invent one).
   Also: "closed connected orientable surface" is written only through its one-relator
   presentation, which I took from the standard genus-g formula; I did not check it
   against a topological surface.

10. Torsion-free hypothesis is stated pointwise (htf); "torsion-free" is used as in the
    excerpt.

11. Theorems are stated with the given S, δ, closure hypothesis and the instance topology.
    The statement that G is hyperbolic is encoded through the presence of S and δ rather
    than through IsHyperbolicGroup, which is defined but not used in the theorems (to keep
    the boundary's dependence on S explicit).
-/

end WrapC
