import Mathlib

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
