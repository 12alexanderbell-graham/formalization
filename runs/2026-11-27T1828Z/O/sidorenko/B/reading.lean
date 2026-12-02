import Mathlib

open MeasureTheory Filter Topology

namespace ReaderB

/-! ## The table of 22 faces on 13 points -/

/-- Face `j` of the table (columns `i₁ i₂ i₃`), as a three-element set of points `0..12`.
The columns "Opposite face" and "Bits" of the table are derived data and are not used. -/
def faces : Fin 22 → Finset (Fin 13) :=
  ![{0, 1, 3}, {0, 1, 9}, {0, 2, 3}, {0, 2, 9}, {1, 3, 10}, {1, 7, 10}, {1, 7, 12},
    {1, 9, 12}, {2, 3, 4}, {2, 4, 9}, {3, 4, 11}, {3, 10, 11}, {4, 8, 9}, {4, 8, 11},
    {5, 6, 7}, {5, 6, 11}, {5, 7, 10}, {5, 10, 11}, {6, 7, 12}, {6, 8, 11}, {6, 8, 12},
    {8, 9, 12}]

/-- The incidence graph `H` on the disjoint union `I ⊕ J` (points `inl i`, faces `inr j`):
`inl i` is adjacent to `inr j` exactly when `i ∈ faces j`. -/
def H : SimpleGraph (Fin 13 ⊕ Fin 22) :=
  SimpleGraph.fromRel fun a b => ∃ i j, a = Sum.inl i ∧ b = Sum.inr j ∧ i ∈ faces j

/-! ## Densities on finite simple graphs -/

/-- `Hom(H,G)`: the number of all edge-preserving maps (non-injective ones included). -/
noncomputable def hom {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) : ℕ :=
  Nat.card (A →g B)

/-- Number of injective edge-preserving maps, `Inj(H,F)`. -/
noncomputable def inj {V W : Type} (A : SimpleGraph V) (B : SimpleGraph W) : ℕ :=
  Nat.card {f : A →g B // Function.Injective f}

/-- `t(H,G) = Hom(H,G) / |V(G)|^{|V(H)|}` (meaningful when `G` has a vertex). -/
noncomputable def tDens {V W : Type} [Fintype V] [Fintype W]
    (A : SimpleGraph V) (B : SimpleGraph W) : ℝ :=
  (hom A B : ℝ) / (Fintype.card W : ℝ) ^ Fintype.card V

/-- `p(G) = 2|E(G)| / |V(G)|^2` (meaningful when `G` has a vertex). -/
noncomputable def pDens {W : Type} [Fintype W] (B : SimpleGraph W) : ℝ :=
  2 * (Nat.card B.edgeSet : ℝ) / (Fintype.card W : ℝ) ^ 2

/-! ## Theorem 1.1 -/

theorem readingH_vertices : Nat.card (Fin 13 ⊕ Fin 22) = 35 := sorry

theorem readingH_edges : Nat.card H.edgeSet = 66 := sorry

theorem readingH_bipartite : H.Colorable 2 := sorry

/-- Theorem 1.1: `H` has 35 vertices and 66 edges, is bipartite, and there is a finite simple graph
`G` (on `Fin n`, `n ≥ 1`) with at least one edge and `t(H,G) < p(G)^66`. -/
theorem readingSidorenko :
    Nat.card (Fin 13 ⊕ Fin 22) = 35 ∧ Nat.card H.edgeSet = 66 ∧ H.Colorable 2 ∧
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), 1 ≤ n ∧ G.edgeSet.Nonempty ∧
      tDens H G < pDens G ^ 66 := sorry

/-- Corollary 1.2 (i): amplification. -/
theorem readingAmplification :
    ∀ c : ℝ, 0 < c → ∃ (n : ℕ) (F : SimpleGraph (Fin n)),
      0 < pDens F ∧ tDens H F < c * pDens F ^ 66 := sorry

/-- Corollary 1.2 (ii): injective supersaturation fails. `d_s = |E(F_s)| / C(n_s,2)`,
`(n)_35` is the falling factorial `Nat.descFactorial n 35`. -/
theorem readingInjective :
    ∃ (pStar δ : ℝ), pStar ∈ Set.Ioo (0 : ℝ) 1 ∧ 0 < δ ∧
      ∃ (n : ℕ → ℕ) (F : ∀ s, SimpleGraph (Fin (n s))),
        Tendsto n atTop atTop ∧
        Tendsto (fun s => (Nat.card (F s).edgeSet : ℝ) / (Nat.choose (n s) 2 : ℝ))
          atTop (𝓝 pStar) ∧
        ∀ᶠ s in atTop,
          (inj H (F s) : ℝ) ≤
            (1 - δ) * ((n s).descFactorial 35 : ℝ) *
              ((Nat.card (F s).edgeSet : ℝ) / (Nat.choose (n s) 2 : ℝ)) ^ 66 := sorry

/-! ## Graphons and forcing -/

/-- A graphon on the unit interval with Lebesgue measure: a measurable symmetric function
to `[0,1]`. (The finite probability kernel of the paper is identified with its step graphon.) -/
structure Graphon where
  toFun : unitInterval → unitInterval → ℝ
  measurable : Measurable fun q : unitInterval × unitInterval => toFun q.1 q.2
  symm : ∀ x y, toFun x y = toFun y x
  nonneg : ∀ x y, 0 ≤ toFun x y
  le_one : ∀ x y, toFun x y ≤ 1

/-- `t(F,W) = E ∏_{uv ∈ E(F)} W(X_u, X_v)` with independent uniform `X_v`. The product over
the finite edge set is a `finprod` (equal to the ordinary finite product); the integrand is a
bounded measurable function on a probability space, hence integrable, so `∫` has no junk value. -/
noncomputable def tKernel {V : Type} [Fintype V] (F : SimpleGraph V) (W : Graphon) : ℝ :=
  ∫ x : V → unitInterval,
    ∏ᶠ e ∈ F.edgeSet,
      Sym2.lift ⟨fun u v => W.toFun (x u) (x v), fun u v => W.symm _ _⟩ e
    ∂(Measure.pi fun _ : V => (volume : Measure unitInterval))

/-- `F` is `p`-forcing: every sequence of finite simple graphs `G_n` of order tending to infinity,
`p(G_n) → p`, `t(F,G_n) → p^{|E(F)|}` has `t(J,G_n) → p^{|E(J)|}` for every finite simple `J`. -/
def PForcing {V : Type} [Fintype V] (F : SimpleGraph V) (p : ℝ) : Prop :=
  ∀ (N : ℕ → ℕ) (G : ∀ n, SimpleGraph (Fin (N n))),
    Tendsto N atTop atTop →
    Tendsto (fun n => pDens (G n)) atTop (𝓝 p) →
    Tendsto (fun n => tDens F (G n)) atTop (𝓝 (p ^ Nat.card F.edgeSet)) →
    ∀ (k : ℕ) (J : SimpleGraph (Fin k)),
      Tendsto (fun n => tDens J (G n)) atTop (𝓝 (p ^ Nat.card J.edgeSet))

/-- `F` is forcing: `p`-forcing for every `p ∈ (0,1)`. -/
def Forcing {V : Type} [Fintype V] (F : SimpleGraph V) : Prop :=
  ∀ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 → PForcing F p

/-- Corollary 1.3: failure of the forcing conjecture. There are `p ∈ (0,1)` and a nonconstant
graphon `W` with `t(K_2,W) = p` and `t(H,W) = p^66`; consequently `H` is not `p`-forcing, not
forcing, though connected, bipartite and containing a cycle. -/
theorem readingForcing :
    ∃ p : ℝ, p ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∃ W : Graphon, (∃ a b c d, W.toFun a b ≠ W.toFun c d) ∧
        tKernel (⊤ : SimpleGraph (Fin 2)) W = p ∧ tKernel H W = p ^ 66) ∧
      ¬ PForcing H p ∧ ¬ Forcing H ∧
      H.Connected ∧ H.Colorable 2 ∧ ∃ (v : Fin 13 ⊕ Fin 22) (c : H.Walk v v), c.IsCycle := sorry

end ReaderB

/-!
Ambiguities and choices.

* Table: `faces` transcribes the columns i1,i2,i3 of all 22 rows (rows 0..21, points 0..12) as
  `Finset (Fin 13)`. "Opposite face" and "Bits" columns are consequences/auxiliary data and are not
  encoded. Note the table's last row prints opposite face "12 20 7", irrelevant here.
* `H`: `fromRel` on `Fin 13 ⊕ Fin 22` (disjoint union, so labels never collide). The relation is
  symmetrised and loops removed, which is harmless. Edges count corners `(i,j)`, `i ∈ j`: 22*3 = 66.
  Vertex count is stated as `Nat.card` of the vertex type (35); edge count as `Nat.card H.edgeSet`.
  I added bipartiteness (obvious from the incidence structure; the text says "this bipartite graph").
* Finite simple graph `G`: `SimpleGraph (Fin n)`. Every finite simple graph is isomorphic to one of
  these, and `t`, `p` are isomorphism invariants, so no loss. "At least one edge" is `G.edgeSet.Nonempty`,
  and `1 ≤ n` is stated as the text requires `|V(G)| ≥ 1` (it follows from an edge anyway).
* `Hom` counts all edge-preserving maps: `Nat.card (A →g B)` (SimpleGraph homomorphisms, no injectivity).
  The type is finite, so `Nat.card` is not a junk 0. `Inj` is `Nat.card` of injective ones.
* Division: `t`, `p` divide by a power of `|V(G)|`; it is zero only if `n = 0`. Theorem 1.1 and
  Corollary (i) exclude it (`1 ≤ n`, resp. `0 < pDens F`, which forces `n ≥ 1`). In (ii) and forcing
  statements the orders tend to infinity, so the division is by zero for only finitely many indices,
  which cannot affect limits; in (ii), `C(n_s,2) = 0` only for `n_s ≤ 1`, again finitely often, and the
  inequality is required only eventually. `1 - δ` is a real subtraction, not natural.
  `descFactorial n 35` is the natural-number falling factorial (n)_35 = n(n-1)...(n-34), with no
  truncated subtraction in the statement (it is 0 for n < 35, the correct value).
* Corollary (ii): `d_s` written inline as `Nat.card E / Nat.choose n 2` cast to reals. "Orders
  n_s → ∞": `Tendsto n atTop atTop`. "for all sufficiently large s": `∀ᶠ`. `Inj(H,F)` is the number of
  injective homomorphisms (= injective maps of vertices preserving edges, as in the text's
  "injective" counting; the text does not define Inj, this is the natural reading).
  The sequence is a single choice `n`, `F` (existential), `p_*, δ_*` fixed before.
* Graphon: I define a structure (measurable symmetric `[0,1]`-valued function on `[0,1]^2`,
  `unitInterval` with Lebesgue measure, a probability measure in Mathlib). The "finite probability
  kernel identified with its step graphon" is not formalised; the corollary only asserts existence
  of some nonconstant graphon, which is the form that implies the forcing failure. If the kernel
  were meant to be required to be a step function, this is weaker. "Nonconstant" is
  `∃ a b c d, W a b ≠ W c d` (everywhere, not almost-everywhere constant; stronger demand "not a.e.
  constant" would be the more faithful reading and I did not state it).
* `t(K_2,W)`: `K_2` is `⊤ : SimpleGraph (Fin 2)`; the text notes `t(K_2,W) = E W`.
  `tKernel` integrates over `V → unitInterval` with the product measure. Edge product via `finprod`
  over the finite edge set with `Sym2.lift` (well defined by symmetry of `W`).
  Integrability: the integrand is a product of finitely many measurable functions with values in
  `[0,1]`; the integral is then of an integrable function, no junk 0. I did not state this as a lemma.
* Forcing: `PForcing` follows the text: sequences indexed by `ℕ`, graphs `G n` on `Fin (N n)`,
  `p(G_n) → p`, `t(F,G_n) → p^m` with `m = |E(F)|`, conclusion for all finite simple `J` (on `Fin k`,
  all isomorphism types). The limit exponent is `Nat.card edgeSet`. `Forcing` quantifies over
  `p ∈ (0,1)`. The "consequently" part is `¬ PForcing H p ∧ ¬ Forcing H`, with `H` connected,
  bipartite (`Colorable 2`) and containing a cycle (`Walk.IsCycle` on a closed walk). The sentence
  "at this density" ties `p` to the same `p` as the graphon via a single existential.
* `p` density in `PForcing` uses `pDens` (so `|V|^2`, as in the text), not `C(n,2)` normalisation.
* No `ℕ` subtraction, `sSup`, `Real.log`, `rpow`, or `deriv` is used; the `∫` caveat is above.
-/
