import Mathlib

/-!
Reader C, family matchings: reading of `fpras.tex` and `entropy.tex`.
Computation model: Mathlib's `Turing.TM2ComputableAux Bool Bool` (a `FinTM2` with input and output
stacks over `Bool`), run with `Turing.TM2OutputsInTime`. `TM2OutputsInTime` is data, so each run is
stated as `Nonempty`. Randomized algorithms are a deterministic machine reading `x ++ coins`, with a
coin string of fixed polynomial length; probabilities are fractions of coin strings.
Inputs and outputs are encoded by parameters (fixed binary encodings), and times are measured in
their lengths. Polynomial bounds are `Polynomial ℕ` evaluated at the stated measure.
-/

open Classical

namespace ReaderC

/-! ## FPRAS paper

A graph is `SimpleGraph (Fin n)`. A matching is `M : Finset (Sym2 (Fin n))`, and a perfect matching
of `G` is a set of edges of `G` covering each vertex exactly once. `Z(G)` counts them.
Inputs `(G, ε, δ)` are encoded by the parameter `encIn`, and `ε, δ` are rationals. -/

noncomputable def IsPMS {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : Fin n, ∃! e, e ∈ M ∧ v ∈ e

/-- `Z(G)`: the number of perfect matchings (as edge sets). `Set.ncard` is the true count because
the set is finite (subsets of the finite `Sym2 (Fin n)`). -/
noncomputable def Zc {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  Set.ncard {M : Finset (Sym2 (Fin n)) | IsPMS G M}

/-- Binary-encoded input measure: encoding length plus `ε⁻¹` and the bit length of `δ⁻¹`. -/
noncomputable def fpMeas (x : List Bool) (ε δ : ℚ) : ℕ :=
  x.length + ⌈(1 / ε : ℚ)⌉₊ + Nat.size ⌈(1 / δ : ℚ)⌉₊

/-- Run of a randomized machine on `x ++ coins` in at most `t` steps with output `y`. -/
noncomputable def RunsIn (A : Turing.TM2ComputableAux Bool Bool) (t : ℕ) (x c y : List Bool) : Prop :=
  Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (x ++ c))
    (some (List.map A.outputAlphabet.invFun y)) t)

/-- Theorem thm:main (FPRAS). One uniform randomized algorithm; the coin-string length and the
time bound are the fixed polynomials `q`, `p` at the measure `fpMeas`. "Always" is every coin
string; the zero clause holds on every execution. -/
theorem reading_fpras (encIn : (n : ℕ) → SimpleGraph (Fin n) → ℚ → ℚ → List Bool)
    (encQ : ℚ → List Bool) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ε δ : ℚ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
        (∀ c : Fin (q.eval (fpMeas (encIn n G ε δ) ε δ)) → Bool, ∃ Zh : ℚ, 0 ≤ Zh ∧
          RunsIn A (p.eval (fpMeas (encIn n G ε δ) ε δ)) (encIn n G ε δ) (List.ofFn c) (encQ Zh)) ∧
        (∀ (c : Fin (q.eval (fpMeas (encIn n G ε δ) ε δ)) → Bool) (Zh : ℚ),
          RunsIn A (p.eval (fpMeas (encIn n G ε δ) ε δ)) (encIn n G ε δ) (List.ofFn c) (encQ Zh) →
            (Zc G = 0 → Zh = 0)) ∧
        (1 - (δ : ℝ) ≤
          (Set.ncard {c : Fin (q.eval (fpMeas (encIn n G ε δ) ε δ)) → Bool | ∃ Zh : ℚ,
              RunsIn A (p.eval (fpMeas (encIn n G ε δ) ε δ)) (encIn n G ε δ) (List.ofFn c)
                (encQ Zh) ∧ (1 - (ε : ℝ)) * (Zc G : ℝ) ≤ (Zh : ℝ) ∧
                (Zh : ℝ) ≤ (1 + (ε : ℝ)) * (Zc G : ℝ)} : ℝ) /
            2 ^ q.eval (fpMeas (encIn n G ε δ) ε δ)) := by
  sorry

/-! ## Entropy paper

Loopless multigraph: `V` vertices, `E` labelled edges, each edge with two distinct endpoints
given as an unordered pair `ends e : Sym2 V` that is not a diagonal (so parallel edges have
distinct labels and equal endpoints). A perfect matching is `M : Finset E` covering each vertex
exactly once. `PMs G` is the finite family `𝓜(G)`. The polytope is the convex hull of the
indicator vectors in `E → ℝ`. Entropy uses `Real.negMulLog`, which is `-x log x` with
`0 log 0 = 0` because `Real.log 0 = 0`. -/

structure MG (V E : Type) where
  ends : E → Sym2 V
  nondiag : ∀ e, ¬ (ends e).IsDiag

variable {V E : Type} [Fintype V] [Fintype E]

noncomputable def IsPM (G : MG V E) (M : Finset E) : Prop := ∀ v : V, ∃! e, e ∈ M ∧ v ∈ G.ends e

/-- `𝓜(G)` as a finite family of edge sets. -/
noncomputable def PMs (G : MG V E) : Finset (Finset E) :=
  Finset.univ.filter (fun M => IsPM G M)

noncomputable def NG (G : MG V E) : ℕ := (PMs G).card

noncomputable def indic (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

/-- `P(G) = conv{1_M}` in `E → ℝ`. -/
noncomputable def PolyP (G : MG V E) : Set (E → ℝ) :=
  convexHull ℝ {x | ∃ M ∈ PMs G, x = indic M}

/-- A probability law on `𝓜(G)`: nonnegative, zero off `𝓜(G)`, total mass one. -/
noncomputable def IsLaw (G : MG V E) (p : Finset E → ℝ) : Prop :=
  (∀ M, 0 ≤ p M) ∧ (∀ M, M ∉ PMs G → p M = 0) ∧ (∑ M ∈ PMs G, p M) = 1

/-- `Ent(p) = Σ_M -p_M log p_M`, with `negMulLog` giving the convention `0 log 0 = 0`. -/
noncomputable def Ent (G : MG V E) (p : Finset E → ℝ) : ℝ :=
  ∑ M ∈ PMs G, Real.negMulLog (p M)

/-- Laws on `𝓜(G)` with mean `x`. -/
noncomputable def Lawx (G : MG V E) (x : E → ℝ) : Set (Finset E → ℝ) :=
  {p | IsLaw G p ∧ ∀ e, (∑ M ∈ PMs G, p M * indic M e) = x e}

/-- `H(x) = sup` of entropies of laws with mean `x`. For `x ∈ P(G)` the set is nonempty (the
convex-hull representation gives a law) and bounded above by `log N(G)` (entropy of a law on
`N(G)` points), so this `sSup` is the text's maximum (attained by compactness). -/
noncomputable def Hent (G : MG V E) (x : E → ℝ) : ℝ :=
  sSup (Ent G '' Lawx G x)

/-- `F(x) = -Σ x_e log x_e` and `B(x) = -Σ (1 - x_e) log (1 - x_e)`. -/
noncomputable def Fx (G : MG V E) (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (x e)
noncomputable def Bx (G : MG V E) (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (1 - x e)

/-- Theorem ent:main: `F(x) - (2 - 2/m) B(x) ≤ H(x) ≤ F(x)` for `|V| = 2m ≥ 2` with a perfect
matching, every `x ∈ P(G)`. Real division by `m`. -/
theorem reading_entropy_main (G : MG V E) (m : ℕ) (hm : 1 ≤ m)
    (hV : Fintype.card V = 2 * m) (x : E → ℝ) (hx : x ∈ PolyP G)
    (hPM : (PMs G).Nonempty) :
    (Fx G x) - (2 - 2 / (m : ℝ)) * (Bx G x) ≤ Hent G x ∧ Hent G x ≤ Fx G x := by
  sorry

/-- Corollary cons:legacy-defect (nonlinear part): `F - H ≤ min{F, 3m} ≤ 8m(1 - e^{-F/m})`. -/
theorem reading_entropy_nonlinear (G : MG V E) (m : ℕ) (hm : 1 ≤ m)
    (hV : Fintype.card V = 2 * m) (x : E → ℝ) (hx : x ∈ PolyP G) :
    (Fx G x - Hent G x ≤ min (Fx G x) (3 * (m : ℝ))) ∧
      (min (Fx G x) (3 * (m : ℝ)) ≤ 8 * (m : ℝ) * (1 - Real.exp (-(Fx G x) / (m : ℝ)))) := by
  sorry

/-! ## Deterministic counting (thm:main of the entropy paper)

Input: `n` vertices and nonnegative integer multiplicities `k e` on unordered pairs
(`Sym2 (Fin n)`); diagonal entries are ignored, and omitted pairs have multiplicity zero.
`PairsOn S`: sets `M` of non-diagonal pairs inside `S` covering each `v ∈ S` exactly once.
`NTab n k = Σ_M Π_{e∈M} k e` over pairings of `Fin n`.
The input encoding is a parameter `encI`, which covers both the full multiplicity table and the
compact list of positive records (the two are different instances of `encI`, and the theorem holds
for each fixed binary encoding of this data). -/

noncomputable def PairsOn (n : ℕ) (S : Finset (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  Finset.univ.filter (fun M => (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S) ∧
    ∀ v ∈ S, ∃! e, e ∈ M ∧ v ∈ e)

noncomputable def NTab (n : ℕ) (k : Sym2 (Fin n) → ℕ) : ℕ :=
  ∑ M ∈ PairsOn n Finset.univ, ∏ e ∈ M, k e

/-- Output `A` and binary output encoding `encN`. Time and output length bounded by `p` at the
input length. `A = 0` exactly when `N(G) = 0` is a clause. -/
theorem reading_count_deterministic
    (encI : (n : ℕ) → (Sym2 (Fin n) → ℕ) → List Bool) (encN : ℕ → List Bool) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ), ∃ Aout : ℕ,
        ((NTab n k : ℝ) / (512 : ℝ) ^ n ≤ (Aout : ℝ)) ∧ (Aout : ℝ) ≤ (NTab n k : ℝ) ∧
        (Aout = 0 ↔ NTab n k = 0) ∧
        (encN Aout).length ≤ p.eval (encI n k).length ∧
        Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encI n k))
          (some (List.map A.outputAlphabet.invFun (encN Aout))) (p.eval (encI n k).length)) := by
  sorry

/-- Singleton loops: `NLoop` sums over the set `L` of vertices covered by a loop (weight `Π ℓ_i`)
and pairs covering the rest. -/
noncomputable def NLoop (n : ℕ) (ℓ : Fin n → ℕ) (k : Sym2 (Fin n) → ℕ) : ℕ :=
  ∑ L ∈ (Finset.univ : Finset (Finset (Fin n))),
    (∏ i ∈ L, ℓ i) * (∑ M ∈ PairsOn n (Finset.univ \ L), ∏ e ∈ M, k e)

/-- Proposition c:prop-loops: a nonnegative rational `A_loop` with `N_loop/2^{18n} ≤ A ≤ N_loop`,
zero exactly when `N_loop = 0`, polynomial time and output length. -/
theorem reading_loops (encI : (n : ℕ) → (Fin n → ℕ) → (Sym2 (Fin n) → ℕ) → List Bool)
    (encQ : ℚ → List Bool) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ),
      ∀ (n : ℕ) (ℓ : Fin n → ℕ) (k : Sym2 (Fin n) → ℕ), ∃ Aq : ℚ,
        ((NLoop n ℓ k : ℚ) / (2 : ℚ) ^ (18 * n) ≤ Aq) ∧ (Aq : ℚ) ≤ (NLoop n ℓ k : ℚ) ∧
        (0 ≤ Aq) ∧ (Aq = 0 ↔ NLoop n ℓ k = 0) ∧
        (encQ Aq).length ≤ p.eval (encI n ℓ k).length ∧
        Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encI n ℓ k))
          (some (List.map A.outputAlphabet.invFun (encQ Aq))) (p.eval (encI n ℓ k).length)) := by
  sorry

/-! ## Triangle expansion (Lemma ex:lem-expansion-face)

Faces: `IsExtreme ℝ P Q` (Mathlib's extreme subset) is the face notion used; a face of a polytope is
an extreme subset that is also the preimage of a supporting face, and for polytopes these agree
with exposed faces. We use `IsExtreme` as the text's face. The minimal face at `x` is the
intersection of all faces containing `x` (`sInf` in `Set (E → ℝ)`, a complete lattice); it is
a face because extreme subsets are closed under intersection, so it exists as the smallest one.

Setup: `G` (vertex `v` of degree three with incident labelled edges `e i = v u_i`, `u_i` not
necessarily distinct; `e` injective and the only edges at `v`). `G'` has the triangle vertices
`t i`, old vertices mapped by `κ`, old edges kept under `ι`, and `f i` opposite `t i`.
`Q_T = {y ∈ P(G') | y(δ(T)) = 1}` with `δ(T)` the edges with exactly one endpoint in `T`. -/

noncomputable def minFace {X : Type} [AddCommGroup X] [Module ℝ X] (P : Set X) (x : X) : Set X :=
  sInf {Q : Set X | IsExtreme ℝ P Q ∧ x ∈ Q}

noncomputable def cutSet {W E' : Type} [Fintype W] [Fintype E'] (G' : MG W E') (T : Finset W) :
    Finset E' :=
  Finset.univ.filter (fun g => (∃ a ∈ G'.ends g, a ∈ T) ∧ ∃ b ∈ G'.ends g, b ∉ T)

noncomputable def QT {W E' : Type} [Fintype W] [Fintype E'] (G' : MG W E') (T : Finset W) :
    Set (E' → ℝ) :=
  {y | y ∈ PolyP G' ∧ (∑ g ∈ cutSet G' T, y g) = 1}

theorem reading_expansion {W E' : Type} [Fintype W] [Fintype E']
    (G : MG V E) (G' : MG W E') (v : V) (u : Fin 3 → V) (e : Fin 3 → E) (f : Fin 3 → E')
    (ι : E → E') (t : Fin 3 → W) (κ : V → W)
    (he : Function.Injective e) (hι : Function.Injective ι) (hf : Function.Injective f)
    (ht : Function.Injective t) (hκ : Function.Injective κ)
    (hends : ∀ i, G.ends (e i) = s(v, u i))
    (hdeg : ∀ g : E, v ∈ G.ends g → ∃ i, g = e i)
    (hcover : ∀ g : E', (∃ g0, g = ι g0) ∨ ∃ i, g = f i)
    (hG'e : ∀ i, G'.ends (ι (e i)) = s(t i, κ (u i)))
    (hG'old : ∀ g : E, (∀ i, g ≠ e i) → G'.ends (ι g) = Sym2.map κ (G.ends g))
    (hG'f : ∀ i, G'.ends (f i) = s(t (i + 1), t (i + 2))) :
    IsExtreme ℝ (PolyP G') (QT G' (Finset.univ.image t)) ∧
    (∃ L : (E → ℝ) →ᵃ[ℝ] (E' → ℝ),
      (∀ x e0, L x (ι e0) = x e0) ∧ (∀ x i, L x (f i) = x (e i)) ∧ Function.Injective L ∧
      ⇑L '' PolyP G = QT G' (Finset.univ.image t) ∧
      (∀ x ∈ PolyP G, (∀ e0, x e0 = 1 / 3) → ∀ g : E', L x g = 1 / 3) ∧
      (∀ x ∈ PolyP G, ⇑L '' minFace (PolyP G) x = minFace (PolyP G') (L x))) := by
  sorry

/-
Ambiguities and choices (matchings, reader C).
1. Graphs for the FPRAS: `SimpleGraph (Fin n)`; a perfect matching is a `Finset (Sym2 (Fin n))`
   of edges of G covering each vertex exactly once. Z(G) is `Set.ncard` of the finite set of such
   matchings. The input encoding is a parameter `encIn n G ε δ`; ε and δ are rationals with
   0 < ε < 1 and 0 < δ < 1/2 (encoded by `encIn`).
2. Randomized model: deterministic machine on `x ++ coins`, coin length `q(measure)` with
   `measure = |x| + ⌈1/ε⌉ + bitlen⌈1/δ⌉` (the three quantities summed, a polynomial in the sum bounds
   the time in each of them). The time bound `p(measure)` holds on every execution. "Always" is for
   every coin string. The output is a rational `Zh` encoded by `encQ`.
3. Probability: fraction of coin strings with the event. Zero clause: every execution with Z = 0
   outputs 0.
4. Entropy: loopless multigraph as `MG V E`: edges labelled by `E`, each with `ends e : Sym2 V`
   non-diagonal (two distinct endpoints). Parallel edges have distinct labels. A perfect matching is
   a `Finset E` covering each vertex exactly once; `PMs G` is the finite family.
5. `P(G)` is the convex hull of the indicator vectors in `E → ℝ`. Laws are functions on `Finset E`
   that vanish off `PMs G`, sum to one, and are nonnegative.
6. `Ent p = Σ negMulLog (p M)`. `Real.negMulLog 0 = 0` because `Real.log 0 = 0`, which is the
   convention `0 log 0 = 0`.
7. `H(x)` is `sSup` of entropies of laws with mean `x`. For `x ∈ P(G)` the set is nonempty (a law
   from the convex-hull representation) and bounded above by `log N(G)`. So `sSup` is the text's
   maximum; attainment is not separately stated.
8. `F(x) = Σ negMulLog(x_e)` and `B(x) = Σ negMulLog(1 - x_e)`, the text's sums with natural logs.
   `Fx` and `Bx` depend on `E` only, so the unused `G` argument is only a warning.
9. `m` is the natural number with `|V| = 2m`, and real division by m. The statements assume
   `1 ≤ m` (2m ≥ 2) and a perfect matching (`hPM`, which the polytope membership also forces).
10. Nonlinear corollary: `F - H ≤ min{F, 3m}` and `min{F, 3m} ≤ 8m(1 - e^{-F/m})`; the outer bound
    `F - H ≤ 8m(1 - e^{-F/m})` follows from the two. The separable inequalities are not stated.
11. Deterministic counting: `NTab n k = Σ_M Π_{e∈M} k e` over pairings of `Fin n`, with diagonal
    entries of `k` ignored (`PairsOn` excludes diagonal pairs). Input encoding: a parameter
    `encI n k`, so the full multiplicity table and the compact list of positive records are two
    instances of the same parameter. The theorem holds for each fixed encoding, and run time and
    output length are measured in the encoded input length.
12. Output `Aout : ℕ` with `N/512^n ≤ A ≤ N` in reals, and the clause `A = 0 ↔ N = 0`. The output
    encoding `encN` is binary and injective, so the machine output determines `A`.
13. Singleton loops: `NLoop` is the sum over vertex sets L of loop-covered vertices, with weight
    `Π_{i∈L} ℓ_i` and the pairs covering the complement; this is `Σ_j N_j`. The output is a
    rational `Aq` with `0 ≤ Aq`, bounds `NLoop/2^{18n} ≤ Aq ≤ NLoop`, and `Aq = 0 ↔ NLoop = 0`.
14. Expansion lemma: `G` has the degree-three vertex `v` with edges `e i`, `ends (e i) = s(v, u i)`
    (the `u i` need not be distinct), and `hdeg` says these are all edges at `v`. `G'` gets new
    triangle vertices `t i`, old vertices via `κ`, old edges via the injection `ι`, and `f i`
    opposite `t i` (ends `s(t (i+1), t (i+2))`). Labels are the coordinates of `E' → ℝ`.
15. Face: Mathlib's `IsExtreme ℝ` is the face notion. The minimal face at `x` is `sInf` of the faces
    containing x (a complete lattice in `Set (E → ℝ)`). That the result is itself a face (closure of
    extreme subsets under intersection) is not proved here; the statement only uses `sInf`, which
    always exists in a complete lattice.
16. The affine isomorphism: an `AffineMap` `L` with the coordinate rules, injective, with image
    `Q_T` exactly. The uniform-1/3 statement says every coordinate of `L x` is 1/3 when every
    coordinate of x is 1/3, and the minimal-face statement is the image of minimal faces.
17. `δ(T)` is `cutSet`: edges with an endpoint in T and an endpoint outside T.
-/

end ReaderC
