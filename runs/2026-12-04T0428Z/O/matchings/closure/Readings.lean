import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)


/-!
# Blind reading A of O154: approximate counting and entropy of perfect matchings

Two papers. The first gives a fully polynomial randomized approximation scheme for the number
of perfect matchings of a simple graph. The second bounds the maximum entropy of a law of
perfect matchings with prescribed mean in a loopless multigraph, gives a deterministic
approximate counter with binary multiplicities (also with singleton loops), and a lemma on
triangle expansions and faces of the perfect matching polytope.

Algorithms are `Turing.FinTM2` machines whose input and output stack alphabets are identified
with `Bool` (deterministic) or `Option Bool` (randomized: instance, a separator, coin bits),
and whose every stack alphabet is finite. All choices are explained in the comment block
after the code.
-/

namespace ReaderA

open Classical

noncomputable section

/-! ## Computation model -/

/-- A Turing machine (Mathlib's bundled multi-stack `FinTM2`) whose input-stack alphabet is
identified with `Γi` and whose output-stack alphabet is identified with `Γo`, and every one of
whose stack alphabets is finite. -/
structure Machine (Γi Γo : Type) where
  tm : Turing.FinTM2
  alphabetsFinite : ∀ k, Finite (tm.Γ k)
  inAlph : tm.Γ tm.k₀ ≃ Γi
  outAlph : tm.Γ tm.k₁ ≃ Γo

/-- `M` started on input `x` halts with output `y` (and all other stacks empty) after at most
`t` steps. -/
def Machine.OutputsWithin {Γi Γo : Type} (M : Machine Γi Γo) (x : List Γi) (y : List Γo)
    (t : ℕ) : Prop :=
  Nonempty (Turing.TM2OutputsInTime M.tm (x.map M.inAlph.symm) (some (y.map M.outAlph.symm)) t)

/-- Input of a randomized machine: the instance bits, a separator, then the coin bits. -/
def coinInput (x r : List Bool) : List (Option Bool) :=
  x.map some ++ none :: r.map some

/-- Probability of an event under `q` fair coin bits: the fraction of coin strings. -/
def coinProb (q : ℕ) (E : (Fin q → Bool) → Prop) : ℝ :=
  ((Finset.univ.filter E).card : ℝ) / (2 : ℝ) ^ q

/-! ## Binary encodings over `Bool` -/

/-- Self-delimiting copy of a bit string: every bit `b` becomes `true, b`, then `false`. -/
def selfDelim (l : List Bool) : List Bool :=
  l.flatMap (fun b => [true, b]) ++ [false]

/-- A natural number in binary (`Nat.bits`, least significant bit first), self-delimiting. -/
def encNat (n : ℕ) : List Bool := selfDelim (Nat.bits n)

/-- An integer: sign bit, then its absolute value in binary. -/
def encInt (z : ℤ) : List Bool := decide (z < 0) :: encNat z.natAbs

/-- A rational in lowest terms: numerator, then denominator, both in binary. -/
def encRat (q : ℚ) : List Bool := encInt q.num ++ encNat q.den

/-- A list of encoded items: each item preceded by `true`, the list closed by `false`. -/
def encList {α : Type} (f : α → List Bool) (l : List α) : List Bool :=
  (l.flatMap fun a => true :: f a) ++ [false]

/-! ## FPRAS paper -/

/-- A perfect matching of a simple graph on `Fin n`, as a set of edges. -/
def IsPerfectMatchingSet {n : ℕ} (G : SimpleGraph (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, e ∈ G.edgeSet) ∧ ∀ v : Fin n, (M.filter (fun e => v ∈ e)).card = 1

/-- `Z(G)`, the number of perfect matchings (edge sets). -/
def Zcount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (Finset.univ.filter (IsPerfectMatchingSet G)).card

/-- Graph encoding: `n` in binary, then the `n × n` adjacency matrix row by row. -/
def graphEnc {n : ℕ} (G : SimpleGraph (Fin n)) : List Bool :=
  encNat n ++ (List.ofFn fun i : Fin n => List.ofFn fun j : Fin n => decide (G.Adj i j)).flatten

/-- FPRAS input: the graph, then `ε` and `δ` as rationals in binary. -/
def fprasInput {n : ℕ} (G : SimpleGraph (Fin n)) (ε δ : ℚ) : List Bool :=
  graphEnc G ++ encRat ε ++ encRat δ

/-- Theorem thm:main of the FPRAS paper. One machine, one coin-count function and one time
bound `c·(L + ε⁻¹ + log δ⁻¹ + 1)^e` (`L` the input length), for all graphs. -/
theorem reading_fpras_main :
    ∃ M : Machine (Option Bool) Bool, ∃ ρ : List Bool → ℕ, ∃ c e : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ε δ : ℚ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
        ∃ out : (Fin (ρ (fprasInput G ε δ)) → Bool) → ℚ, ∃ t : ℕ,
          (t : ℝ) ≤ c * (((fprasInput G ε δ).length : ℝ) + (ε : ℝ)⁻¹ +
            Real.log ((δ : ℝ)⁻¹) + 1) ^ e ∧
          ρ (fprasInput G ε δ) ≤ t ∧
          (∀ r, 0 ≤ out r ∧ (Zcount G = 0 → out r = 0) ∧
            M.OutputsWithin (coinInput (fprasInput G ε δ) (List.ofFn r)) (encRat (out r)) t) ∧
          1 - (δ : ℝ) ≤ coinProb (ρ (fprasInput G ε δ)) (fun r =>
            (1 - ε) * (Zcount G : ℚ) ≤ out r ∧ out r ≤ (1 + ε) * (Zcount G : ℚ)) := sorry

/-! ## Entropy paper: loopless multigraphs, polytope, entropy -/

section Multigraph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A multigraph is given by labelled edges `E` with endpoint pairs `ends e : Sym2 V`
(parallel edges = distinct labels with equal ends); loopless: no edge has equal endpoints. -/
def Loopless (ends : E → Sym2 V) : Prop := ∀ e, ¬ (ends e).IsDiag

/-- A perfect matching: a set of edges covering every vertex exactly once. -/
def IsPM (ends : E → Sym2 V) (M : Finset E) : Prop :=
  ∀ v : V, (M.filter (fun e => v ∈ ends e)).card = 1

/-- `𝓜(G)`. -/
def PMs (ends : E → Sym2 V) : Finset (Finset E) := Finset.univ.filter (IsPM ends)

/-- `N(G) = |𝓜(G)|`. -/
def Ncount (ends : E → Sym2 V) : ℕ := (PMs ends).card

/-- The indicator vector `1_M ∈ ℝ^E`. -/
def indVec (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

/-- `P(G) = conv {1_M : M ∈ 𝓜(G)}`. -/
def PMPolytope (ends : E → Sym2 V) : Set (E → ℝ) :=
  convexHull ℝ (indVec '' {M | IsPM ends M})

/-- A probability law on `𝓜(G)` (a function on edge sets vanishing off `𝓜(G)`). -/
def IsLaw (ends : E → Sym2 V) (p : Finset E → ℝ) : Prop :=
  (∀ M, 0 ≤ p M) ∧ (∀ M, M ∉ PMs ends → p M = 0) ∧ ∑ M ∈ PMs ends, p M = 1

/-- The mean `Σ_M p_M 1_M`. -/
def lawMean (ends : E → Sym2 V) (p : Finset E → ℝ) : E → ℝ :=
  ∑ M ∈ PMs ends, p M • indVec M

/-- `Ent(p) = -Σ_M p_M log p_M` with `0 log 0 = 0` (`Real.negMulLog`). -/
def Ent (ends : E → Sym2 V) (p : Finset E → ℝ) : ℝ :=
  ∑ M ∈ PMs ends, Real.negMulLog (p M)

/-- Entropies of laws with mean `x`. -/
def lawEntropies (ends : E → Sym2 V) (x : E → ℝ) : Set ℝ :=
  {h | ∃ p, IsLaw ends p ∧ lawMean ends p = x ∧ Ent ends p = h}

/-- `H(x)`, the supremum (a maximum, see `reading_H_attained`) of `lawEntropies`; used only at
`x ∈ P(G)`, where the set is nonempty and bounded above. -/
def Hent (ends : E → Sym2 V) (x : E → ℝ) : ℝ := sSup (lawEntropies ends x)

/-- `F(x) = -Σ_e x_e log x_e`. -/
def Fent (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (x e)

/-- `B(x) = -Σ_e (1 - x_e) log (1 - x_e)`. -/
def Bent (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (1 - x e)

/-- The sentence "the maximum in intro:H is attained": at every `x ∈ P(G)`, `H(x)` is the
greatest element of the set of entropies of laws with mean `x`. -/
theorem reading_H_attained (ends : E → Sym2 V) :
    ∀ x ∈ PMPolytope ends, IsGreatest (lawEntropies ends x) (Hent ends x) := sorry

/-- Theorem ent:main. -/
theorem reading_ent_main (ends : E → Sym2 V) (hl : Loopless ends) (m : ℕ) (hm : 1 ≤ m)
    (hV : Fintype.card V = 2 * m) (hN : 1 ≤ Ncount ends) :
    ∀ x ∈ PMPolytope ends,
      Fent x - (2 - 2 / (m : ℝ)) * Bent x ≤ Hent ends x ∧ Hent ends x ≤ Fent x := sorry

/-- Corollary cons:legacy-defect, display cons:legacy-nonlinear (both inequalities). -/
theorem reading_cons_nonlinear (ends : E → Sym2 V) (hl : Loopless ends) (m : ℕ) (hm : 0 < m)
    (hV : Fintype.card V = 2 * m) :
    ∀ x ∈ PMPolytope ends,
      Fent x - Hent ends x ≤ min (Fent x) (3 * (m : ℝ)) ∧
      min (Fent x) (3 * (m : ℝ)) ≤ 8 * (m : ℝ) * (1 - Real.exp (-(Fent x) / (m : ℝ))) := sorry

/-! ### Triangle expansion -/

/-- Vertices of `G` other than `v` are kept; `v` is sent to `t₀` (only used for edges that do
not contain `v`, so this value is never used). -/
def embedV (v : V) (w : V) : {w : V // w ≠ v} ⊕ Fin 3 :=
  if h : w = v then Sum.inr 0 else Sum.inl ⟨w, h⟩

/-- The expanded graph `G'`: vertices `(V \ {v}) ⊕ {t₀, t₁, t₂}`, edges `E ⊕ {f₀, f₁, f₂}`.
The edge `e_i` is reattached to `t_i u_i`, other old edges keep their ends, and `f_i` is the
triangle edge `t_{i+1} t_{i+2}` opposite `t_i`. -/
def expandEnds (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V) :
    E ⊕ Fin 3 → Sym2 ({w : V // w ≠ v} ⊕ Fin 3)
  | Sum.inl g =>
      if g = e 0 then s(Sum.inr 0, embedV v (u 0))
      else if g = e 1 then s(Sum.inr 1, embedV v (u 1))
      else if g = e 2 then s(Sum.inr 2, embedV v (u 2))
      else (ends g).map (embedV v)
  | Sum.inr i => s(Sum.inr (i + 1), Sum.inr (i + 2))

/-- `δ(T)`: edges with exactly one endpoint in `T`. -/
def cutEdges {V' E' : Type} [Fintype E'] (ends' : E' → Sym2 V') (T : Set V') : Finset E' :=
  Finset.univ.filter (fun g => ∃ a b, ends' g = s(a, b) ∧ a ∈ T ∧ b ∉ T)

/-- `Q_T = {y ∈ P(G') : y(δ(T)) = 1}` with `T = {t₀, t₁, t₂}`. -/
def QT (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V) :
    Set (E ⊕ Fin 3 → ℝ) :=
  {y | y ∈ PMPolytope (expandEnds ends v e u) ∧
    ∑ g ∈ cutEdges (expandEnds ends v e u) (Set.range Sum.inr), y g = 1}

/-- The map `x ↦ x'`: old coordinates kept, `x'_{f_i} = x_{e_i}`. It is linear, viewed as an
affine map. -/
def expandMap (e : Fin 3 → E) : (E → ℝ) →ᵃ[ℝ] (E ⊕ Fin 3 → ℝ) :=
  (LinearMap.funLeft ℝ ℝ (Sum.elim id e)).toAffineMap

/-- The minimal face at `x`: the intersection of all extreme subsets (faces) of `P`
containing `x`; it is itself extreme (`isExtreme_sInter`), hence the smallest one. -/
def minFace {ι : Type} (P : Set (ι → ℝ)) (x : ι → ℝ) : Set (ι → ℝ) :=
  ⋂₀ {Q | IsExtreme ℝ P Q ∧ x ∈ Q}

/-- Hypotheses of Lemma ex:lem-expansion-face: `G` loopless with a perfect matching; `v` has
degree three, its incident edges being the three distinct labelled edges `e_i = v u_i`. -/
structure ExpansionData (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V) : Prop where
  loopless : Loopless ends
  hasPM : (PMs ends).Nonempty
  e_inj : Function.Injective e
  e_ends : ∀ i, ends (e i) = s(v, u i)
  deg_three : ∀ g, v ∈ ends g → ∃ i, g = e i

/-- Lemma ex:lem-expansion-face: `Q_T` is a face (exposed face) of `P(G')`. -/
theorem reading_expansion_face (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V)
    (h : ExpansionData ends v e u) :
    IsExposed ℝ (PMPolytope (expandEnds ends v e u)) (QT ends v e u) := sorry

/-- Lemma ex:lem-expansion-face: `x ↦ x'` is an affine isomorphism of `P(G)` onto `Q_T`
(affine, injective, image exactly `Q_T`). -/
theorem reading_expansion_iso (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V)
    (h : ExpansionData ends v e u) :
    Function.Injective (expandMap e) ∧
      expandMap e '' PMPolytope ends = QT ends v e u := sorry

/-- Lemma ex:lem-expansion-face: uniform `1/3` is carried to uniform `1/3`. -/
theorem reading_expansion_third (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V)
    (h : ExpansionData ends v e u) :
    ∀ x ∈ PMPolytope ends, (∀ g, x g = 1 / 3) → ∀ g', expandMap e x g' = 1 / 3 := sorry

/-- Lemma ex:lem-expansion-face: the minimal face at `x` is mapped onto the minimal face
at `x'`. -/
theorem reading_expansion_minFace (ends : E → Sym2 V) (v : V) (e : Fin 3 → E) (u : Fin 3 → V)
    (h : ExpansionData ends v e u) :
    ∀ x ∈ PMPolytope ends,
      expandMap e '' minFace (PMPolytope ends) x =
        minFace (PMPolytope (expandEnds ends v e u)) (expandMap e x) := sorry

end Multigraph

/-! ## Entropy paper: deterministic counting with binary multiplicities -/

/-- A pairing of `Fin n`: unordered pairs of distinct vertices covering each vertex once. -/
def IsPairing (n : ℕ) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ v : Fin n, (M.filter (fun e => v ∈ e)).card = 1

/-- `N(G) = Σ_M Π_{{i,j} ∈ M} k_{ij}` over pairings `M` (values of `k` on the diagonal are
never used). -/
def pairCount (n : ℕ) (k : Sym2 (Fin n) → ℕ) : ℕ :=
  ∑ M ∈ Finset.univ.filter (IsPairing n), ∏ e ∈ M, k e

/-- Pairs `i < j` of `Fin n` in lexicographic order. -/
def upperPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i < j)).map fun j => (i, j)

/-- Full-table input: `n` in binary, then `k_{ij}` in binary for all `i < j`. -/
def tableEnc (n : ℕ) (k : Sym2 (Fin n) → ℕ) : List Bool :=
  encNat n ++ encList (fun ij : Fin n × Fin n => encNat (k s(ij.1, ij.2))) (upperPairs n)

/-- `R` lists the positive pair records `(i, j, k_{ij})`, `i < j`, each once, in any order. -/
def CompactPairs (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ)) : Prop :=
  R.Nodup ∧ ∀ r, r ∈ R ↔ ∃ i j : Fin n, i < j ∧ 0 < k s(i, j) ∧ r = (i.val, j.val, k s(i, j))

/-- Compact input: `n` in binary, then the list of records, each as three binary numbers. -/
def compactEnc (n : ℕ) (R : List (ℕ × ℕ × ℕ)) : List Bool :=
  encNat n ++ encList (fun r : ℕ × ℕ × ℕ => encNat r.1 ++ encNat r.2.1 ++ encNat r.2.2) R

/-- Theorem thm:main (deterministic approximate counting), full multiplicity table. -/
theorem reading_count_table :
    ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
      ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ), ∃ A : ℕ,
        M.OutputsWithin (tableEnc n k) (encNat A) (p.eval (tableEnc n k).length) ∧
        (encNat A).length ≤ p.eval (tableEnc n k).length ∧
        (pairCount n k : ℝ) / 512 ^ n ≤ A ∧ (A : ℝ) ≤ pairCount n k ∧
        (A = 0 ↔ pairCount n k = 0) := sorry

/-- Theorem thm:main (deterministic approximate counting), compact input. -/
theorem reading_count_compact :
    ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
      ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ) (R : List (ℕ × ℕ × ℕ)), CompactPairs n k R →
        ∃ A : ℕ,
          M.OutputsWithin (compactEnc n R) (encNat A) (p.eval (compactEnc n R).length) ∧
          (encNat A).length ≤ p.eval (compactEnc n R).length ∧
          (pairCount n k : ℝ) / 512 ^ n ≤ A ∧ (A : ℝ) ≤ pairCount n k ∧
          (A = 0 ↔ pairCount n k = 0) := sorry

/-! ## Entropy paper: singleton loops -/

/-- A set of pairs of distinct vertices covering each vertex at most once. -/
def IsPartialPairing (n : ℕ) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ v : Fin n, (M.filter (fun e => v ∈ e)).card ≤ 1

/-- `N_loop = Σ_j N_j`: each vertex not covered by the pairs `M` is covered by one of its
`ℓ_v` distinguished loops. -/
def loopCount (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) : ℕ :=
  ∑ M ∈ Finset.univ.filter (IsPartialPairing n),
    (∏ e ∈ M, k e) * ∏ v ∈ Finset.univ.filter (fun v => ∀ e ∈ M, v ∉ e), ℓ v

/-- Full-table input with loops: the pair table, then `ℓ_0, …, ℓ_{n-1}` in binary. -/
def loopTableEnc (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) : List Bool :=
  tableEnc n k ++ encList encNat (List.ofFn ℓ)

/-- `L` lists the positive loop records `(i, ℓ_i)`, each once, in any order. -/
def CompactLoops (n : ℕ) (ℓ : Fin n → ℕ) (L : List (ℕ × ℕ)) : Prop :=
  L.Nodup ∧ ∀ r, r ∈ L ↔ ∃ i : Fin n, 0 < ℓ i ∧ r = (i.val, ℓ i)

/-- Compact input with loops: `n` in binary, the pair records, then the loop records. -/
def loopCompactEnc (n : ℕ) (R : List (ℕ × ℕ × ℕ)) (L : List (ℕ × ℕ)) : List Bool :=
  compactEnc n R ++ encList (fun r : ℕ × ℕ => encNat r.1 ++ encNat r.2) L

/-- Proposition c:prop-loops, full table input (`n` odd allowed). -/
theorem reading_loops_table :
    ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
      ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ), ∃ A : ℚ,
        M.OutputsWithin (loopTableEnc n k ℓ) (encRat A) (p.eval (loopTableEnc n k ℓ).length) ∧
        (encRat A).length ≤ p.eval (loopTableEnc n k ℓ).length ∧
        0 ≤ A ∧ (loopCount n k ℓ : ℚ) / 2 ^ (18 * n) ≤ A ∧ A ≤ loopCount n k ℓ ∧
        (A = 0 ↔ loopCount n k ℓ = 0) := sorry

/-- Proposition c:prop-loops, compact input (`n` odd allowed). -/
theorem reading_loops_compact :
    ∃ M : Machine Bool Bool, ∃ p : Polynomial ℕ,
      ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ) (ℓ : Fin n → ℕ) (R : List (ℕ × ℕ × ℕ))
        (L : List (ℕ × ℕ)), CompactPairs n k R → CompactLoops n ℓ L →
        ∃ A : ℚ,
          M.OutputsWithin (loopCompactEnc n R L) (encRat A)
            (p.eval (loopCompactEnc n R L).length) ∧
          (encRat A).length ≤ p.eval (loopCompactEnc n R L).length ∧
          0 ≤ A ∧ (loopCount n k ℓ : ℚ) / 2 ^ (18 * n) ≤ A ∧ A ≤ loopCount n k ℓ ∧
          (A = 0 ↔ loopCount n k ℓ = 0) := sorry

end

end ReaderA

/-
Ambiguities and choices (reader A).

Computation model.
* An algorithm is a `Turing.FinTM2` whose input-stack alphabet is identified with `Bool`
  (deterministic) or `Option Bool` (randomized) and output-stack alphabet with `Bool`. I
  require EVERY stack alphabet to be finite (`alphabetsFinite`); Mathlib's `FinTM2` asks this
  only of the input stack. An algorithm in the text has a finite alphabet; with finitely many
  states only finitely many symbols can be pushed anyway, so nothing is lost.
* "Outputs y within t steps" is `Nonempty (Turing.TM2OutputsInTime ...)`: halting with exactly
  the encoding of `y` on the output stack after at most `t` steps. "Uniform": the machine is
  quantified before `n` and the graph.
* Encodings: naturals by `Nat.bits` made self-delimiting (linear in the bit length), integers
  sign plus magnitude, rationals numerator and denominator in lowest terms, lists
  self-delimited. Lengths are within constant factors of standard binary encodings.
* Randomized model (FPRAS): a deterministic machine reads instance bits, the separator `none`,
  and `ρ(x)` fair coin bits, `ρ` a fixed function of the input chosen with the machine and
  bounded by the time bound `t`. Probability = fraction of coin strings. The output as a
  function of the coins is `out`; "Ẑ ≥ 0", "Ẑ = 0 with certainty when Z = 0" and the time
  bound `t` hold for EVERY coin string (worst case on every execution).
* Polynomial in three quantities: `t ≤ c·(L + ε⁻¹ + log δ⁻¹ + 1)^e` with `c, e ∈ ℕ` chosen
  with the machine, `L` the input length (graph, `ε`, `δ`), real `ε⁻¹ > 1` and
  `Real.log δ⁻¹ > log 2 > 0` (since `δ < 1/2`), so no junk; any polynomial with nonnegative
  coefficients in the three quantities is dominated by such a bound and conversely.
  `ε`, `δ` are rationals in binary at the end of the input. Deterministic algorithms use
  `p : Polynomial ℕ` at the input length (Mathlib's `TM2ComputableInPolyTime` convention).

FPRAS paper.
* Graph: `SimpleGraph (Fin n)`, encoded as `n` in binary then the `n × n` adjacency matrix
  (so the length is at least `n²`; `n` is not exponentially compressed). `Z(G)` counts edge
  sets `M ⊆ E` covering every vertex exactly once.
* Probability event `(1-ε)Z ≤ Ẑ ≤ (1+ε)Z` in ℚ; probability `≥ 1 - δ`.

Entropy paper.
* Multigraph: vertex type `V`, edge label type `E` (finite, decidable equality), `ends : E →
  Sym2 V`; parallel edges are distinct labels with equal ends; loopless = no `ends e` on the
  diagonal (two distinct endpoints). Perfect matching: `M : Finset E` with exactly one edge of
  `M` at each vertex. `𝓜(G)` = `PMs`, `N(G)` = its cardinality.
* `P(G)` = Mathlib `convexHull ℝ` of the indicator vectors in `E → ℝ` (empty when there is no
  perfect matching; the singleton `{0}` for empty `V` and `E`).
* Laws: `p : Finset E → ℝ`, nonnegative, zero off `𝓜(G)`, summing to one on `𝓜(G)`. `Ent`
  uses `Real.negMulLog x = -x·log x`; `Real.log 0 = 0` gives `negMulLog 0 = 0`, the convention
  `0 log 0 = 0`. Likewise `F`, `B` use `negMulLog`; for `x ∈ P(G)` all coordinates lie in
  `[0,1]`, so the arguments are in `[0,1]` and no other junk arises.
* `H(x)` = `sSup` of the entropies of laws with mean `x`. For `x ∈ P(G)` the set is nonempty
  (a point of a convex hull of finitely many points is a convex combination of them, i.e. a
  law with that mean) and bounded above (each term `negMulLog ≤ 1/e`, finitely many terms),
  so `sSup` is the supremum; the text's claim that it is a maximum is stated separately as
  `reading_H_attained` (`IsGreatest`). All theorems use `H` only at `x ∈ P(G)`.
* ent:main: `|V| = 2m`, `m ≥ 1` natural, `N(G) ≥ 1`, every `x ∈ P(G)`, coefficient
  `2 - 2/m` as a real division with `m ≥ 1`.
* cons:legacy-nonlinear: `|V| = 2m`, `m > 0`; I state BOTH inequalities of the display
  (`F - H ≤ min{F, 3m}` and `min{F, 3m} ≤ 8m(1 - e^{-F/m})`). The corollary's other displays
  (legacy-separable, legacy-bin-gap) were not requested. The corollary is read for loopless
  multigraphs as everywhere in the paper; no perfect matching is assumed (then `P(G)` is empty
  and the claim vacuous).
* thm:main (counting): input `n` and `k_{ij}` for unordered pairs of distinct vertices
  (`k : Sym2 (Fin n) → ℕ`, diagonal values unused), `N(G) = Σ_{pairings} Π k_{ij}`. Output a
  natural number `A` in binary. Both bounds `N/512^n ≤ A ≤ N` (real division by a positive
  number), running time and output length `≤ p(L)`. "A = 0 exactly when N = 0" is included as
  a clause (it also follows from the bounds since `A` is an integer). The two input formats
  are separate theorems, each with its own machine: (1) full table, `n` in binary then all
  `k_{ij}`, `i < j`, in lexicographic order; (2) compact, `n` in binary and a duplicate-free
  list, in arbitrary order, of exactly the records `(i, j, k_{ij})` with `i < j` and
  `k_{ij} > 0`. In (2) `n` may be exponential in the input length. "One uniform algorithm"
  for both would follow by dispatching on a format flag; I did not merge them.
* c:prop-loops: loop multiplicities `ℓ : Fin n → ℕ`; `N_loop = Σ_j N_j` written as the sum
  over sets `M` of pairs of distinct vertices meeting every vertex at most once of
  `Π_{M} k · Π_{uncovered v} ℓ_v` (choose an ordinary pair or one of the `ℓ_v` loops at each
  vertex; summing over `j` = number of loops). Output a nonnegative rational `A_loop` in
  binary, `N_loop/2^(18n) ≤ A_loop ≤ N_loop`, zero exactly when `N_loop = 0`, polynomial time
  and output length; full-table and compact versions as separate theorems; `n` odd allowed.
* ex:lem-expansion-face: `v` with exactly three incident edges `e_0, e_1, e_2` (distinct
  labels, `ends e_i = s(v, u_i)`, every edge containing `v` is one of them); the `u_i` need
  not be distinct (parallel edges at `v` allowed); `u_i ≠ v` by looplessness. `G'` is built
  concretely: vertices `(V \ {v}) ⊕ Fin 3`, edges `E ⊕ Fin 3`, `e_i` reattached to `t_i u_i`,
  old labels kept, `f_i` = edge `t_{i+1} t_{i+2}` opposite `t_i`. `Q_T` uses the general cut
  `δ(T)` (edges with exactly one endpoint in `T`).
  - "face": Mathlib's `IsExposed ℝ (P G') Q_T` (intersection of `P(G')` with a supporting
    hyperplane, the standard definition of a face of a polytope; it implies `IsExtreme`).
  - "affinely isomorphic, old edge keeps its coordinate, y_{f_i} = y_{e_i}": the specific map
    `x ↦ x ∘ Sum.elim id e` as an affine map (`expandMap`), injective, with image of `P(G)`
    exactly `Q_T`.
  - uniform `1/3` maps to uniform `1/3` (stated for `x ∈ P(G)`).
  - minimal face: `minFace P x` = intersection of all extreme subsets of `P` containing `x`;
    this always exists as a set and is itself extreme (`isExtreme_sInter`, the family contains
    `P` when `x ∈ P`), so it is the smallest face containing `x`; for a polytope the extreme
    subsets containing a point are exactly the nonempty faces containing it. Claim:
    `expandMap '' minFace (P G) x = minFace (P G') x'` for `x ∈ P(G)`.
* Not stated (per brief): the introduction's consequences, history, the face-dimension bound,
  the `k`-edge-disjoint matching count.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)


open Turing Classical

noncomputable section

namespace ReaderB

/-! ## Computation model (shared prelude)

Words are lists over a five-letter alphabet `Sym`: binary digits, a separator, and two coin symbols.
A `Machine` is a Mathlib `FinTM2` together with equivalences of its input and output stack alphabets
with `Sym`, and with every stack alphabet finite. `Machine.Outputs M w o t` says: started on input
stack `w`, the machine halts after at most `t` steps with output stack `o` and all other stacks empty.
-/

inductive Sym
  | b0 | b1 | sep | c0 | c1
  deriving DecidableEq

instance : Fintype Sym :=
  ⟨⟨{Sym.b0, Sym.b1, Sym.sep, Sym.c0, Sym.c1}, by decide⟩, by intro x; cases x <;> decide⟩

structure Machine where
  tm : FinTM2
  finStacks : ∀ k, Finite (tm.Γ k)
  ia : tm.Γ tm.k₀ ≃ Sym
  oa : tm.Γ tm.k₁ ≃ Sym

def Machine.Outputs (M : Machine) (w o : List Sym) (t : ℕ) : Prop :=
  Nonempty (TM2OutputsInTime M.tm (w.map M.ia.symm) (some (o.map M.oa.symm)) t)

/-- A natural number in binary (little-endian, no leading zeros; zero is the single digit `b0`). -/
def encN (n : ℕ) : List Sym :=
  if n = 0 then [Sym.b0] else (Nat.bits n).map (fun b => if b then Sym.b1 else Sym.b0)

/-- A nonnegative rational: reduced numerator, separator, denominator, separator. -/
def encQ (q : ℚ) : List Sym := encN q.num.natAbs ++ [Sym.sep] ++ encN q.den ++ [Sym.sep]

def bitsSym (w : List Bool) : List Sym := w.map (fun b => if b then Sym.b1 else Sym.b0)

def coinSym (c : List Bool) : List Sym := c.map (fun b => if b then Sym.c1 else Sym.c0)

/-- A subset of `Fin n` as its indicator word of length `n`. -/
def encSet {n : ℕ} (S : Finset (Fin n)) : List Sym :=
  (List.finRange n).map (fun i => if i ∈ S then Sym.b1 else Sym.b0)

/-! ## Complexity classes in the same model -/

def InP (L : Set (List Bool)) : Prop :=
  ∃ (M : Machine) (p : Polynomial ℕ), ∀ w : List Bool,
    (w ∈ L → M.Outputs (bitsSym w) [Sym.b1] (p.eval w.length)) ∧
    (w ∉ L → M.Outputs (bitsSym w) [Sym.b0] (p.eval w.length))

def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Machine) (p q : Polynomial ℕ),
    (∀ w c : List Bool, c.length ≤ p.eval w.length →
      (V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b1] (q.eval (w.length + c.length + 1)) ∨
       V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b0] (q.eval (w.length + c.length + 1)))) ∧
    ∀ w : List Bool, w ∈ L ↔ ∃ c : List Bool, c.length ≤ p.eval w.length ∧
      V.Outputs (bitsSym w ++ [Sym.sep] ++ bitsSym c) [Sym.b1] (q.eval (w.length + c.length + 1))

def PneNP : Prop := {L | InP L} ≠ {L | InNP L}


/-! ## Perfect matchings of simple graphs (FPRAS paper) -/

/-- Perfect matchings of `G` as edge sets (finsets of unordered pairs). -/
def matchings {n : ℕ} (G : SimpleGraph (Fin n)) : Finset (Finset (Sym2 (Fin n))) :=
  Finset.univ.filter (fun M => (∀ e ∈ M, e ∈ G.edgeSet) ∧
    ∀ v : Fin n, (M.filter (fun e => v ∈ e)).card = 1)

/-- `Z(G)`. -/
def Z {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ := (matchings G).card

/-- Edges `(i, j)` with `i < j`, in lexicographic order. -/
def edgeList {n : ℕ} (G : SimpleGraph (Fin n)) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).filterMap
    (fun j => if i < j ∧ G.Adj i j then some (i, j) else none))

def encPair (i j : ℕ) : List Sym := encN i ++ [Sym.sep] ++ encN j ++ [Sym.sep]

/-- Input of the FPRAS: `ε`, `δ` as binary rationals, `n` in binary, then the edge list. -/
def encFpras {n : ℕ} (G : SimpleGraph (Fin n)) (ε δ : ℚ) : List Sym :=
  encQ ε ++ encQ δ ++ encN n ++ [Sym.sep] ++
    (edgeList G).flatMap (fun e => encPair e.1 e.2)

theorem reading_fpras :
    ∃ (M : Machine) (P : MvPolynomial (Fin 3) ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (ε δ : ℚ), 0 < ε → ε < 1 → 0 < δ → δ < 1 / 2 →
        ∃ Zh : (Fin (MvPolynomial.eval ![(encFpras G ε δ).length, ⌈ε⁻¹⌉₊, Nat.clog 2 ⌈δ⁻¹⌉₊] P) → Bool) → ℚ,
          (∀ c, 0 ≤ Zh c ∧
            M.Outputs (encFpras G ε δ ++ coinSym (List.ofFn c)) (encQ (Zh c))
              (MvPolynomial.eval ![(encFpras G ε δ).length, ⌈ε⁻¹⌉₊, Nat.clog 2 ⌈δ⁻¹⌉₊] P)) ∧
          (1 - δ ≤ ((Finset.univ.filter (fun c => (1 - ε) * (Z G : ℚ) ≤ Zh c ∧
                Zh c ≤ (1 + ε) * (Z G : ℚ))).card : ℚ) /
              2 ^ (MvPolynomial.eval ![(encFpras G ε δ).length, ⌈ε⁻¹⌉₊, Nat.clog 2 ⌈δ⁻¹⌉₊] P)) ∧
          (Z G = 0 → ∀ c, Zh c = 0) := sorry

/-! ## Entropy paper: loopless multigraphs with labelled edges -/

section Entropy

variable {V E : Type} [Fintype V] [Fintype E]

/-- Every edge has two distinct endpoints. -/
def Loopless (ends : E → Sym2 V) : Prop := ∀ e, ¬ (ends e).IsDiag

/-- Perfect matchings: edge sets covering each vertex exactly once. -/
def PM (ends : E → Sym2 V) : Finset (Finset E) :=
  Finset.univ.filter (fun M => ∀ v : V, (M.filter (fun e => v ∈ ends e)).card = 1)

/-- `N(G)`. -/
def Ncnt (ends : E → Sym2 V) : ℕ := (PM ends).card

def ind (M : Finset E) : E → ℝ := fun e => if e ∈ M then 1 else 0

/-- `P(G)`. -/
def Poly (ends : E → Sym2 V) : Set (E → ℝ) :=
  convexHull ℝ ((fun M : Finset E => ind M) '' (↑(PM ends) : Set (Finset E)))

/-- A law on `𝓜(G)`, as a function on all finsets of edges supported on the matchings. -/
def IsLaw (ends : E → Sym2 V) (p : Finset E → ℝ) : Prop :=
  (∀ M, 0 ≤ p M) ∧ (∀ M, M ∉ PM ends → p M = 0) ∧ ∑ M ∈ PM ends, p M = 1

def mean (ends : E → Sym2 V) (p : Finset E → ℝ) : E → ℝ := ∑ M ∈ PM ends, p M • ind M

/-- `Ent(p) = -∑ p_M log p_M` with `0 log 0 = 0` (`Real.negMulLog`). -/
def Ent (ends : E → Sym2 V) (p : Finset E → ℝ) : ℝ :=
  ∑ M ∈ PM ends, Real.negMulLog (p M)

def entSet (ends : E → Sym2 V) (x : E → ℝ) : Set ℝ :=
  {h | ∃ p, IsLaw ends p ∧ mean ends p = x ∧ Ent ends p = h}

/-- `H(x)`, the supremum of entropies of laws with mean `x`. -/
def H (ends : E → Sym2 V) (x : E → ℝ) : ℝ := sSup (entSet ends x)

def Fx (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (x e)

def Bx (x : E → ℝ) : ℝ := ∑ e, Real.negMulLog (1 - x e)

/-- For `x ∈ P(G)` the set is nonempty and bounded above, and the supremum is attained. -/
theorem reading_H_attained (ends : E → Sym2 V) (x : E → ℝ) (hx : x ∈ Poly ends) :
    (entSet ends x).Nonempty ∧ BddAbove (entSet ends x) ∧
      ∃ p, IsLaw ends p ∧ mean ends p = x ∧ Ent ends p = H ends x := sorry

theorem reading_ent_main (ends : E → Sym2 V) (hl : Loopless ends) (m : ℕ) (hm : 1 ≤ m)
    (hV : Fintype.card V = 2 * m) (hpm : (PM ends).Nonempty) (x : E → ℝ) (hx : x ∈ Poly ends) :
    Fx x - (2 - 2 / (m : ℝ)) * Bx x ≤ H ends x ∧ H ends x ≤ Fx x := sorry

theorem reading_legacy_nonlinear (ends : E → Sym2 V) (hl : Loopless ends) (m : ℕ) (hm : 0 < m)
    (hV : Fintype.card V = 2 * m) (x : E → ℝ) (hx : x ∈ Poly ends) :
    Fx x - H ends x ≤ min (Fx x) (3 * (m : ℝ)) ∧
      min (Fx x) (3 * (m : ℝ)) ≤ 8 * (m : ℝ) * (1 - Real.exp (-Fx x / (m : ℝ))) := sorry

end Entropy

/-! ## Deterministic approximate counting -/

/-- Pairings of `Fin n`: sets of unordered pairs of distinct vertices covering each vertex once. -/
def pairings (n : ℕ) : Finset (Finset (Sym2 (Fin n))) :=
  Finset.univ.filter (fun M => (∀ e ∈ M, ¬ e.IsDiag) ∧
    ∀ v : Fin n, (M.filter (fun e => v ∈ e)).card = 1)

/-- `N(G) = ∑_M ∏_{ij ∈ M} k_ij` (values of `k` on diagonal elements are never used). -/
def Ncount (n : ℕ) (k : Sym2 (Fin n) → ℕ) : ℕ := ∑ M ∈ pairings n, ∏ e ∈ M, k e

def pairList (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun i => (List.finRange n).filterMap
    (fun j => if i < j then some (i, j) else none))

/-- Full table: `n` in binary, then `k_ij` for `i < j` in lexicographic order. -/
def encTable (n : ℕ) (k : Sym2 (Fin n) → ℕ) : List Sym :=
  encN n ++ [Sym.sep] ++ (pairList n).flatMap (fun p => encN (k s(p.1, p.2)) ++ [Sym.sep])

def encTriple (i j m : ℕ) : List Sym := encN i ++ [Sym.sep] ++ encN j ++ [Sym.sep] ++ encN m ++ [Sym.sep]

/-- Compact: `n` in binary, then records `(i, j, k_ij)` for the pairs with `k_ij > 0`. -/
def encCompact (n : ℕ) (k : Sym2 (Fin n) → ℕ) : List Sym :=
  encN n ++ [Sym.sep] ++ (pairList n).flatMap
    (fun p => if 0 < k s(p.1, p.2) then encTriple p.1 p.2 (k s(p.1, p.2)) else [])

theorem reading_det_count_table :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ),
      ∃ A : ℕ, M.Outputs (encTable n k) (encN A) (P.eval (encTable n k).length) ∧
        (encN A).length ≤ P.eval (encTable n k).length ∧
        (Ncount n k : ℚ) / 512 ^ n ≤ A ∧ A ≤ Ncount n k ∧ (A = 0 ↔ Ncount n k = 0) := sorry

theorem reading_det_count_compact :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ),
      ∃ A : ℕ, M.Outputs (encCompact n k) (encN A) (P.eval (encCompact n k).length) ∧
        (encN A).length ≤ P.eval (encCompact n k).length ∧
        (Ncount n k : ℚ) / 512 ^ n ≤ A ∧ A ≤ Ncount n k ∧ (A = 0 ↔ Ncount n k = 0) := sorry

/-! ## Proposition c:prop-loops -/

/-- `L` is the set of vertices covered by a loop, `M` pairs the rest. -/
def loopCovers (n : ℕ) (L : Finset (Fin n)) (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ ∀ v : Fin n, (if v ∈ L then 1 else 0) + (M.filter (fun e => v ∈ e)).card = 1

/-- `N_loop = ∑_j N_j`, summing over the set `L` of loop vertices (`j = |L|`). -/
def Nloop (n : ℕ) (k : Sym2 (Fin n) → ℕ) (l : Fin n → ℕ) : ℕ :=
  ∑ L : Finset (Fin n), ∑ M ∈ Finset.univ.filter (loopCovers n L), (∏ i ∈ L, l i) * ∏ e ∈ M, k e

def encTableLoop (n : ℕ) (k : Sym2 (Fin n) → ℕ) (l : Fin n → ℕ) : List Sym :=
  encTable n k ++ (List.finRange n).flatMap (fun i => encN (l i) ++ [Sym.sep])

/-- Compact: `n` in binary, positive pair records, one extra separator, positive loop records. -/
def encCompactLoop (n : ℕ) (k : Sym2 (Fin n) → ℕ) (l : Fin n → ℕ) : List Sym :=
  encCompact n k ++ [Sym.sep] ++ (List.finRange n).flatMap
    (fun i => if 0 < l i then encPair i (l i) else [])

theorem reading_loops_table :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ) (l : Fin n → ℕ),
      ∃ A : ℚ, 0 ≤ A ∧
        M.Outputs (encTableLoop n k l) (encQ A) (P.eval (encTableLoop n k l).length) ∧
        (encQ A).length ≤ P.eval (encTableLoop n k l).length ∧
        (Nloop n k l : ℚ) / 2 ^ (18 * n) ≤ A ∧ A ≤ Nloop n k l ∧ (A = 0 ↔ Nloop n k l = 0) := sorry

theorem reading_loops_compact :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ (n : ℕ) (k : Sym2 (Fin n) → ℕ) (l : Fin n → ℕ),
      ∃ A : ℚ, 0 ≤ A ∧
        M.Outputs (encCompactLoop n k l) (encQ A) (P.eval (encCompactLoop n k l).length) ∧
        (encQ A).length ≤ P.eval (encCompactLoop n k l).length ∧
        (Nloop n k l : ℚ) / 2 ^ (18 * n) ≤ A ∧ A ≤ Nloop n k l ∧ (A = 0 ↔ Nloop n k l = 0) := sorry

/-! ## Lemma ex:lem-expansion-face -/

section Expansion

variable {V E : Type} [Fintype V] [Fintype E]

/-- `δ(T)`: edges with exactly one endpoint in `T`. -/
def cut (ends : E → Sym2 V) (T : Set V) : Finset E :=
  Finset.univ.filter (fun e => ∃ a b, ends e = s(a, b) ∧ a ∈ T ∧ b ∉ T)

/-- `{y ∈ P(G) : y(δ(T)) = 1}`. -/
def Qface (ends : E → Sym2 V) (T : Set V) : Set (E → ℝ) :=
  {y | y ∈ Poly ends ∧ ∑ e ∈ cut ends T, y e = 1}

/-- The graph `G'`: vertex `v` replaced by the triangle `t_0 t_1 t_2` (`Fin 3`), the old edge
`e_i = v u_i` reattached to `t_i u_i`, the new edge `f_i` joining `t_{i+1}` and `t_{i+2}` (opposite `t_i`).
Vertices `{w // w ≠ v} ⊕ Fin 3`, edges `E ⊕ Fin 3`. `idx` tells which `i` an edge `e_i` is. -/
def endsP (ends : E → Sym2 V) (v : V) (idx : E → Fin 3) :
    E ⊕ Fin 3 → Sym2 ({w : V // w ≠ v} ⊕ Fin 3)
  | Sum.inl e => Sym2.map (fun w => if h : w = v then Sum.inr (idx e) else Sum.inl ⟨w, h⟩) (ends e)
  | Sum.inr i => Sym2.map Sum.inr s(i + 1, i + 2)

/-- `x ↦ x'`: old coordinates kept, `y_{f_i} = y_{e_i}`. -/
def liftLin (e3 : Fin 3 → E) : (E → ℝ) →ₗ[ℝ] ((E ⊕ Fin 3) → ℝ) :=
  LinearMap.pi (fun e' => match e' with
    | Sum.inl e => LinearMap.proj e
    | Sum.inr i => LinearMap.proj (e3 i))

/-- The minimal face at `x`: intersection of all (exposed) faces of `A` containing `x`
(a nonempty family since `A` itself is exposed by the zero functional when `x ∈ A`). -/
def minFace {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] (A : Set X) (x : X) : Set X :=
  ⋂₀ {Q | IsExposed ℝ A Q ∧ x ∈ Q}

theorem reading_expansion_face (ends : E → Sym2 V) (hl : Loopless ends) (hpm : (PM ends).Nonempty)
    (v : V) (e3 : Fin 3 → E) (u : Fin 3 → V) (he3 : Function.Injective e3)
    (hinc : ∀ e, v ∈ ends e ↔ ∃ i, e3 i = e) (hends : ∀ i, ends (e3 i) = s(v, u i))
    (idx : E → Fin 3) (hidx : ∀ i, idx (e3 i) = i) :
    IsExposed ℝ (Poly (endsP ends v idx))
        (Qface (endsP ends v idx) {t | ∃ i : Fin 3, t = Sum.inr i}) ∧
      Function.Injective (liftLin e3) ∧
      liftLin e3 '' Poly ends = Qface (endsP ends v idx) {t | ∃ i : Fin 3, t = Sum.inr i} ∧
      (∀ x ∈ Poly ends, (∀ e, x e = 1 / 3) → ∀ e', liftLin e3 x e' = 1 / 3) ∧
      (∀ x ∈ Poly ends, liftLin e3 '' minFace (Poly ends) x = minFace (Poly (endsP ends v idx)) (liftLin e3 x)) :=
  sorry

end Expansion

end ReaderB

end

/-
AMBIGUITIES AND CHOICES (reader B, matchings)

Machine model (shared with the kmedian file). `Machine` = Mathlib `FinTM2` + equivalences of the input and
output stack alphabets with the five-letter alphabet `Sym` (binary digits, separator, two coin symbols) + finiteness
of EVERY stack alphabet. Mathlib's `FinTM2` requires only the input stack alphabet to be a `Fintype`; a TM2
statement can push the value of an arbitrary function of the state, so an infinite work alphabet would allow
non-algorithmic cell contents; requiring all alphabets finite is what "an algorithm" means. `Outputs M w o t` =
Mathlib's `TM2OutputsInTime`: halts within at most t steps, output stack exactly `o`, other stacks empty.
Polynomial bounds are `Polynomial ℕ` (one variable, the input length) or `MvPolynomial (Fin 3) ℕ` evaluated at
three natural numbers. The classes `InP`, `InNP`, `PneNP` are defined in the file for completeness (not used by
the matchings claims); standard: deciders / verifiers in this model with polynomial step bounds, certificates of
polynomial length.

Randomness. A randomized algorithm is one deterministic machine whose input word is the instance encoding followed
by a string of coin symbols; the number r of coins equals the (polynomial) step bound, which loses nothing (a
machine reads at most one coin per step, extra coins can be ignored, any smaller coin bound can be padded).
Probability = fraction of the 2^r coin strings (`Fin r → Bool`). "On every execution" is the statement
`∀ c, ... Outputs ... r`: for EVERY coin string the machine halts within r steps with the output stated, so the
worst-case running time on every execution is captured, and "output zero with certainty" is `∀ c, Zh c = 0`.

FPRAS (Theorem thm:main of fpras). Graph: `SimpleGraph (Fin n)`, any n (n = 0 allowed; Z = 1 there since the
empty matching is perfect). Input encoding: ε and δ as binary rationals (reduced numerator, separator,
denominator, separator; ε, δ positive so no junk), then n in binary, a separator, then the list of edges `(i,j)`,
i < j, each as two binary numbers each followed by a separator, in lexicographic order. This is "binary n plus edge
list"; for a graph with a perfect matching the edge list has at least n/2 entries, so this input length and the
adjacency-matrix length are polynomially related (graphs with Z = 0 are decided in the same way). Z(G) =
number of edge sets M ⊆ E with every vertex in exactly one member (`matchings`, `Finset.card` of a finite set, so
no infinite-cardinality junk). The polynomial is in three quantities: the input length ℓ, `⌈ε⁻¹⌉₊ ≥ 2`, and
`Nat.clog 2 ⌈δ⁻¹⌉₊ ≥ 2` (δ < 1/2, so δ⁻¹ > 2 and the ceiling is at least 3); these are natural numbers within
an additive 1 of ε⁻¹ and log₂ δ⁻¹, so polynomial in them is polynomial in ε⁻¹ and log δ⁻¹, and no x/0 or
log of a nonpositive number occurs. The base of the logarithm does not matter (constant factor). The inequality
(1−ε)Z ≤ Ẑ ≤ (1+ε)Z is stated in ℚ (all quantities rational). "Uniform": one machine and one polynomial before
all graphs and parameters. Ẑ is returned as a nonnegative rational (`0 ≤ Zh c`, encoded with `encQ`).

Entropy paper. Multigraph: finite types `V`, `E`, `ends : E → Sym2 V`, loopless = no edge has a diagonal pair.
Parallel edges are distinct elements of E with equal `ends`, so they are distinct coordinates and distinct
choices in a matching, as printed. A perfect matching is a `Finset E` containing exactly one edge incident to
each vertex (card of the filter = 1). Since the graph is loopless that is the printed definition. `Ncnt` = N(G).
`Poly` = `convexHull ℝ` of the indicator vectors in `E → ℝ`. A law is a function on `Finset E` that is
nonnegative, vanishes off 𝓜(G) and sums to 1 over 𝓜(G) (equivalent to a law on 𝓜(G)). `Ent` uses
`Real.negMulLog`, = −p log p with value 0 at p = 0 (also via `Real.log 0 = 0` times 0), so 0 log 0 = 0 holds. H is
`sSup` of the set of entropies of laws with mean x; for x ∈ P(G) the set is nonempty (a point of the convex hull
of finitely many points is a convex combination, which gives a law) and bounded above by log N(G) (by Jensen), so
the supremum is a real number; I state in `reading_H_attained` that it is nonempty, bounded above and attained
(the compactness claim), so that `H` is the text's maximum. For x ∉ P(G) H would be sSup ∅ = 0 junk, but every
claim assumes x ∈ P(G). `Fx`, `Bx` are sums over all edges of `Real.negMulLog (x e)` and
`Real.negMulLog (1 − x e)`, equal to −x log x and −(1−x) log(1−x) with the convention. Theorem ent:main: hypotheses
loopless, |V| = 2m, m ≥ 1, at least one perfect matching, x ∈ P(G); conclusion F − (2 − 2/m)B ≤ H ≤ F with real
division and m ≠ 0. Corollary cons:legacy-defect: I state both parts of the printed chain for (F−H): F − H ≤
min{F, 3m} and min{F, 3m} ≤ 8m(1 − exp(−F/m)), for loopless graphs with |V| = 2m, m > 0, x ∈ P(G) (the printed
corollary sits in a section where graphs are loopless multigraphs); the division by m is nonzero (m > 0). I did
not state the separable chain (the other displays).

Deterministic counting. Input: n and multiplicities `k : Sym2 (Fin n) → ℕ`; values on diagonal elements are never
used (pairings contain only non-diagonal pairs), so only unordered pairs of distinct vertices carry data;
omitted pairs are zero. `pairings n` = sets of non-diagonal unordered pairs covering every vertex exactly once; N =
∑ over pairings of the product of the k over its pairs (ℕ-valued; for n odd the sum is empty = 0; for n = 0 the
empty pairing gives 1). Two input formats, stated as two theorems (an algorithm accepting both would need a format
tag; the printed sentence "the guarantee includes a compact input" is read as: the same guarantee holds for the
compact encoding): `reading_det_count_table` (binary n and the full table k_ij for i < j, lexicographic order),
`reading_det_count_compact` (binary n and records (i, j, k_ij) for the pairs with k_ij > 0, each three
binary numbers each followed by a separator). Note n itself may be exponentially larger than the compact input
length; the theorem quantifies over all n. Guarantee: output word `encN A` for an integer A ≥ 0 (ℕ),
N/512^n ≤ A ≤ N compared in ℚ, "A = 0 exactly when N = 0" stated as a conjunct, running time (steps) and output
length (`(encN A).length`) both ≤ the same polynomial of the input bit length. "One uniform deterministic
algorithm": one machine and polynomial before all inputs.

Proposition c:prop-loops. `l : Fin n → ℕ` loop multiplicities. A covering is a pair (L, M): L the set of vertices
covered by a loop (each such vertex i contributes the factor ℓ_i), M a set of non-diagonal pairs covering the other
vertices exactly once and no vertex of L (condition: for each v, [v ∈ L] + number of edges of M at v = 1). N_j is
the part with |L| = j, so N_loop is the sum over all L. This is the printed N_loop with ℓ_i choices of loop at i.
n odd is allowed (N_loop can be positive). Output a nonnegative rational A_loop (`encQ`), N_loop/2^(18n) ≤ A_loop
≤ N_loop, and "zero exactly when N_loop = 0" as a conjunct, time and output length bounded by the same polynomial.
Two formats as separate theorems: table (the pair table, then ℓ_i for each i) and compact (binary n, positive pair
records, one extra separator, positive loop records (i, ℓ_i)).

Lemma ex:lem-expansion-face. G: loopless, with a perfect matching, v a vertex with exactly the three incident
edges e₃ 0, e₃ 1, e₃ 2 (injective, `hinc` says an edge is incident to v iff it is one of them), `ends (e₃ i) = {v,
u i}` (the u i may coincide). G' is built concretely: vertices `{w // w ≠ v} ⊕ Fin 3` (the old vertex v removed,
new triangle vertices t_i = inr i), edges `E ⊕ Fin 3` (old edges keep their label `inl e` and their other endpoint,
the endpoint v becomes t_{idx e} (idx is any function with `idx (e₃ i) = i`; it is never consulted on other
edges because they miss v), new edges `inr i` = f_i with ends t_{i+1}, t_{i+2} (Fin 3 addition, cyclic), which is
the edge opposite t_i. The triangle edges are exactly f_0, f_1, f_2. T = {t_0,t_1,t_2}; δ(T) is the set of edges
with exactly one endpoint in T (written as ∃ a b, ends e = s(a,b) ∧ a ∈ T ∧ b ∉ T). `Qface` = {y ∈ P(G') :
y(δ(T)) = 1}. The face notion is Mathlib's `IsExposed ℝ A B` (B empty or the set of maximizers of a continuous
linear functional on A); for polytopes every face is exposed (and conversely), so this is the text's "face"
(the usual definition: intersection of the polytope with a supporting hyperplane). The affine map is the
linear map `liftLin e₃` (old coordinates kept, y_{f_i} = y_{e_i}); the claims: Q_T exposed face, `liftLin`
injective on the whole space (so on P(G)), its image of P(G) is exactly Q_T (together: an affine isomorphism of P(G)
onto Q_T, the map being the restriction of an injective affine (linear) map; the inverse is the restriction of
the coordinate projection), the uniform-1/3 statement for x ∈ P(G), and the minimal-face statement. The minimal
face at x is `minFace`: the intersection of all exposed faces of the polytope containing x; the family contains
the polytope itself (zero functional) so the intersection is not ⋂₀ ∅; since a polytope has finitely many faces
and intersections of exposed faces containing x are exposed faces (sum the functionals), this intersection is the
smallest face containing x. I did not state this existence fact as its own theorem. `minFace` is stated for any
real topological vector space so the same definition serves P(G) and P(G'). E' = E ⊕ Fin 3 is a Fintype, vertex
type `{w // w ≠ v} ⊕ Fin 3` is a Fintype by classical decidability; G' is loopless (true, not stated).

Junk avoided: no ℕ subtraction; division only by m ≥ 1 or by powers of 2 or by positive rationals;
`Real.log` appears only inside `negMulLog` (value 0 at 0 by convention, and 1 − x ≥ 0 on P(G), x ≥ 0, so no
negative arguments for x ∈ P(G)); sSup only over nonempty bounded sets (stated); cardinalities only of finite
sets (finsets); `Nat.clog 2 ⌈δ⁻¹⌉₊` and `⌈ε⁻¹⌉₊` of positive rationals; no Classical.choose; no deriv/integrals.
-/

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)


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

end WrapC
