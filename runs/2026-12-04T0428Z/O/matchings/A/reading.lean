import Mathlib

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
