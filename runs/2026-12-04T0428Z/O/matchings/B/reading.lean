import Mathlib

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
