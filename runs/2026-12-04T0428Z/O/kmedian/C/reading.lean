import Mathlib

/-!
Reader C, family kmedian: reading of `threshold.tex` and `recovery.tex`.
Computation model: Mathlib's `Turing.TM2ComputableAux Bool Bool` (a `FinTM2` whose input and
output stacks have alphabets equivalent to `Bool`), run with `Turing.TM2OutputsInTime`.
Mathlib's `FinTM2` requires `Fintype` only for the input stack alphabet `Γ k₀`, the stack index
type `K`, the labels `Λ` and the states `σ`. We do not add a finiteness requirement on the other
stack alphabets, following Mathlib: the text's algorithms use finitely many symbols per stack.
`TM2OutputsInTime` is data (a proof-carrying structure), so each run is stated as `Nonempty`.
-/

open Real Finset

namespace ReaderC

/-! ## Threshold paper: instances

A point set is `Fin n`. A finite rational metric is `d : Fin n → Fin n → ℚ` with symmetry,
`d x y = 0 ↔ x = y` (so distinct points are at positive distance, as a metric space requires),
and the triangle inequality. Nonnegativity follows from these axioms.
Clients `J` and facilities `F` are subsets of the same point set, so a point may be both a client
and a facility, and `J` and `F` may overlap or be disjoint.
`k` is part of the input. The instance is valid when `1 ≤ k ≤ |F|`.
-/

structure KInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  J : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ

def IsRatMetric (I : KInst) : Prop :=
  (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧
    (∀ x y z, I.d x z ≤ I.d x y + I.d y z)

def KValid (I : KInst) : Prop :=
  IsRatMetric I ∧ 1 ≤ I.k ∧ I.k ≤ I.F.card

/-- `d(j,S)` for a nonempty `S`. The proof `hS` makes `inf'` total. -/
def dS (I : KInst) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  S.inf' hS (fun i => I.d j i)

/-- `cost(S)` for a nonempty `S`, as a real number (sum over clients in `J`). An empty client
set gives cost zero. -/
def kcost (I : KInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ∑ j ∈ I.J, ((dS I j S hS : ℚ) : ℝ)

/-- `OPT_k` as `sInf` of the costs of sets `S ⊆ F` with `1 ≤ |S| ≤ k`.
The set is nonempty for a valid instance (take any singleton of `F`, since `1 ≤ |F|`), and it is
bounded below by `0` (`dS` is a minimum of nonnegative distances), so `sInf` is the minimum.
-/
noncomputable def kOPT (I : KInst) : ℝ :=
  sInf {q : ℝ | ∃ S : Finset (Fin I.n), S ⊆ I.F ∧ ∃ hS : S.Nonempty,
    S.card ≤ I.k ∧ q = kcost I S hS}

/-! ## Encodings and the algorithm model

Encoding of an instance: a parameter `encI : KInst → List Bool`. The text says "binary encoding";
we keep the encoding abstract, so the statements hold for each fixed binary encoding, and running
time is measured in `(encI I).length`. (Comment: any reasonable binary encoding has length
polynomially related to the text's, so the reading is faithful for every such encoding.)
Output encoding: the indicator vector of `S` over the `n` points, `encS`. Since it is injective
in `S`, a machine output determines `S`.
-/

def encS (I : KInst) (S : Finset (Fin I.n)) : List Bool :=
  List.ofFn (fun i : Fin I.n => decide (i ∈ S))

/-- A deterministic polynomial-time algorithm (a `TM2ComputableAux Bool Bool` with a polynomial
time bound `p`), which on every valid instance halts with the indicator vector of a set `S` that
is feasible (`S ⊆ F`, `1 ≤ |S| ≤ k`) and has cost at most `α · OPT_k`.
The quantifier order is: the machine and `p` are chosen first, then the instance. -/
def KAlg (encI : KInst → List Bool) (α : ℝ) : Prop :=
  ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), ∀ I : KInst, KValid I →
    ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty), S ⊆ I.F ∧ S.card ≤ I.k ∧
      kcost I S hS ≤ α * kOPT I ∧
      Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (encI I))
        (some (List.map A.outputAlphabet.invFun (encS I S))) (p.eval (encI I).length))

/-- Classes P and NP over `Bool`-languages, in the same machine model. -/
def DecidesIn (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ)
    (L : Set (List Bool)) : Prop :=
  ∀ w : List Bool, ∃ b : Bool,
    (Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun w)
      (some (List.map A.outputAlphabet.invFun [b])) (p.eval w.length))) ∧ (b = true ↔ w ∈ L)

def InP (L : Set (List Bool)) : Prop :=
  ∃ (A : Turing.TM2ComputableAux Bool Bool) (p : Polynomial ℕ), DecidesIn A p L

/-- Pair `(w, c)` with a unary length prefix for `w`, so that the verifier can split it. -/
def encPair (w c : List Bool) : List Bool :=
  List.replicate w.length false ++ true :: (w ++ c)

/-- NP: a polynomial-time verifier `V` and a polynomial bound `q` on certificates. -/
def InNP (L : Set (List Bool)) : Prop :=
  ∃ (V : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ), ∀ w : List Bool,
    (w ∈ L ↔ ∃ c : List Bool, c.length ≤ q.eval w.length ∧
      Nonempty (Turing.TM2OutputsInTime V.tm (List.map V.inputAlphabet.invFun (encPair w c))
        (some (List.map V.outputAlphabet.invFun [true])) (p.eval (encPair w c).length)))

/-! ## Theorem thm:main (threshold paper)

For every fixed `ε > 0` there is one deterministic algorithm, as stated in `KAlg`.
The statement is `KAlg encI (1 + 2/e + ε)`. -/

theorem reading_threshold_main (encI : KInst → List Bool) :
    ∀ ε : ℝ, 0 < ε → KAlg encI (1 + 2 / Real.exp 1 + ε) := by
  sorry

/-! ## Corollary cor:threshold

Under `P ≠ NP`: every real `α < 1 + 2/e` is not achieved by a deterministic polynomial-time
algorithm, and every real `α > 1 + 2/e` is achieved. Together these say the infimum of achieved
factors is `1 + 2/e`, with the infimum not asserted to be attained.
The second conjunct is the theorem applied with `ε = α - (1 + 2/e)`. -/

theorem reading_threshold_corollary (encI : KInst → List Bool)
    (hPNP : ¬ ∀ L : Set (List Bool), InNP L → InP L) :
    (∀ α : ℝ, α < 1 + 2 / Real.exp 1 → ¬ KAlg encI α) ∧
      (∀ α : ℝ, 1 + 2 / Real.exp 1 < α → KAlg encI α) := by
  sorry

/-! ## Recovery paper: instances and witnesses

Instance: disjoint index sets `D` (clients) and `F` (facilities) in one point set `Fin n`
(sharing locations is allowed, so the metric is on indices). `N = |D| + |F|`.
Normalized representation (Theorem ref:recovery): distances between distinct indices are
positive integers, bounded by `Q.eval N` for a fixed polynomial `Q`.
`k` is part of the instance (used by the global theorem only).
-/

structure RInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  D : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ

def RN (I : RInst) : ℕ := I.D.card + I.F.card

def NormRec (Q : Polynomial ℕ) (I : RInst) : Prop :=
  Disjoint I.D I.F ∧
    (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧
    (∀ x y z, I.d x z ≤ I.d x y + I.d y z) ∧
    (∀ x y, x ≠ y → ∃ z : ℕ, 0 < z ∧ I.d x y = z ∧ z ≤ Q.eval (RN I))

def rd (I : RInst) (p i : Fin I.n) : ℝ := ((I.d p i : ℚ) : ℝ)

/-- `d(p,S)` for nonempty `S`, as a real. -/
def rdist (I : RInst) (p : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ((S.inf' hS (fun s => I.d p s) : ℚ) : ℝ)

/-- `cost(S) = Σ_{p∈D} d(p,S)` for nonempty `S`. -/
def rcost (I : RInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℝ :=
  ∑ p ∈ I.D, rdist I p S hS

/-- `asg` is a nearest-center assignment of clients to `O`, ties broken by the fixed index order
(the smallest index wins). The algorithm never sees `asg`. -/
def IsAsg (I : RInst) (O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n) : Prop :=
  ∀ p ∈ I.D, asg p ∈ O ∧ (∀ i ∈ O, I.d p (asg p) ≤ I.d p i) ∧
    (∀ i ∈ O, I.d p (asg p) = I.d p i → asg p ≤ i)

/-- The cluster `C_i` of center `i`. -/
def Cl (I : RInst) (asg : Fin I.n → Fin I.n) (i : Fin I.n) : Finset (Fin I.n) :=
  I.D.filter (fun p => asg p = i)

/-- `Σ_{i ∈ T} Σ_{p ∈ C_i} d(p,i)` (the `P_T` of the text, for a set of centers `T`). -/
def Pc (I : RInst) (asg : Fin I.n → Fin I.n) (T : Finset (Fin I.n)) : ℝ :=
  ∑ i ∈ T, ∑ p ∈ Cl I asg i, rd I p i

/-- The hypothesis of Theorem ref:recovery for a given witness: a comparison solution `O ⊆ F`
of size `|S|` with cost `P = Pc O > 0`, a nearest-center assignment, good centers `good ⊆ O`
(bad = `O \ good`), and distinct proxies `φ i ∈ S` for good centers with the promise
`Σ_{good} Σ_{p ∈ C_i} d(p, φ_i) ≤ P_g + μ P` and `|bad| ≤ L₀ log N` (natural log).
-/
def RecWitness (I : RInst) (S O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n)
    (good : Finset (Fin I.n)) (φ : Fin I.n → Fin I.n) (μ L0 : ℝ) : Prop :=
  O ⊆ I.F ∧ O.card = S.card ∧ IsAsg I O asg ∧ good ⊆ O ∧ 0 < Pc I asg O ∧
    (∀ i ∈ good, φ i ∈ S) ∧ Set.InjOn φ good ∧
    (∑ i ∈ good, ∑ p ∈ Cl I asg i, rd I p (φ i)) ≤ Pc I asg good + μ * Pc I asg O ∧
    ((O \ good).card : ℝ) ≤ L0 * Real.log (RN I)

/-! ## Randomized model

A randomized algorithm is a deterministic machine `A` reading `x ++ coins`, where the coin string
has length `L = coinLen q I ζ` (a fixed polynomial of the input size and `log(1/ζ)`). The
probability of an event is `Set.ncard {c | …} / 2^L` over all coin strings. Outputs and times are
those of the machine on each coin string: `RunsIn A t x c y` says the run on input `x ++ c`
halts within `t` steps with output `y`. "Always" means for every coin string.
`x` is the encoding `encIn I S ζ` of the instance, the anchor `S`, and `ζ` (given as input).
The algorithm's time is stated as `p.eval (RN I + Nat.size ⌈1/ζ⌉₊)`, polynomial in `N` and in the
bit length of `ζ⁻¹`.
-/

def RunsIn (A : Turing.TM2ComputableAux Bool Bool) (t : ℕ) (x c y : List Bool) : Prop :=
  Nonempty (Turing.TM2OutputsInTime A.tm (List.map A.inputAlphabet.invFun (x ++ c))
    (some (List.map A.outputAlphabet.invFun y)) t)

def coinLen (q : Polynomial ℕ) (I : RInst) (ζ : ℚ) : ℕ :=
  q.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)

/-- Encoding of the recovery input `(I, S, ζ)`; a parameter (any fixed binary encoding). -/
def encS' (I : RInst) (S : Finset (Fin I.n)) : List Bool :=
  List.ofFn (fun i : Fin I.n => decide (i ∈ S))

/-- Theorem ref:recovery. The algorithm (`A`, `p`, `q`) is chosen before `S`, `O`, the partition
and proxies, which are universally quantified after it. `μ` is a fixed rational with
`0 < μ ≤ min{1/4, ε/12}`. The output is `Ŝ ⊆ F` with `|Ŝ| ≤ h` for every coin string, and
`cost(Ŝ) ≤ (1+2/e+ε)·P` with probability at least `1 − ζ` (the event counts coin strings with a
nonempty output of that cost). `encIn` is a parameter for the encoding of `(I, S, ζ)`. -/
theorem reading_refined_recovery (encIn : (I : RInst) → Finset (Fin I.n) → ℚ → List Bool)
    (Q : Polynomial ℕ) (ε L0 : ℝ) (μ : ℚ) (hε : 0 < ε) (hL0 : 0 < L0) (hμ0 : 0 < μ)
    (hμ : (μ : ℝ) ≤ min (1 / 4) (ε / 12)) :
    ∃ (A : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
      ∀ (I : RInst), NormRec Q I → ∀ (S : Finset (Fin I.n)), S.Nonempty → S ⊆ I.F →
      ∀ (O : Finset (Fin I.n)) (asg : Fin I.n → Fin I.n) (good : Finset (Fin I.n))
        (φ : Fin I.n → Fin I.n), RecWitness I S O asg good φ (μ : ℝ) L0 →
      ∀ ζ : ℚ, 0 < ζ → ζ < 1 →
        (∀ c : Fin (coinLen q I ζ) → Bool, ∃ Ŝ : Finset (Fin I.n), Ŝ ⊆ I.F ∧ Ŝ.card ≤ S.card ∧
          RunsIn A (p.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)) (encIn I S ζ) (List.ofFn c)
            (encS' I Ŝ)) ∧
        (1 - (ζ : ℝ) ≤
          (Set.ncard {c : Fin (coinLen q I ζ) → Bool | ∃ (Ŝ : Finset (Fin I.n)) (hŜ : Ŝ.Nonempty),
              Ŝ ⊆ I.F ∧ Ŝ.card ≤ S.card ∧
              rcost I Ŝ hŜ ≤ (1 + 2 / Real.exp 1 + ε) * Pc I asg O ∧
              RunsIn A (p.eval (RN I + Nat.size ⌈(1 / ζ : ℚ)⌉₊)) (encIn I S ζ) (List.ofFn c)
                (encS' I Ŝ)} : ℝ) / 2 ^ coinLen q I ζ) := by
  sorry

/-! ## Global application (Theorem main:theorem)

Input: a finite rational metric `k`-median instance `(D, F, d, k)` with no normalization.
`ropt I` is `opt_k`, the `sInf` of `rcost` over `S ⊆ F` with `1 ≤ |S| ≤ k` (nonempty and bounded
below by `0` when `1 ≤ k ≤ |F|`). The randomized algorithm's time is `p.eval (bit length of the
encoding)`. "Always" is for every coin string. The expectation clause is part of the same
existential, with the output chosen as a function `f` of the coin string. -/

def RMetric (I : RInst) : Prop :=
  (∀ x y, I.d x y = I.d y x) ∧ (∀ x y, I.d x y = 0 ↔ x = y) ∧ (∀ x y z, I.d x z ≤ I.d x y + I.d y z)

noncomputable def ropt (I : RInst) : ℝ :=
  sInf {q : ℝ | ∃ S : Finset (Fin I.n), S ⊆ I.F ∧ ∃ hS : S.Nonempty,
    S.card ≤ I.k ∧ q = rcost I S hS}

theorem reading_global_application (encR : RInst → List Bool) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
      ∃ (A : Turing.TM2ComputableAux Bool Bool) (p q : Polynomial ℕ),
        ∀ I : RInst, RMetric I → 1 ≤ I.k → I.k ≤ I.F.card →
          (∀ c : Fin (q.eval (encR I).length) → Bool, ∃ Ŝ : Finset (Fin I.n),
            Ŝ ⊆ I.F ∧ Ŝ.card ≤ I.k ∧
            RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I Ŝ)) ∧
          (∃ f : (Fin (q.eval (encR I).length) → Bool) → Finset (Fin I.n),
            (∀ c, f c ⊆ I.F ∧ (f c).Nonempty ∧ (f c).card ≤ I.k ∧
              RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I (f c))) ∧
            (∑ c : Fin (q.eval (encR I).length) → Bool,
                (if h : (f c).Nonempty then rcost I (f c) h else 0)) /
              2 ^ q.eval (encR I).length ≤ (2 - σ) * ropt I) ∧
          (1 - ((RN I : ℝ) + 2) ^ (-a) ≤
            (Set.ncard {c : Fin (q.eval (encR I).length) → Bool |
                ∃ (Ŝ : Finset (Fin I.n)) (hŜ : Ŝ.Nonempty), Ŝ ⊆ I.F ∧ Ŝ.card ≤ I.k ∧
                  rcost I Ŝ hŜ ≤ (2 - σ) * ropt I ∧
                  RunsIn A (p.eval (encR I).length) (encR I) (List.ofFn c) (encS' I Ŝ)} : ℝ) /
              2 ^ q.eval (encR I).length) := by
  sorry

/-
Ambiguities and choices (kmedian, reader C).
1. Instance: points `Fin n`; `d` rational, symmetric, `d x y = 0 ↔ x = y`, triangle inequality.
   Clients J and facilities F may overlap (a point can be both). Distinct points are at positive
   distance, as a metric requires. Nonnegativity of `d` follows from the axioms.
2. Input encoding: an abstract binary encoding `encI` (parameter). Output encoding: the indicator
   vector `encS` of `S` over the points. Run time is measured in `(encI I).length`.
3. Machine model: `Turing.TM2ComputableAux Bool Bool` (Mathlib's `FinTM2`). Mathlib requires
   `Fintype` only for the input stack alphabet, the stack index type, labels and states; no extra
   finiteness is imposed on the other stacks.
4. `d(j,S)` and `cost(S)` are defined for nonempty S (`dS`, `kcost` take a proof). Feasible outputs
   are nonempty with `|S| ≤ k` and `S ⊆ F`, since the text's `d(j,S)` needs S nonempty.
5. `OPT_k` is `sInf` over the costs of nonempty `S ⊆ F` with `|S| ≤ k` (real numbers). The set is
   nonempty for `1 ≤ k ≤ |F|` and bounded below by 0, so `sInf` is the minimum.
6. Empty client set: cost is the empty sum, zero (no special case needed).
7. Threshold theorem: `KAlg encI α` quantifies the machine and the polynomial before the instance.
   For each fixed ε the machine depends on ε (the `∀ ε` is outside `KAlg`).
8. P and NP over `Bool`: a decider is a deterministic machine with a polynomial time bound on every
   input. NP: a verifier on the pair `encPair w c` (unary length prefix for w) with certificates of
   length at most a polynomial in `|w|`. `P ≠ NP` is `¬ ∀ L, InNP L → InP L`.
9. Corollary: the set of achieved factors `{α | KAlg encI α}` has lower bound `1 + 2/e` under
   P ≠ NP and every larger real lies in it. The infimum is not claimed as attained. The `sInf` form
   is not stated; the lower-and-upper form is equivalent for this set. Factors below 1 are excluded
   by the first conjunct.
10. Recovery normalized class (`NormRec Q`): `D` and `F` are disjoint index sets; distances between
    distinct indices are positive integers at most `Q(N)`; N = |D| + |F|.
11. Recovery: the algorithm is chosen (`∃ A p q`) before `S`, the comparison solution `O`, the
    assignment, the good centers, and the proxies, which are universally quantified after it.
    `μ` is a fixed rational with `0 < μ ≤ min(1/4, ε/12)`; `L₀` and `ε` are fixed reals.
12. Nearest-center assignment with fixed tie-breaking: `IsAsg` picks a nearest center in `O`, and
    among nearest centers the smallest index (Fin order). Clusters `C_i` come from that map.
    `P = Pc O` is the comparison cost; `P_g = Pc good`. `m` is `|O \ good|`, with natural log.
13. "Always |Ŝ| ≤ h" holds for every coin string; the cost event requires a nonempty Ŝ (cost is
    defined only then). Ŝ ⊆ F, cardinality at most `|S| = h`.
14. Randomized model: coins are `Fin L → Bool` with `L = q(N + bitlen⌈1/ζ⌉)`, so `L` is a fixed
    polynomial in N and log(1/ζ). Probability is `Set.ncard(event) / 2^L`. The time bound is
    `p(N + bitlen⌈1/ζ⌉)` on every run. The input encoding of (I, S, ζ) is a parameter `encIn`.
15. Global application (`main:theorem`): the sigma is quantified before a (absolute). The
    randomized algorithm is for general finite rational metrics (no normalization); time is
    `p(bit length of the encoding)`. The expectation clause is part of the same existential:
    an output selector `f` on coin strings with nonempty outputs in F, card at most k, and
    `Σ_c cost(f c) / 2^L ≤ (2 - σ) opt_k`. The defaults in the dite branch (`0`) are never used
    because nonemptiness is asserted for each c.
16. The ratio `(N+2)^(-a)` is a real power of a positive base.
-/

end ReaderC
