import Mathlib

open Turing Classical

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

/-! ## Threshold paper: instances -/

/-- Points `Fin n`, a rational metric (zero only on the diagonal), clients `J`, candidate facilities
`F` (subsets of the points, possibly overlapping), and `1 ≤ k ≤ |F|`. -/
structure KMInst where
  n : ℕ
  d : Fin n → Fin n → ℚ
  J : Finset (Fin n)
  F : Finset (Fin n)
  k : ℕ
  d_self : ∀ x, d x x = 0
  d_pos : ∀ x y, x ≠ y → 0 < d x y
  d_symm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z
  k_pos : 1 ≤ k
  k_le : k ≤ F.card

namespace KMInst

/-- `d(j,S)` for nonempty `S`. -/
def dS (I : KMInst) (j : Fin I.n) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  S.inf' hS (I.d j)

def cost (I : KMInst) (S : Finset (Fin I.n)) (hS : S.Nonempty) : ℚ :=
  ∑ j ∈ I.J, I.dS j S hS

/-- Costs of all `S ⊆ F` with `1 ≤ |S| ≤ k`. -/
def costs (I : KMInst) : Set ℝ :=
  {v | ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty), S ⊆ I.F ∧ S.card ≤ I.k ∧ (I.cost S hS : ℝ) = v}

noncomputable def OPT (I : KMInst) : ℝ := sInf I.costs

/-- The minimum exists (the family is finite and nonempty since `1 ≤ k ≤ |F|`). -/
theorem reading_OPT_isLeast (I : KMInst) : IsLeast I.costs I.OPT := sorry

end KMInst

def encKM (I : KMInst) : List Sym :=
  encN I.n ++ [Sym.sep] ++ encN I.k ++ [Sym.sep] ++
  (List.finRange I.n).flatMap (fun i => (List.finRange I.n).flatMap (fun j => encQ (I.d i j))) ++
  encSet I.J ++ [Sym.sep] ++ encSet I.F ++ [Sym.sep]

/-! ## O153, threshold paper, Theorem thm:main -/

theorem reading_threshold_main (ε : ℝ) (hε : 0 < ε) :
    ∃ (M : Machine) (P : Polynomial ℕ), ∀ I : KMInst,
      ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty),
        M.Outputs (encKM I) (encSet S) (P.eval (encKM I).length) ∧
        S ⊆ I.F ∧ S.card ≤ I.k ∧
        (I.cost S hS : ℝ) ≤ (1 + 2 / Real.exp 1 + ε) * I.OPT := sorry

/-! ## Corollary cor:threshold -/

/-- Factors `α ≥ 1` achieved by one deterministic polynomial-time algorithm on every instance. -/
def Factors : Set ℝ :=
  {α | 1 ≤ α ∧ ∃ (M : Machine) (P : Polynomial ℕ), ∀ I : KMInst,
      ∃ (S : Finset (Fin I.n)) (hS : S.Nonempty),
        M.Outputs (encKM I) (encSet S) (P.eval (encKM I).length) ∧
        S ⊆ I.F ∧ S.card ≤ I.k ∧ (I.cost S hS : ℝ) ≤ α * I.OPT}

theorem reading_threshold_cor_glb (h : PneNP) : IsGLB Factors (1 + 2 / Real.exp 1) := sorry

theorem reading_threshold_cor_sInf (h : PneNP) :
    Factors.Nonempty ∧ BddBelow Factors ∧ sInf Factors = 1 + 2 / Real.exp 1 := sorry

/-! ## O153, recovery paper: instances (clients and facilities separately, shared locations allowed) -/

/-- Client indices `Fin nD`, facility indices `Fin nF`, a rational pseudometric on `Fin nD ⊕ Fin nF`
(distance zero between distinct indices = shared location). -/
structure RInst where
  nD : ℕ
  nF : ℕ
  d : (Fin nD ⊕ Fin nF) → (Fin nD ⊕ Fin nF) → ℚ
  d_self : ∀ x, d x x = 0
  d_nonneg : ∀ x y, 0 ≤ d x y
  d_symm : ∀ x y, d x y = d y x
  d_tri : ∀ x y z, d x z ≤ d x y + d y z

namespace RInst

def N (I : RInst) : ℕ := I.nD + I.nF

def costR (I : RInst) (S : Finset (Fin I.nF)) (hS : S.Nonempty) : ℚ :=
  ∑ p : Fin I.nD, S.inf' hS (fun i => I.d (Sum.inl p) (Sum.inr i))

/-- Normalized representation: distinct indices at positive integer distance at most `Q(N)`. -/
def Normalized (Q : Polynomial ℕ) (I : RInst) : Prop :=
  ∀ x y, x ≠ y → ∃ z : ℕ, 1 ≤ z ∧ I.d x y = z ∧ z ≤ Q.eval I.N

noncomputable def OPTR (I : RInst) (k : ℕ) : ℝ :=
  sInf {v : ℝ | ∃ (S : Finset (Fin I.nF)) (hS : S.Nonempty), S.card ≤ k ∧ (I.costR S hS : ℝ) = v}

end RInst

def enumIdx (nD nF : ℕ) : List (Fin nD ⊕ Fin nF) :=
  (List.finRange nD).map Sum.inl ++ (List.finRange nF).map Sum.inr

def encMatrix (I : RInst) : List Sym :=
  (enumIdx I.nD I.nF).flatMap (fun x => (enumIdx I.nD I.nF).flatMap (fun y => encQ (I.d x y)))

/-- Input of the recovery algorithm: instance, anchor `S`, `μ`, `L₀`, `ζ`. -/
def encRec (I : RInst) (S : Finset (Fin I.nF)) (μ L₀ ζ : ℚ) : List Sym :=
  encN I.nD ++ [Sym.sep] ++ encN I.nF ++ [Sym.sep] ++ encMatrix I ++ encSet S ++ [Sym.sep] ++
  encQ μ ++ encQ L₀ ++ encQ ζ

/-- Input of the global algorithm: instance and `k`. -/
def encGlobal (I : RInst) (k : ℕ) : List Sym :=
  encN I.nD ++ [Sym.sep] ++ encN I.nF ++ [Sym.sep] ++ encN k ++ [Sym.sep] ++ encMatrix I

/-- The certificate of the recovery hypothesis: comparison solution `O`, a priority map `π` for ties,
the nearest-center assignment `a`, good/bad partition, proxies `φ`. -/
structure Cert (I : RInst) (S : Finset (Fin I.nF)) (μ L₀ : ℚ) where
  O : Finset (Fin I.nF)
  π : Fin I.nF → ℕ
  a : Fin I.nD → Fin I.nF
  good : Finset (Fin I.nF)
  bad : Finset (Fin I.nF)
  φ : Fin I.nF → Fin I.nF
  card_O : O.card = S.card
  π_inj : Set.InjOn π O
  a_mem : ∀ p, a p ∈ O
  a_near : ∀ p, ∀ i ∈ O, I.d (Sum.inl p) (Sum.inr (a p)) ≤ I.d (Sum.inl p) (Sum.inr i)
  a_tie : ∀ p, ∀ i ∈ O, I.d (Sum.inl p) (Sum.inr i) = I.d (Sum.inl p) (Sum.inr (a p)) → π (a p) ≤ π i
  disj : Disjoint good bad
  union : good ∪ bad = O
  φ_inj : Set.InjOn φ good
  φ_mem : ∀ i ∈ good, φ i ∈ S
  P_pos : 0 < ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (a p))
  proxy : ∑ i ∈ good, ∑ p ∈ Finset.univ.filter (fun p => a p = i), I.d (Sum.inl p) (Sum.inr (φ i)) ≤
    (∑ i ∈ good, ∑ p ∈ Finset.univ.filter (fun p => a p = i), I.d (Sum.inl p) (Sum.inr i)) +
      μ * ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (a p))
  bad_small : (bad.card : ℝ) ≤ (L₀ : ℝ) * Real.log (I.nD + I.nF : ℕ)

/-- `P`: the cost of the comparison solution. -/
def Cert.P {I : RInst} {S : Finset (Fin I.nF)} {μ L₀ : ℚ} (C : Cert I S μ L₀) : ℚ :=
  ∑ p : Fin I.nD, I.d (Sum.inl p) (Sum.inr (C.a p))

/-- Theorem ref:recovery. Order: `ε, L₀, Q, μ`, then the algorithm and its polynomial, then the
instance, anchor, `ζ` and certificate. -/
theorem reading_recovery (ε : ℝ) (hε : 0 < ε) (L₀ : ℚ) (hL : 0 < L₀) (Q : Polynomial ℕ)
    (μ : ℚ) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1 / 4) (hμ2 : (μ : ℝ) ≤ ε / 12) :
    ∃ (M : Machine) (P : MvPolynomial (Fin 2) ℕ),
      ∀ (I : RInst) (_ : I.Normalized Q) (S : Finset (Fin I.nF)) (_ : 1 ≤ S.card)
        (ζ : ℚ) (_ : 0 < ζ) (_ : ζ < 1) (C : Cert I S μ L₀),
        ∃ (Sh : (Fin (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) → Bool) → Finset (Fin I.nF))
          (hne : ∀ c, (Sh c).Nonempty),
          (∀ c, M.Outputs (encRec I S μ L₀ ζ ++ coinSym (List.ofFn c)) (encSet (Sh c))
                  (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) ∧
                (Sh c).card ≤ S.card) ∧
          (1 - (ζ : ℝ)) ≤
            ((Finset.univ.filter (fun c => (I.costR (Sh c) (hne c) : ℝ) ≤
                (1 + 2 / Real.exp 1 + ε) * (C.P : ℝ))).card : ℝ) /
              2 ^ (MvPolynomial.eval ![I.N, Nat.clog 2 ⌈ζ⁻¹⌉₊] P) := sorry

/-- Theorem main:theorem (probability and expectation for the same algorithm). -/
theorem reading_global : ∃ σ : ℝ, 0 < σ ∧ ∀ a : ℝ, 0 < a →
    ∃ (M : Machine) (P : Polynomial ℕ),
      ∀ (I : RInst) (k : ℕ) (_ : 1 ≤ k) (_ : 1 ≤ I.nF),
        ∃ (Sc : (Fin (P.eval (encGlobal I k).length) → Bool) → Finset (Fin I.nF))
          (hne : ∀ c, (Sc c).Nonempty),
          (∀ c, M.Outputs (encGlobal I k ++ coinSym (List.ofFn c)) (encSet (Sc c))
                  (P.eval (encGlobal I k).length) ∧ (Sc c).card ≤ k) ∧
          (1 - ((I.nD + I.nF + 2 : ℕ) : ℝ) ^ (-a) ≤
            ((Finset.univ.filter (fun c => (I.costR (Sc c) (hne c) : ℝ) ≤
                (2 - σ) * I.OPTR k)).card : ℝ) / 2 ^ (P.eval (encGlobal I k).length)) ∧
          ((∑ c, (I.costR (Sc c) (hne c) : ℝ)) / 2 ^ (P.eval (encGlobal I k).length) ≤
            (2 - σ) * I.OPTR k) := sorry

end ReaderB

/-
AMBIGUITIES AND CHOICES (reader B, kmedian)

Machine model. `Machine` = Mathlib `FinTM2` + equivalences of the input and output stack alphabets with the
five-letter `Sym` + finiteness of EVERY stack alphabet (`finStacks`). Mathlib's `FinTM2` demands only that the
input stack alphabet is a `Fintype`; but a TM2 statement can push the value of an arbitrary function
`σ → Γ k`, so an infinite work-stack alphabet would let a machine store and compute with unboundedly rich
cells, which is not "an algorithm". `Outputs M w o t` is Mathlib's `TM2OutputsInTime`: halting within at most t
steps with the output stack exactly `o` and every other stack empty (Mathlib's `haltList`). "Polynomial running
time" = a `Polynomial ℕ` evaluated at the input length (the length of the Sym word), chosen after the machine.

Encodings. Natural numbers: binary, little-endian, zero as one digit (so no field is empty). Rationals (only
nonnegative ones occur): reduced numerator, `sep`, denominator, `sep`; this is binary rational encoding, and a
non-reduced pair would change lengths only polynomially. A threshold instance: n and k in binary, the full n×n
distance table of encoded rationals, then indicator words of J and F; every field is delimited so the word is
parsed uniquely (n is known, so the table has n^2 entries). The input length is at least n^2 so a unary versus
binary point count makes no difference. The output set S is the indicator word of length n (n known from the
input), a canonical encoding of a subset of the points.

Threshold instance model. The points are `Fin n` with a PROPER metric (distance zero only on the diagonal);
J and F are arbitrary subsets, so a point can be both client and facility (co-located client and facility, d=0
between them as the same point). Because J and F are sets, two clients cannot share a location; that matches
"a finite set J of clients lying in a common metric space". A pseudometric reading would add multiplicities and
is the recovery paper's model, which I keep separate (`RInst`). Rational distances (type ℚ), nonnegativity follows
from positivity and symmetry/diagonal. `1 ≤ k ≤ |F|` is a field.

d(j,S), cost, OPT. `dS` is defined only for nonempty S via `Finset.inf'` (proof argument, no default).
`OPT` is `sInf` of the set of real costs of nonempty S ⊆ F with |S| ≤ k; the set is nonempty (F has at least
k ≥ 1 elements) and finite (images of finite sets), hence bounded below, so sInf is the minimum; I state this
as `reading_OPT_isLeast`. The empty-client instance is covered: J = ∅ gives cost 0 for every S and OPT = 0, and
the claim reads 0 ≤ 0; nothing special needed. I require the output S to be nonempty and in F: the text's
cost is defined only for nonempty S, and requiring nonemptiness is harmless (F is nonempty), though when J = ∅ it
is slightly stronger than the text.

Theorem thm:main. Quantifier order as printed: ε first (real, fixed), then one machine and one polynomial
(depending on ε), then every instance. Determinism: a single machine run, no coins. "S output" = indicator word.
The existential `∃ S` is harmless: the output word determines S, and the machine's output is a function of the
input; I assert that this function's value satisfies the conditions. cost(S) ≤ (1+2/e+ε)·OPT_k compared in ℝ
with e = Real.exp 1.

Corollary cor:threshold. `Factors` is the set of reals α ≥ 1 for which ONE deterministic polynomial-time machine
returns feasible sets of cost ≤ α·OPT_k on every instance. I restrict to α ≥ 1 (approximation factors); allowing
all reals changes nothing, since an instance with OPT > 0 (two points, one client at distance one from the only
facility) rules out α < 1. Nonempty by Theorem thm:main (1 + 2/e + ε ∈ Factors) and bounded below by 1 by
definition; I state `IsGLB` (the infimum without any junk) and, separately, nonempty ∧ bddBelow ∧ sInf = 1+2/e.
P ≠ NP is `PneNP : {L | InP L} ≠ {L | InNP L}` over languages `Set (List Bool)`. `InP`: a machine and a
polynomial deciding membership, output `[b1]` or `[b0]`; `InNP`: a polytime verifier machine that halts with
`[b1]` or `[b0]` on every (w, c) with |c| ≤ p(|w|), and w ∈ L iff some such certificate is accepted; the verifier
time is q(|w|+|c|+1) which is polynomial in |w| since |c| ≤ p(|w|). These are the standard classes: multi-stack
machines with finite alphabets and polynomial step bounds are polynomially equivalent to single-tape machines
(each TM2 step is a finite statement, constant work), the alphabet Sym ⊃ {b0,b1} with a separator is a
standard pairing. Attainment of the infimum is not stated.

Recovery paper. Instance: client indices Fin nD, facility indices Fin nF, a rational pseudometric on the sum
(zero distance between distinct indices means a shared location, which is the same as a metric on locations plus
maps of D and F into them). N = nD + nF. Normalized: all distinct indices at integer distance in [1, Q(N)] for a
fixed polynomial Q (so no shared locations in the normalized model, as printed). Q is fixed before the algorithm.
Parameters: ε real; L₀ taken RATIONAL because the algorithm is given it (a real L₀ can be replaced by a rational
at least L₀, which only weakens m ≤ L₀ log N to a larger bound but keeps the theorem, with a degree depending on
the fixed constants); μ rational with 0 < μ ≤ min{1/4, ε/12} (the min is written as two hypotheses); ζ ∈ (0,1)
rational. Hypothesis: an existential over the comparison solution is expressed by quantifying universally over a
certificate `C : Cert I S μ L₀` and concluding about the cost P = `C.P` of that certificate's O; this is
logically the printed reading, since the conclusion is about the P of the O whose existence is assumed (the
algorithm is chosen before S and O and does not depend on C). Fixed tie-breaking: an injective-on-O priority
`π` is part of the certificate, and the assignment `a` picks a nearest center with smallest priority; the text's
"fixed priorities" is unspecified, so I allow any, which makes the theorem (weakly) stronger. |O| = h = |S|.
Good/bad partition: disjoint with union O. Proxies: φ injective on good, values in S. P_i, P_g and the proxy
inequality are written with rational sums over clusters C_i = {p | a p = i}; P > 0 is a field. `m ≤ L₀ log N`
with the natural logarithm `Real.log` of the natural number N = nD + nF; N ≥ 1 because |S| ≥ 1 forces a
facility, so `Real.log` is not applied to a nonpositive number (the certificate has O.card = S.card ≥ 1). The
algorithm is given S (indicator), μ, L₀, ζ as binary rationals, not O. Randomness: input word followed by the
coin symbols `c0/c1` of a string of length r = P(N, ⌈log₂-ish⌉) where the second argument is
`Nat.clog 2 ⌈ζ⁻¹⌉₊` (at least 1 since ζ < 1, so ζ⁻¹ > 1 and no junk), polynomial `P : MvPolynomial (Fin 2) ℕ`
in N and that integer logarithm of 1/ζ. The same r bounds the step count (reading a coin takes a step, so coin
string length = time bound is without loss: ignore extra coins). "always" (|Ŝ| ≤ h and Ŝ ⊆ F, F being the
index type): for EVERY coin string the machine halts within r steps with an output word that is the indicator
of a nonempty Ŝ with |Ŝ| ≤ h. The cost bound holds for a fraction ≥ 1 − ζ of coin strings (probability = fraction
of the 2^r strings). Ŝ is required nonempty because the cost is defined only for nonempty sets. The running
time bound is polynomial in N and log(1/ζ) with the polynomial depending on ε, L₀, Q, μ (all fixed before M).
The time of the model counts reading the whole input, whose length is polynomially bounded in N by normalization.

Theorem main:theorem. σ first, absolute; then a > 0 real; then machine and polynomial (depending on a); instance
(general rational pseudometric, any k ≥ 1, at least one facility so a nonempty feasible set exists). `OPTR` is
`sInf` of a nonempty finite set of reals bounded below by 0. Coin string length = time bound = polynomial in the
encoding bit length (polynomial in the bit length of the rational metric input; the polynomial's degree
depends on `a`). Probability bound `1 − (nD+nF+2)^(−a)` with `Real.rpow` of a positive base. The expectation
statement is placed in the SAME existential (same machine, same outputs `Sc c`), which is the text's "the same
algorithm can be chosen"; expectation = average over the 2^r coin strings of the cost of the output.
-/
