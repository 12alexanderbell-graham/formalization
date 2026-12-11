import Mathlib

open scoped BigOperators
open Filter

namespace ReaderLat4B

/-! ## Alphabet and input encoding -/

/-- Tape alphabet: bits, a separator, a minus sign, and the blank. -/
inductive Sym | zero | one | sep | neg | blank
  deriving DecidableEq

instance : Inhabited Sym := ⟨Sym.blank⟩

/-- Natural number in binary, most significant bit first; `0` is `[zero]`. -/
def encNat (n : ℕ) : List Sym :=
  if n = 0 then [Sym.zero]
  else (Nat.bits n).reverse.map (fun b => if b then Sym.one else Sym.zero)

/-- A natural number followed by a separator. -/
def encNatS (n : ℕ) : List Sym := encNat n ++ [Sym.sep]

/-- Integer: optional `neg`, then absolute value in binary. -/
def encInt (z : ℤ) : List Sym :=
  (if z < 0 then [Sym.neg] else []) ++ encNat z.natAbs

/-- Rational as a reduced fraction numerator/denominator, each followed by a separator. -/
def encRat (r : ℚ) : List Sym := encInt r.num ++ [Sym.sep] ++ encNatS r.den

/-- The input word of a GapSVP instance: header integers, header rationals, then the `n × n`
basis matrix (basis vectors are the columns) entry by entry in row-major order. -/
def encGap {n : ℕ} (hdr : List ℕ) (rats : List ℚ) (B : Matrix (Fin n) (Fin n) ℚ) : List Sym :=
  hdr.flatMap encNatS ++ rats.flatMap encRat ++
    (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => encRat (B i j)))

/-! ## Probabilistic oracle Turing machines -/

inductive Mv | left | right | stay

def Mv.val : Mv → ℤ
  | .left => -1
  | .right => 1
  | .stay => 0

/-- What the machine does in one step, as a function of its state and the three scanned symbols
(input tape, work tape, query tape). -/
inductive Action (Q : Type)
  | halt (out : Bool)
  | step (q' : Q) (wrW wrQ : Sym) (mI mW mQ : Mv)
  | flip (k : Bool → Q)
  | ask (k : Bool → Q)

/-- A probabilistic oracle Turing machine: finite state set, read-only two-way input tape, two-way
work tape, two-way query tape; `flip` reads a fresh independent uniform random bit; `ask` sends the
query-tape word (cells `0,1,…` up to the first blank) to the oracle, receives one bit, blanks the
query tape and resets its head to cell 0. -/
structure OracleTM where
  Q : Type
  [fin : Fintype Q]
  init : Q
  δ : Q → Sym → Sym → Sym → Action Q

structure Cfg (Q : Type) where
  st : Q
  ip : ℤ
  work : ℤ → Sym
  wp : ℤ
  qt : ℤ → Sym
  qp : ℤ

def inputTape (w : List Sym) (i : ℤ) : Sym :=
  if 0 ≤ i ∧ i < w.length then w.getD i.toNat Sym.blank else Sym.blank

/-- Word on a tape from cell 0 up to (excluding) the first blank cell. -/
noncomputable def wordFrom (t : ℤ → Sym) : List Sym :=
  (List.range (sInf {i : ℕ | t (i : ℤ) = Sym.blank})).map (fun i => t (i : ℤ))

def initCfg (M : OracleTM) : Cfg M.Q :=
  { st := M.init, ip := 0, work := fun _ => Sym.blank, wp := 0, qt := fun _ => Sym.blank, qp := 0 }

inductive Next (Q : Type)
  | halted (b : Bool)
  | det (c : Cfg Q)
  | coin (f : Bool → Cfg Q)
  | ask (u : List Sym) (f : Bool → Cfg Q)

noncomputable def next (M : OracleTM) (w : List Sym) (c : Cfg M.Q) : Next M.Q :=
  match M.δ c.st (inputTape w c.ip) (c.work c.wp) (c.qt c.qp) with
  | .halt b => .halted b
  | .step q' a b mi mw mq =>
      .det { st := q', ip := c.ip + mi.val, work := Function.update c.work c.wp a,
             wp := c.wp + mw.val, qt := Function.update c.qt c.qp b, qp := c.qp + mq.val }
  | .flip k => .coin (fun b => { c with st := k b })
  | .ask k => .ask (wordFrom c.qt)
      (fun b => { c with st := k b, qt := fun _ => Sym.blank, qp := 0 })

/-- Every branch (every random bit sequence, every sequence of oracle answers) halts within `f`
further steps. -/
noncomputable def haltsBy (M : OracleTM) (w : List Sym) : ℕ → Cfg M.Q → Prop
  | 0, c => match next M w c with
      | .halted _ => True
      | _ => False
  | f + 1, c => match next M w c with
      | .halted _ => True
      | .det c' => haltsBy M w f c'
      | .coin g => haltsBy M w f (g true) ∧ haltsBy M w f (g false)
      | .ask _ g => haltsBy M w f (g true) ∧ haltsBy M w f (g false)

/-- Probability, over the random bits and the oracle's independent coins, that the machine halts
within `f` further steps with output `target`. An `ask u` node gives answer `true` with probability
`O u`, independently of everything else. -/
noncomputable def pOut (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (target : Bool) :
    ℕ → Cfg M.Q → ℝ
  | 0, c => match next M w c with
      | .halted b => if b = target then 1 else 0
      | _ => 0
  | f + 1, c => match next M w c with
      | .halted b => if b = target then 1 else 0
      | .det c' => pOut M w O target f c'
      | .coin g => (pOut M w O target f (g true) + pOut M w O target f (g false)) / 2
      | .ask u g => O u * pOut M w O target f (g true) + (1 - O u) * pOut M w O target f (g false)

/-- Worst-case running time at most `T` steps on input `w` (for every oracle and every coins). -/
noncomputable def RunsWithin (M : OracleTM) (w : List Sym) (T : ℕ) : Prop :=
  haltsBy M w T (initCfg M)

noncomputable def pAcc (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (T : ℕ) (b : Bool) : ℝ :=
  pOut M w O b T (initCfg M)

/-- A stateless oracle: acceptance probability depending on the query word only. -/
structure StatelessOracle where
  acc : List Sym → ℝ
  nonneg : ∀ u, 0 ≤ acc u
  le_one : ∀ u, acc u ≤ 1

/-- The oracle that always rejects (used to run machines that have no oracle). -/
def noOracle : List Sym → ℝ := fun _ => 0

open Classical in
/-- Probability of the correct answer, given which alternative is correct (`yes` = first). -/
noncomputable def pCorrect (M : OracleTM) (w : List Sym) (O : List Sym → ℝ) (T : ℕ) (yes : Prop) :
    ℝ :=
  if yes then pAcc M w O T true else pAcc M w O T false

/-! ## Deterministic polynomial-time computation (for Corollary 8.3) -/

noncomputable def detRun (M : OracleTM) (w : List Sym) : ℕ → Option (Cfg M.Q)
  | 0 => some (initCfg M)
  | f + 1 => match detRun M w f with
      | none => none
      | some c => match next M w c with
          | .det c' => some c'
          | .halted _ => some c
          | _ => none

/-- Output of a deterministic run: the work-tape word if the machine has halted within `f` steps
without ever flipping a coin or asking the oracle. -/
noncomputable def detOutput (M : OracleTM) (w : List Sym) (f : ℕ) : Option (List Sym) :=
  match detRun M w f with
  | none => none
  | some c => match next M w c with
      | .halted _ => some (wordFrom c.work)
      | _ => none

/-! ## Lattices -/

/-- The lattice generated by the columns of `B`. -/
def latticeSet {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : Set (Fin n → ℚ) :=
  {v | ∃ z : Fin n → ℤ, v = B.mulVec (fun i => ((z i : ℤ) : ℚ))}

noncomputable def normR {n : ℕ} (v : Fin n → ℚ) : ℝ :=
  Real.sqrt (∑ i, (((v i : ℚ)) : ℝ) ^ 2)

/-- First minimum λ₁. -/
noncomputable def lam1 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  sInf {r | ∃ v ∈ latticeSet B, v ≠ 0 ∧ r = normR v}

def gram {n r : ℕ} (u : Fin r → Fin n → ℚ) : Matrix (Fin r) (Fin r) ℚ :=
  Matrix.of fun i j => ∑ t, u i t * u j t

/-- Normalized determinant `det(U)^{1/rk U}` of the lattice with basis `u`. -/
noncomputable def ndOf {n r : ℕ} (u : Fin r → Fin n → ℚ) : ℝ :=
  (Real.sqrt (((gram u).det : ℚ) : ℝ)) ^ ((1 : ℝ) / (r : ℝ))

/-- ndmin(L): minimum of nd(U) over nonzero sublattices U of all ranks. -/
noncomputable def ndmin {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) : ℝ :=
  sInf {x | ∃ (r : ℕ) (u : Fin r → Fin n → ℚ), 0 < r ∧ (∀ i, u i ∈ latticeSet B) ∧
    LinearIndependent ℚ u ∧ x = ndOf u}

/-! ## LWE -/

/-- Probability that the continuous Gaussian of width `s` (density `exp(-π x²/s²)/s`) rounds to the
integer `j`; ties (measure zero) are irrelevant. -/
noncomputable def gaussRound (s : ℝ) (j : ℤ) : ℝ :=
  ∫ x in ((j : ℝ) - 1 / 2)..((j : ℝ) + 1 / 2), Real.exp (-Real.pi * x ^ 2 / s ^ 2) / s

/-- Probability that the rounded Gaussian error is congruent to `r` modulo `q`. -/
noncomputable def errWeight (q : ℕ) (s : ℝ) (r : ℕ) : ℝ :=
  ∑' t : ℤ, gaussRound s ((r : ℤ) + t * q)

/-- Encoding of `m` pairs `(a_i, b_i)`. -/
def encSamples (m n' : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) : List Sym :=
  (List.finRange m).flatMap fun i =>
    ((List.finRange n').flatMap (fun j => encNatS (A i j))) ++ encNatS (b i)

/-- Expected acceptance on `m` LWE samples with uniform common secret, uniform `a_i`, and errors
rounded Gaussians of width `s`, taken modulo `q`. -/
noncomputable def lweExp (n' m q : ℕ) (s : ℝ) (O : List Sym → ℝ) : ℝ :=
  (1 / (q : ℝ) ^ n') * ∑ sec : Fin n' → Fin q,
    (1 / (q : ℝ) ^ (m * n')) * ∑ A : Fin m → Fin n' → Fin q, ∑ e : Fin m → Fin q,
      (∏ i, errWeight q s (e i)) *
        O (encSamples m n' (fun i j => (A i j : ℕ))
            (fun i => ((∑ j, (A i j : ℕ) * (sec j : ℕ)) + (e i : ℕ)) % q))

noncomputable def uniExp (n' m q : ℕ) (O : List Sym → ℝ) : ℝ :=
  (1 / (q : ℝ) ^ (m * (n' + 1))) * ∑ A : Fin m → Fin n' → Fin q, ∑ b : Fin m → Fin q,
    O (encSamples m n' (fun i j => (A i j : ℕ)) (fun i => (b i : ℕ)))

/-- Advantage of an oracle on LWE_{n',m,q,α}: width of the Gaussian is `α q`. -/
noncomputable def lweAdvantage (O : List Sym → ℝ) (n' m q : ℕ) (α : ℝ) : ℝ :=
  |lweExp n' m q (α * q) O - uniExp n' m q O|

/-! ## Regev's scheme -/

def regevM (n k : ℕ) : ℕ := (k * n + 1) * n + 2 * n

/-- `α = 1/(8 ⌈log₂ n⌉ √m)`. -/
noncomputable def regevAlpha (n k : ℕ) : ℝ :=
  1 / (8 * (Nat.clog 2 n : ℝ) * Real.sqrt (regevM n k))

/-- Input word given to an adversary: `n`, `k`, public key (m pairs), ciphertext (vector, scalar). -/
def encRegev (n k m n' : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) (u : Fin n' → ℕ) (v : ℕ) :
    List Sym :=
  encNatS n ++ encNatS k ++ encSamples m n' A b ++
    (List.finRange n').flatMap (fun j => encNatS (u j)) ++ encNatS v

/-- Expected acceptance of a distinguisher `acc` on (public key, encryption of bit `μ`), for the
scheme of Definition 8.1 in dimension `kn`, modulus `2^n`. -/
noncomputable def regevExp (acc : List Sym → ℝ) (n k μ : ℕ) : ℝ :=
  let n' := k * n
  let q : ℕ := 2 ^ n
  let m := regevM n k
  let s := regevAlpha n k * q
  (1 / (q : ℝ) ^ n') * ∑ sec : Fin n' → Fin q,
    (1 / (q : ℝ) ^ (m * n')) * ∑ A : Fin m → Fin n' → Fin q, ∑ e : Fin m → Fin q,
      (∏ i, errWeight q s (e i)) *
        ((1 / (2 : ℝ) ^ m) * ∑ S : Fin m → Bool,
          let b : Fin m → ℕ := fun i => ((∑ j, (A i j : ℕ) * (sec j : ℕ)) + (e i : ℕ)) % q
          acc (encRegev n k m n' (fun i j => (A i j : ℕ)) b
            (fun j => (∑ i, if S i then (A i j : ℕ) else 0) % q)
            ((μ * (q / 2) + ∑ i, if S i then b i else 0) % q)))

/-- IND-CPA advantage: |Pr[accept | μ=0] − Pr[accept | μ=1]|. -/
noncomputable def regevAdvantage (acc : List Sym → ℝ) (n k : ℕ) : ℝ :=
  |regevExp acc n k 0 - regevExp acc n k 1|

/-- A probabilistic polynomial-time adversary: a machine (never given an oracle), with a clock
`a · |w|^e` valid on every input word; its acceptance probability on `w` is the probability
of output `true`. -/
structure PPTAdversary where
  M : OracleTM
  a : ℕ
  e : ℕ
  clock : ∀ w : List Sym, RunsWithin M w (a * w.length ^ e)

noncomputable def PPTAdversary.acc (A : PPTAdversary) : List Sym → ℝ :=
  fun w => pAcc A.M w noOracle (A.a * w.length ^ A.e) true

/-- `k = k(n)` largest with `⌈log₂ n⌉^k ≤ n^{c₀}` (the search is bounded by `n^{c₀} ≥ k`). -/
def kmax (c₀ n : ℕ) : ℕ := Nat.findGreatest (fun k => Nat.clog 2 n ^ k ≤ n ^ c₀) (n ^ c₀)

/-- Without oracle: on every rank-`n` instance, the machine runs within `a·|w|^e` and solves
GapSVP_γ with probability ≥ 2/3. -/
noncomputable def GapSolverAt (M : OracleTM) (a e n : ℕ) (γ : ℝ) : Prop :=
  ∀ (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ), B.det ≠ 0 → 0 < d →
    RunsWithin M (encGap [n] [d] B) (a * (encGap [n] [d] B).length ^ e) ∧
    ((lam1 B ≤ (d : ℝ) ∨ γ * (d : ℝ) < lam1 B) →
      2 / 3 ≤ pCorrect M (encGap [n] [d] B) noOracle (a * (encGap [n] [d] B).length ^ e)
        (lam1 B ≤ (d : ℝ)))

/-- Theorem 1.2. -/
theorem reading_thm_1_2 (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log (Real.log n))
        let γ : ℝ := C * Real.sqrt k * n * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := ((n : ℝ) * (Real.log n) ^ k) ^ C * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((lam1 B ≤ (d : ℝ) ∨ γ * (d : ℝ) < lam1 B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (lam1 B ≤ (d : ℝ))) := by
  sorry

/-- Theorem 1.3. -/
theorem reading_thm_1_3 (c : ℝ) (hc : 1 ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∃ (M : OracleTM) (a e : ℕ),
      ∀ (n k m p q : ℕ) (α2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ) (O : StatelessOracle),
        3 ≤ n → 2 ≤ q → 1 ≤ k → 1 ≤ m → 1 ≤ p → 0 < α2 → α2 < 1 →
        (k : ℝ) ≤ (n : ℝ) ^ c → (m : ℝ) ≤ (n : ℝ) ^ c → (p : ℝ) ≤ (n : ℝ) ^ c →
        1 / Real.sqrt (α2 : ℝ) ≤ (n : ℝ) ^ c →
        (2 : ℝ) ^ ((n : ℝ) / 2) ≤ Real.sqrt (α2 : ℝ) * q →
        B.det ≠ 0 → 0 < d →
        1 / (p : ℝ) ≤ lweAdvantage O.acc (k * n) m q (Real.sqrt (α2 : ℝ)) →
        let w := encGap [n, k, m, p, q] [α2, d] B
        let T₀ : ℝ := Real.log n + Real.sqrt ((k : ℝ) * Real.log n)
        let γ : ℝ := C * Real.sqrt ((k : ℝ) * n) * T₀ * (T₀ / Real.sqrt (α2 : ℝ)) ^ ((1 : ℝ) / k)
        let τ : ℝ := (n : ℝ) ^ (C * k) * ((a : ℝ) * (w.length : ℝ) ^ e)
        RunsWithin M w ⌊τ⌋₊ ∧
          ((ndmin B ≤ (d : ℝ) ∨ γ * (d : ℝ) < ndmin B) →
            2 / 3 ≤ pCorrect M w O.acc ⌊τ⌋₊ (ndmin B ≤ (d : ℝ))) := by
  sorry

/-- Corollary 1.4(a). -/
theorem reading_cor_1_4a (c : ℝ) (hc : 1 ≤ c) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : PPTAdversary,
      {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n k}.Infinite →
      ∃ (M : OracleTM) (a e : ℕ),
        {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n k ∧
          ¬ GapSolverAt M a e n
            (C * (n : ℝ) ^ ((1 : ℝ) + 1 / k) * (Real.log n) ^ ((1 : ℝ) + 2 / k))}.Finite := by
  sorry

/-- Corollary 1.4(b). -/
theorem reading_cor_1_4b (c : ℝ) (hc : 1 ≤ c) (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ A : PPTAdversary,
      {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n (kmax c₀ n)}.Infinite →
      ∃ (M : OracleTM) (a e : ℕ),
        {n : ℕ | 4 ≤ n ∧ (n : ℝ) ^ (-c) ≤ regevAdvantage A.acc n (kmax c₀ n) ∧
          ¬ GapSolverAt M a e n
            (C * (n : ℝ) * (Real.log n) ^ ((3 : ℝ) / 2 + 1 / c₀))}.Finite := by
  sorry

/-- The machine `M` computes, in polynomial time with input `n` in unary, `(q', m', β²)`. -/
def PolyTimeComputable (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ) : Prop :=
  ∃ (M : OracleTM) (a e : ℕ), ∀ n : ℕ,
    detOutput M (List.replicate n Sym.one) (a * (n + 1) ^ e) =
      some (encNatS (q' n) ++ encNatS (m' n) ++ encRat (β2 n))

/-- Corollary 8.3. -/
theorem reading_cor_8_3 (c c' : ℝ) (hc : 0 < c) (hc' : 0 ≤ c') (c₀ : ℕ) (hc₀ : 1 ≤ c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ),
      (∀ᶠ n in atTop, 0 < q' n ∧ q' n ≤ 2 ^ n ∧ 0 < m' n ∧ (m' n : ℝ) ≤ (n : ℝ) ^ c' ∧
        0 < β2 n ∧ β2 n < 1 ∧ (n : ℝ) ^ (-c) ≤ Real.sqrt (β2 n : ℝ) ∧
        2 * Real.sqrt ((n : ℝ) * (((kmax c₀ n + 3) * n : ℕ) : ℝ)) ≤
          Real.sqrt (β2 n : ℝ) * q' n) →
      PolyTimeComputable q' m' β2 →
      ∃ (M : OracleTM) (a e N : ℕ), ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d : ℚ)
          (O : StatelessOracle), B.det ≠ 0 → 0 < d →
        RunsWithin M (encGap [n] [d] B) (a * (encGap [n] [d] B).length ^ e) ∧
        (N ≤ n →
          (n : ℝ) ^ (-c') ≤ lweAdvantage O.acc ((kmax c₀ n + 3) * n) (m' n) (q' n)
              (Real.sqrt (β2 n : ℝ)) →
          let γ : ℝ := C * n * (Real.log n) ^ ((3 : ℝ) / 2 + (1 + c) / c₀)
          (lam1 B ≤ (d : ℝ) ∨ γ * (d : ℝ) < lam1 B) →
            2 / 3 ≤ pCorrect M (encGap [n] [d] B) O.acc
              (a * (encGap [n] [d] B).length ^ e) (lam1 B ≤ (d : ℝ))) := by
  sorry

end ReaderLat4B

/-!
## Ambiguities and choices (reader B)

MACHINE. Own multi-tape model: read-only two-way input tape, two-way work tape, two-way query tape,
finite state set, one symbol read per tape per step, one cell written per tape per step, heads move
by at most 1. Random bits: a `flip` step reads one fresh independent uniform bit (equivalent to a
one-way random tape read once per cell). `ask`: one step; the query is the query-tape word from cell 0
to the first blank, the tape is then blanked and its head reset (standard convention). Blanking is
free but the query had to be written cell by cell, so query length <= time already spent; so the
oracle call does not hide work. Nothing does unbounded arithmetic in one step. Not so weak: input is
readable by moving the head, queries can be written. Output: `halt true` = first alternative
(lambda_1 <= d / ndmin <= d / "YES"), `halt false` = second.

ORACLE/PROBABILITY. Stateless oracle = function from words to [0,1]; at each `ask` the answer is an
independent coin of that probability (so the same query asked twice gets independent answers).
`pOut` computes the probability by recursion over the finite computation tree: no measure theory;
the oracle coins and the random bits are independent. The oracle is quantified inside the claim
(after the machine), and the probability is over bits and oracle coins only.

TIME. Worst case over all random bits AND all oracle answers (for any query, both answers are
considered), hence independent of the oracle; it is stronger than expected time. `RunsWithin M w T`:
every branch halts within T steps (halting is not a step). Real bounds are floored. Probabilities
use fuel T, equal to the time bound; since all branches halt within T this is the output probability.
"in time (n(ln n)^k)^C times a polynomial in the bit length": the polynomial is `a * |w|^e` with
a, e natural numbers chosen right after c (together with C and the machine), before n, k, m, p,
q, alpha, the lattice, d and the oracle. Bit length = length of the word (each symbol is O(1) bits).
Any polynomial is bounded by such a term since |w| >= 1. If the polynomial were allowed to depend on
the instance the time claim would be void, so this is the only sensible reading.

INPUT ENCODING. Naturals in binary (msb first, 0 = "0") each followed by a separator; rationals as
reduced num/den (sign symbol for negatives); alpha is given by the rational alpha^2 (`α2`),
alpha = sqrt alpha^2; header n,k,m,p,q, then alpha^2, d, then basis matrix row-major (columns are
basis vectors). The machine receives the parameters n,k,m,p,q,alpha^2 as input (the oracle is not
told them). For 1.4 / 8.3 the input is n, d, basis.

GapSVP. Instances: n×n rational matrix with det != 0 (full-rank basis), rational d > 0.
`Solves`: running time within bound for every such input, and on inputs satisfying the promise
(lambda_1 <= d or lambda_1 > gamma d) the probability that the output equals
[lambda_1 <= d] is >= 2/3. If both alternatives hold (gamma < 1) only "yes" is demanded
(otherwise the claim would be unsatisfiable; irrelevant for gamma >= 1). Off the promise: no
requirement on the output, but the time bound still holds. C > 0 is real (a number); a larger C
is a weaker claim, so no cheating; C also serves as time exponent as in the paper (same C).
Real exponents use rpow: `(n:ℝ)^c`, `(T0/α)^((1:ℝ)/k)`, `n^(C*k)`.

LATTICES. lambda_1 = sInf of norms of nonzero lattice vectors (positive, attained for full rank, so
no junk). nd(U) via Gram determinant of an independent family u in L (any sublattice has such a
basis); ndmin = sInf over all ranks r >= 1 and all independent r-families in L. Gram det > 0 so
sqrt is genuine; rpow exponent 1/r with real division.

LWE. Samples encoded as the list a_i entries then b_i, each a binary natural < q with separator.
Rounded Gaussian: density exp(-pi x^2/s^2)/s, s = alpha q, probability of integer j =
integral over [j-1/2, j+1/2]; ties have measure zero so the rounding rule is irrelevant. Error mod q
= sum over translates (`tsum`; summable for s>0). Expectations are finite sums over Fin q vectors
(s, a_i) and error residues. Advantage = |E_LWE - E_unif| of the oracle's acceptance probability on
the encoded sample word. Malformed words: oracle arbitrary (any value in [0,1]); the claims quantify
over all oracles. Wrong junk: q >= 2 is assumed in 1.2/1.3 (Fin q otherwise degenerate).

JUNK. n >= 3 in 1.2/1.3: ln n >= ln 3 > 1, ln ln n > 0, T0 > 0, sqrt arguments positive,
alpha in (0,1) so alpha^2 > 0 and sqrt fine, division by alpha safe. k >= 1 so 1/k fine (real
division, never ℕ division). n >= 4 in Cor 1.4: clog 2 n >= 2 > 0, ln n > 1. `Nat.clog 2 n` = ceil log_2 n.
kmax uses `Nat.findGreatest` bounded by n^c0 (valid since k <= 2^k <= n^c0), is >= 1 for n >= 4. In
the encryption `q / 2` is floor(q/2) (natural division intended). 2^(n/2) is rpow with real n/2.
Hypotheses k,m,p,1/alpha <= n^c with real c >= 1 (c real as printed).

COROLLARY 1.4. Order: forall c (and k resp. c0), exists C, forall adversary (machine + clock),
infinitely many n with advantage >= n^(-c) -> exists algorithm (machine, poly clock a,e uniform in
n) such that all but finitely many such n are "solved": the machine takes basis and d in rank n, on
promise instances answers right w.p. >= 2/3. C chosen before the adversary (paper: C depends on c, k
or c0 only). The algorithm depends on the adversary. Adversary: machine without oracle (run with the
always-reject oracle), clock a*|w|^e valid on ALL words; input word: n, k, public key, ciphertext;
acceptance = outputs true; advantage = |Pr[acc|mu=0] - Pr[acc|mu=1]| with s, a_i, rounded
Gaussian errors, subset S (uniform over 2^m) all averaged. The scheme parameters: q = 2^n, n' = k n,
m = (kn+1)n + 2n, alpha = 1/(8 ceil(log2 n) sqrt m). (a): k fixed; factor C n^(1+1/k)(ln n)^(1+2/k).
(b): k = kmax c0 n; factor C n (ln n)^(3/2+1/c0). "Polynomial-time algorithm": same clock form
a*|w|^e over its input word. The adversary's polynomial clock in its own input length is not
required to be polynomial in n beyond that (the input includes the key). Lemma 8.2's reduction is
not part of the statement.

COROLLARY 8.3. Sequences q', m', beta^2 as functions of n; hypotheses only eventually (hence
`∀ᶠ`), beta = sqrt(beta^2), n' = (kmax n + 3) n. "Computed from n in polynomial time": by a
deterministic machine (no flip/ask) with n given in UNARY (binary would make q' <= 2^n impossible
to write), clock a(n+1)^e, output on work tape from cell 0 = q', m', beta^2 encoded; required for
all n (finitely many exceptions are equivalent). Conclusion order: forall c,c',c0 exists C (depends
on them only), forall sequences ..., exists machine, clock, threshold N, forall n, instance, oracle:
time bound for ALL inputs (also n < N), and for n >= N with oracle advantage >= n^(-c') the
promise answer is right w.p. >= 2/3 within gamma = C n (ln n)^(3/2+(1+c)/c0). The machine may
depend on the sequences (it can compute them from n). The reduction of the proof, which uses the
oracle through random maps, is not part of the statement; only the claim.

NOT STATED. The remark that for lambda_1 <= d the output is right w.p. 2/3 for every stateless
oracle (Theorem 7.15(a)) and Corollary 8.4 are not among the five claims.
-/
