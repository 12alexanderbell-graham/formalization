import Mathlib

/-!
# Reader B: a literal reading of the 3SUM / APSP / Exact Triangle claims

A word RAM is defined from scratch: memory is `ℕ → ℕ`, every cell holds a `w`-bit word
(`w = c * (log₂ n + 1)`, `c` chosen by the algorithm after `ν`), a program is a finite list of
instructions, each instruction is one step and touches at most three cells.
Integers are stored as two's complement words. See the comment block at the end for all choices.
-/

namespace ReaderB3S

/-! ## The machine -/

/-- Word operations (all results reduced to `w` bits by `evalOp`). -/
inductive Op | add | sub | mul | div | mod | band | bor | bxor | shl | shr

/-- Instructions. Direct addresses `d a b` are program constants (fixed, independent of `n`);
indirect addresses are word values. -/
inductive Instr
  | const (d k : ℕ)
  | op (o : Op) (d a b : ℕ)
  | load (d a : ℕ)
  | store (a b : ℕ)
  | jlt (a b t : ℕ)
  | jeq (a b t : ℕ)
  | halt

structure Cfg where
  pc : ℕ
  mem : ℕ → ℕ

/-- Arithmetic on `w`-bit words (division by zero gives 0, `x % 0 = x`, shifts by `≥ w` give 0). -/
def evalOp (w : ℕ) : Op → ℕ → ℕ → ℕ
  | Op.add, x, y => (x + y) % 2 ^ w
  | Op.sub, x, y => (x + 2 ^ w - y) % 2 ^ w
  | Op.mul, x, y => (x * y) % 2 ^ w
  | Op.div, x, y => x / y
  | Op.mod, x, y => x % y
  | Op.band, x, y => x &&& y
  | Op.bor, x, y => x ||| y
  | Op.bxor, x, y => x ^^^ y
  | Op.shl, x, y => (x <<< y) % 2 ^ w
  | Op.shr, x, y => x >>> y

/-- One step; `none` means halted (`halt` instruction or program counter past the end). -/
def step (w : ℕ) (P : List Instr) (s : Cfg) : Option Cfg :=
  match P[s.pc]? with
  | none => none
  | some Instr.halt => none
  | some (Instr.const d k) => some ⟨s.pc + 1, Function.update s.mem d (k % 2 ^ w)⟩
  | some (Instr.op o d a b) =>
      some ⟨s.pc + 1, Function.update s.mem d (evalOp w o (s.mem a) (s.mem b))⟩
  | some (Instr.load d a) => some ⟨s.pc + 1, Function.update s.mem d (s.mem (s.mem a))⟩
  | some (Instr.store a b) => some ⟨s.pc + 1, Function.update s.mem (s.mem a) (s.mem b)⟩
  | some (Instr.jlt a b t) => some ⟨if s.mem a < s.mem b then t else s.pc + 1, s.mem⟩
  | some (Instr.jeq a b t) => some ⟨if s.mem a = s.mem b then t else s.pc + 1, s.mem⟩

/-- Configuration after `t` steps (a halted configuration stays fixed). -/
def runFor (w : ℕ) (P : List Instr) (t : ℕ) (mem : ℕ → ℕ) : Cfg :=
  (fun s => (step w P s).getD s)^[t] ⟨0, mem⟩

/-- Word size: `c * (⌊log₂ n⌋ + 1)` bits, so `n < 2 ^ w`. -/
def wordSize (c n : ℕ) : ℕ := c * (Nat.log 2 n + 1)

/-- Two's complement encoding of an integer in a `w`-bit word. -/
def enc (w : ℕ) (x : ℤ) : ℕ := (x % (2  : ℤ) ^ w).toNat

/-- Memory from a list of words, zero elsewhere. -/
def memOfList (l : List ℕ) : ℕ → ℕ := fun i => l.getD i 0

/-- Row-major listing of an `n × n` integer matrix as words. -/
def flat (w n : ℕ) (f : Fin n → Fin n → ℤ) : List ℕ :=
  (List.finRange n).flatMap fun i => (List.finRange n).map fun j => enc w (f i j)

/-- "A deterministic word-RAM algorithm solves the problem in time `O(n^r)`":
one program `P` and word-size constant `c`, time constant `C` and threshold `N0`, such that on
every valid instance of every size `n` the machine halts with a correct answer, and for `n ≥ N0`
within `C * n ^ r` steps. -/
def Solves (r : ℝ) (Inst : ℕ → Type) (Good : ∀ n, Inst n → Prop)
    (init : ∀ n, ℕ → Inst n → ℕ → ℕ) (ok : ∀ n, ℕ → Inst n → (ℕ → ℕ) → Prop) : Prop :=
  ∃ (P : List Instr) (c : ℕ) (C : ℝ) (N0 : ℕ), 1 ≤ c ∧ 1 ≤ N0 ∧
    ∀ n (I : Inst n), Good n I →
      ∃ t : ℕ,
        step (wordSize c n) P (runFor (wordSize c n) P t (init n (wordSize c n) I)) = none ∧
        ok n (wordSize c n) I (runFor (wordSize c n) P t (init n (wordSize c n) I)).mem ∧
        (N0 ≤ n → (t : ℝ) ≤ C * (n : ℝ) ^ r)

/-! ## 3SUM -/

def ThreeSumInst (n : ℕ) : Type := Fin n → ℤ

def ThreeSumGood (ν : ℕ) (n : ℕ) (a : ThreeSumInst n) : Prop := ∀ i, |a i| ≤ (n : ℤ) ^ ν

def ThreeSumInit (n w : ℕ) (a : ThreeSumInst n) : ℕ → ℕ :=
  memOfList ([0, n] ++ List.ofFn fun i => enc w (a i))

def ThreeSumYes {n : ℕ} (a : ThreeSumInst n) : Prop :=
  ∃ i j k : Fin n, i < j ∧ j < k ∧ a i + a j + a k = 0

def ThreeSumOk (n _w : ℕ) (a : ThreeSumInst n) (m : ℕ → ℕ) : Prop :=
  (ThreeSumYes a → m 0 = 1) ∧ (¬ ThreeSumYes a → m 0 = 0)

/-! ## Exact Triangle -/

def ETInst (n : ℕ) : Type := (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)

/-- components: `w(a,b)`, `w(b,c)`, `w(a,c)`. -/
def ETGood (ν : ℕ) (n : ℕ) (I : ETInst n) : Prop :=
  (∀ i j, |I.1 i j| ≤ (n : ℤ) ^ ν) ∧ (∀ i j, |I.2.1 i j| ≤ (n : ℤ) ^ ν) ∧
    (∀ i j, |I.2.2 i j| ≤ (n : ℤ) ^ ν)

def ETInit (n w : ℕ) (I : ETInst n) : ℕ → ℕ :=
  memOfList ([0, n] ++ flat w n I.1 ++ flat w n I.2.1 ++ flat w n I.2.2)

def ETYes {n : ℕ} (I : ETInst n) : Prop :=
  ∃ a b c : Fin n, I.1 a b + I.2.1 b c + I.2.2 a c = 0

def ETOk (n _w : ℕ) (I : ETInst n) (m : ℕ → ℕ) : Prop :=
  (ETYes I → m 0 = 1) ∧ (¬ ETYes I → m 0 = 0)

/-- `ε_T` -/
noncomputable def epsT : ℝ := 17 / 10000

/-! ## (min,+)-product -/

def MPInst (n : ℕ) : Type := (Fin n → Fin n → ℤ) × (Fin n → Fin n → ℤ)

def MPGood (ν : ℕ) (n : ℕ) (I : MPInst n) : Prop :=
  (∀ i j, |I.1 i j| ≤ (n : ℤ) ^ ν) ∧ (∀ i j, |I.2 i j| ≤ (n : ℤ) ^ ν)

def MPInit (n w : ℕ) (I : MPInst n) : ℕ → ℕ :=
  memOfList ([0, n] ++ flat w n I.1 ++ flat w n I.2)

/-- `D = A ⋆ B`, i.e. `D i j = min_k (A i k + B k j)`, stated without a minimum over a possibly
empty set. -/
def IsMinPlus {n : ℕ} (A B D : Fin n → Fin n → ℤ) : Prop :=
  ∀ i j, (∃ k, D i j = A i k + B k j) ∧ ∀ k, D i j ≤ A i k + B k j

/-- the output matrix is stored row-major from cell `2 + 2 n²`. -/
def MPOk (n w : ℕ) (I : MPInst n) (m : ℕ → ℕ) : Prop :=
  ∃ D : Fin n → Fin n → ℤ, IsMinPlus I.1 I.2 D ∧
    ∀ i j : Fin n, m (2 + 2 * (n * n) + (i.val * n + j.val)) = enc w (D i j)

/-! ## APSP -/

/-- `W i j = some x`: edge `i → j` of weight `x`; `none`: absent edge. -/
def APSPInst (n : ℕ) : Type := Fin n → Fin n → Option ℤ

/-- `Walk W i j t`: a walk (possibly empty) from `i` to `j` of total weight `t`. -/
inductive Walk {n : ℕ} (W : Fin n → Fin n → Option ℤ) : Fin n → Fin n → ℤ → Prop
  | refl (i : Fin n) : Walk W i i 0
  | step {i j k : Fin n} {x t : ℤ} : W i j = some x → Walk W j k t → Walk W i k (x + t)

def NoNegCycle {n : ℕ} (W : Fin n → Fin n → Option ℤ) : Prop :=
  ∀ i t, Walk W i i t → 0 ≤ t

def APSPGood (ν : ℕ) (n : ℕ) (W : APSPInst n) : Prop :=
  NoNegCycle W ∧ ∀ i j x, W i j = some x → |x| ≤ (n : ℤ) ^ ν

/-- first an `n × n` 0/1 presence matrix, then an `n × n` weight matrix (0 where absent). -/
def APSPInit (n w : ℕ) (W : APSPInst n) : ℕ → ℕ :=
  memOfList ([0, n] ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
      if (W i j).isSome then 1 else 0) ++
    ((List.finRange n).flatMap fun i => (List.finRange n).map fun j =>
      enc w ((W i j).getD 0)))

def IsShortest {n : ℕ} (W : APSPInst n) (i j : Fin n) (d : ℤ) : Prop :=
  Walk W i j d ∧ ∀ t, Walk W i j t → d ≤ t

/-- output: reachability flags from cell `2 + 2 n²`, then distances from cell `2 + 3 n²`. -/
def APSPOk (n w : ℕ) (W : APSPInst n) (m : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n,
    ((∃ t, Walk W i j t) → m (2 + 2 * (n * n) + (i.val * n + j.val)) = 1 ∧
      ∃ d, IsShortest W i j d ∧ m (2 + 3 * (n * n) + (i.val * n + j.val)) = enc w d) ∧
    ((¬ ∃ t, Walk W i j t) → m (2 + 2 * (n * n) + (i.val * n + j.val)) = 0)

/-! ## Zero-weight k-clique in a complete k-partite graph -/

/-- `W p q u v` for `p < q`: weight of the edge between vertex `u` of part `p` and vertex `v`
of part `q` (entries with `p ≥ q` are ignored). -/
def KInst (k n : ℕ) : Type := Fin k → Fin k → Fin n → Fin n → ℤ

def KGood (k ν n : ℕ) (W : KInst k n) : Prop :=
  ∀ p q u v, p < q → |W p q u v| ≤ (n : ℤ) ^ ν

/-- after `[0, n]`, the matrices `W p q` for `p < q` in lexicographic order of `(p, q)`. -/
def KInit (k n w : ℕ) (W : KInst k n) : ℕ → ℕ :=
  memOfList ([0, n] ++
    (((List.finRange k).flatMap fun p => (List.finRange k).map fun q => (p, q)).filter
      (fun pq => decide (pq.1 < pq.2))).flatMap fun pq => flat w n (W pq.1 pq.2))

def KYes {k n : ℕ} (W : KInst k n) : Prop :=
  ∃ v : Fin k → Fin n, ∑ p, ∑ q, (if p < q then W p q (v p) (v q) else 0) = 0

def KOk (k n _w : ℕ) (W : KInst k n) (m : ℕ → ℕ) : Prop :=
  (KYes W → m 0 = 1) ∧ (¬ KYes W → m 0 = 0)

/-! ## Claims -/

/-- Theorem 19 (second bound): `O(n^(3 - ε_T))`, every constant `ν ≥ 1`. -/
theorem reading_thm19 :
    ∀ ν : ℕ, 1 ≤ ν → Solves (3 - epsT) ETInst (ETGood ν) ETInit ETOk := sorry

/-- Theorem 22, 3SUM. -/
theorem reading_thm22_3sum :
    ∀ ν : ℕ, Solves ((19992 : ℝ) / 10000) ThreeSumInst (ThreeSumGood ν) ThreeSumInit
      ThreeSumOk := sorry

/-- Theorem 22, (min,+)-product. -/
theorem reading_thm22_minplus :
    ∀ ν : ℕ, Solves ((299942 : ℝ) / 100000) MPInst (MPGood ν) MPInit MPOk := sorry

/-- Theorem 22, APSP. -/
theorem reading_thm22_apsp :
    ∀ ν : ℕ, Solves ((299942 : ℝ) / 100000) APSPInst (APSPGood ν) APSPInit APSPOk := sorry

/-- Corollary 39, zero-weight case. -/
theorem reading_cor39_zero :
    ∀ k : ℕ, 3 ≤ k → ∀ ν : ℕ, 1 ≤ ν →
      Solves ((k : ℝ) - epsT * ((k / 3 : ℕ) : ℝ)) (KInst k) (KGood k ν) (KInit k) (KOk k) := sorry

/-!
## Choices and ambiguities

* Machine: word RAM, memory `ℕ → ℕ` (unbounded array, zero-initialised), program = finite list of
  instructions, one step per instruction. Instructions: constant load, binary word ops
  (add, sub, mul, div, mod, and, or, xor, shl, shr, all reduced mod 2^w), indirect load/store,
  conditional jumps on `<` and `=`, halt. Each touches at most 3 cells. No instruction loops or
  reads more than one word, so no unrealistically strong operation. All cell values stay below
  2^w (inputs are encoded below 2^w, every write is reduced or copies an existing word), so
  addresses reached indirectly are below 2^w = n^O(1): memory is polynomial. Multiplication and
  division of words in one step are standard word-RAM operations (result is a w-bit word).
  The model can read input (indirect load) and compare (jlt/jeq), so it is not too weak.
  Division by 0 returns 0, `x % 0 = x`: constant-time junk, cannot help.
* Word size `w = c * (⌊log₂ n⌋ + 1)`, `c ≥ 1` is chosen by the algorithm, AFTER `ν`
  (algorithm per `ν`: the numbers have about `ν log n` bits, so no single `c` fits all `ν`).
  `n < 2^w` always. Constants `c, C, N0` and the program depend on `ν` (and on `k`).
* Input layout: cell 0 is the output cell (initially 0), cell 1 holds `n`, then the data from
  cell 2. Integers are two's complement mod 2^w (one word each). If `c` is too small the
  encoding loses information, so a correct algorithm must choose `c` large; this only makes the
  claim harder, never easier. 3SUM: the `n` integers. Exact Triangle: three row-major `n × n`
  matrices (AB, BC, AC). (min,+): `A` then `B`. APSP: 0/1 presence matrix then weight matrix.
  k-clique: the matrices `W p q` for `p < q`.
* Output: decision problems: cell 0 holds 1 (yes) or 0 (no). (min,+): `n × n` words from cell
  `2 + 2n²`, row-major, two's complement. APSP: reachability flags (1/0) from `2 + 2n²`, then
  distances (only checked for reachable pairs) from `2 + 3n²`.
  The "∃ D" / "∃ d" forms avoid `min` over empty sets.
* 3SUM: "three of them" read as three distinct positions `i<j<k` (repeats not allowed).
* APSP: absent edge = `none`; self-loops allowed in the instance; "no negative cycles" = every
  closed walk has weight ≥ 0; distance = least weight of a walk (= path under this condition),
  `d(i,i) = 0` through the empty walk.
* Exact Triangle: `ν ≥ 1` natural; a real `ν` is covered by `⌈ν⌉` since `n^ν ≤ n^⌈ν⌉`
  (so real `ν` instances are a subset). Complete tripartite graph with all weights given.
* Time: number of executed non-halt instructions `t`; counting the halt gives `t+1`, absorbed by
  `C`. "O(n^r)": exists `C` and `N0 ≥ 1` such that for `n ≥ N0` time `≤ C n^r`; correctness and
  halting are required for ALL `n` (including 0, 1). Since `N0 ≥ 1`, `0^r` (real power, `0^r = 0`)
  never occurs in a bound; `n=0`,`n=1` only need correctness. `⌊log₂ n⌋` with `Nat.log 2 0 = 0`
  gives `w = c` there, harmless. ℕ subtraction only occurs in `evalOp.sub`, where it is
  `x + 2^w - y` with `y < 2^w`, correct. `k / 3` is natural division = floor, `k ≥ 3` so `≥ 1`.
* Exponents are written as exact fractions: `3 - 17/10000`, `19992/10000`, `299942/100000`;
  real power `Real.rpow` with base `(n : ℝ) ≥ 1` inside the bound.
* Quantifiers: `∀ ν, ∃ program, c, C, N0, ∀ n, ∀ valid instances`. Deterministic: the machine
  semantics has no randomness. Exact Triangle weights are bounded by `n^ν`, `n` = vertices per
  part. APSP: `n` vertices; entries bounded by `n^ν` in absolute value. Distance outputs may
  need `(ν+1) log n` bits, covered by choice of `c`.
* Not modelled: the `log` factors in Theorem 19's first form, the unnumbered `o(1)` forms, the
  search versions. Theorem 22's stated sharp forms with `o(1)` are replaced by the printed
  `O(n^{1.9992})`, `O(n^{2.99942})` (as the task requests).
-/

end ReaderB3S
