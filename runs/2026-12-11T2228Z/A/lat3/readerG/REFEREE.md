# Referee report: reader G on Theorem C (paper 3), run 2026-12-11T2228Z

Verdict: defective (the algorithm hypothesis is ill-typed — `Turing.TM2ComputableInPolyTime` takes two `FinEncoding (List Bool)` arguments, not `id : List Bool → List Bool`, so `reading_thm_C` as written does not elaborate; the mathematical content is otherwise faithful)

Sources: excerpt pp. 12-24 = paper pp. 12-24 (Preliminaries), excerpt pp. 19-20 = paper pp. 53-54.
Theorem C is on **p. 54**, not p. 53 (the reading's docstrings say "p. 53" three times; Theorem B is on
p. 53). Cosmetic, but it is a wrong citation in the file.

## Table

| Object | Paper (p./line) | Reading | Verdict |
|---|---|---|---|
| constant `C`, quantifier | p. 54 Thm C l. 1-2 "There are an absolute constant `C` and a classical polynomial-time algorithm"; p. 12 l. 4-6 "The letter `C` denotes a positive constant, which may be different at each occurrence, **except within a statement that asserts the existence of such a constant `C`**; it is absolute unless a dependence on parameters is stated" | `∃ C : ℝ, 0 < C ∧ …`, one `C` at every occurrence, before `N,k,q,α,γ,ε,d,s,κ` | MATCHES |
| machine model | p. 54 l. 2 "a classical polynomial-time algorithm", one for all parameters | `∃ f : List Bool → List Bool, Nonempty (Turing.TM2ComputableInPolyTime id id f)` | **DIFFERS** (ill-typed, see R1) |
| determinism / randomness | p. 54 l. 13-14: probability is "over the instance and `z_1,…,z_N`" — no coins named; but p. 15 §1.4 l. 1 "The algorithms of our theorems use uniform random bits" | deterministic `f` | DIFFERS, reading stronger, **Underspecified** (R2) |
| "polynomial time", time & size measure | p. 12 l. 19-20 "The bit length of a rational number, vector or matrix, or of a list of these, is the number of bits of its binary encoding"; p. 13 §1.2 l. 6-8 "polynomial in the bit lengths of the instance and of the parameters of the problem" | `time : Polynomial ℕ` evaluated at the length of the input bit list; 2 bits per symbol | MATCHES (constant factor only) |
| what the algorithm is given | p. 54 l. 12 "Given the instance and `z_1,…,z_N`"; instance = `(a_i,b_i)_{i≤N}` (p. 19 Def. 3.1(a) l. 1-2) | `k,N,q`, `A`, the truncated `b_i` as reduced rationals, `z`; no `α,γ,ε,C,d` | DIFFERS, reading stronger, **Underspecified** (R3) |
| output | p. 54 l. 12-13 "the algorithm finds the secret" | `f input = encSecret s`, canonical code of `s ∈ (Fin q)^k` | MATCHES |
| numeric hypotheses | p. 54 l. 3-7: `N ≥ C`, `1 ≤ k ≤ (3/4)N`, `q ≥ 2` integers, `q^{k/N} ≥ C√N`, `log q ≤ 2^N`, `α > 0`, `γ ≥ 1`, `ε ∈ (0,1)`, `1/α ≥ Cγ√(N ln(N/ε)) q^{k/N}`; p. 12 l. 4 "log = log₂ and ln = log_e" | same list, `Real.logb 2 q ≤ 2^N`, `Real.log (N/ε)` inside the root, rpow `(q:ℝ)^((k:ℝ)/N)` | MATCHES |
| LWE instance and its law | p. 19 Def. 3.1(a) l. 1-3: `m` independent samples, `a_i` uniform, `b_i = ⟨a_i,s⟩/q + e_i mod 1`, `e_i ∼ ν_ς` independent of `a_i`; p. 14 l. 46-p. 15 l. 2 and p. 20 l. 12-13: `ν_ς` has density `ς^{-1}ρ_ς`, standard deviation `ς/√(2π)` | `A` uniform on `(Fin q)^{k×N}` (weight `1/card`), `e ∼ (gaussianReal 0 (α²/2π))^{⊗N}`, `bVal = trunc d (⟨a_i,s⟩/q + e_i)` with `Int.fract` for `mod 1` | MATCHES |
| truncation | p. 54 l. 9 "the numbers `b_i` are truncated to at least `log(CN/α)` binary digits"; p. 19 Def. 3.1(a) l. 5-6 "The numbers `b_i ∈ [0,1)` are truncated to a fixed number of binary digits" | `∀ d : ℕ, Real.logb 2 (C*N/α) ≤ d`, one `d` for all `i`, floor to a multiple of `2^{-d}` | MATCHES |
| SIVP_γ solution | p. 54 l. 10-11 "a solution of SIVP_γ for the q-ary lattice `Λ⊥(A) = {z ∈ ℤ^N : Az = 0}`"; p. 14 Def. 1.3 l. 1-6 and bullet 2 "SIVP_γ asks for `n` linearly independent vectors of `L` of norm at most `γλ_n(L)`"; p. 12 l. 1 Euclidean norm | `N` lattice vectors, `LinearIndependent ℝ`, `∀ r ∈ S, ‖z_i‖ ≤ γr` in place of `γ·sInf S` | MATCHES |
| conditional independence | p. 54 l. 11-12 "`(z_1,…,z_N)` is conditionally independent of the errors of the instance given `A`" | `κ : A → PMF ((ℤ^N)^N)`, product of `κ A` and `ν_α^{⊗N}` given `A`, support ⊆ SIVP_γ solutions | MATCHES |
| secret | p. 54 l. 8 "with an arbitrary secret" | `∀ s : Fin k → Fin q`, `κ` chosen after `s` | MATCHES |
| failure probability and its space | p. 54 l. 13-14 "except with probability `ε + 2^{-N/8}` over the instance and `z_1,…,z_N`"; p. 12 l. 23-24 "An assertion holds *except with probability p* if it holds with probability at least `1 − p`" | `failProb ≤ ENNReal.ofReal (ε + 2^{-N/8})`, average over `A`, then `z ∼ κ A`, then measure of the set of `e` | MATCHES (`≤`, not `<`) |

## Reasons for the DIFFERS rows

**R1 (fatal, Translation/mechanical).** Mathlib's `Turing.TM2ComputableInPolyTime` has signature
`(ea : FinEncoding α) (eb : FinEncoding β) (f : α → β)`; `Computability.FinEncoding` is a structure
(`Γ`, `encode`, `decode`, `decode_encode`, `ΓFin`) with no coercion from functions. Passing
`(id : List Bool → List Bool)` for `ea` and `eb` is a type mismatch, so the `Nonempty …` conjunct —
the entire content of "classical polynomial-time algorithm" — does not elaborate and the theorem
states nothing. The *intent* is right and is the right intent: `FinTM2` is a fixed finite object
(finite stack set, finite alphabets, finite state set), existentially quantified before `N,k,q`, so
the reading does not smuggle in a non-uniform family, and `time.eval (ea.encode a).length` is a
single polynomial in the input bit length, which is the paper's measure (p. 12 l. 19-20, p. 13
§1.2 l. 6-8). The repair is one line: supply the `FinEncoding (List Bool)` with `Γ = Bool`,
`encode = id`, `decode = some` in place of each `id`. Not verified by compilation (the brief limits
me to the source and the reading); the signature is quoted from Mathlib as I know it.

**R2 (Underspecified, reading stronger).** Theorem C names the probability space explicitly — "over
the instance and `z_1,…,z_N`" (p. 54 l. 13-14) — which excludes internal coins, so a deterministic
`f` is the literal reading and the stronger claim; the proof's algorithm (Peikert inversion + Babai
rounding, p. 54 l. 16-18) is deterministic. Countervailing: p. 15 §1.4 l. 1 "The algorithms of our
theorems use uniform random bits". Text allows both; the reading takes the stronger side.

**R3 (Underspecified, reading stronger).** The reading hands the machine only `k,N,q,A,b,z` — no
`α`, no `γ`, no `ε`, no digit count `d`, and the `b_i` as reduced rationals (`ℚ.num`, `ℚ.den`), so
the input length carries no trace of `d`. That is the literal "Given the instance and `z_1,…,z_N`"
and is the stronger claim on both counts (less information, and a shorter input, hence a smaller
polynomial time budget). `q` must be supplied even though Def. 3.1(a) makes it a subscript rather
than part of the instance, since `A` and the answer `s ∈ ℤ_q^k` are meaningless without it; p. 13
§1.2 l. 6-8 treats "the parameters of the problem" as available, so this is harmless. Note the
reading also takes "the errors" to be the real `e_i ∼ ν_α` of Def. 3.1(a) p. 19 l. 2-3, not their
classes mod 1; conditional independence from the real `e` implies it for `e mod 1`, so this is the
stronger hypothesis, i.e. the weaker (safe) side of the claim. Literal and correct.

## Checks the brief asked for, with no finding

* **No junk values.** `sInf` is avoided: `λ_N` is replaced by `∀ r, (∃ N independent lattice vectors
  of norm ≤ r) → ‖z_i‖ ≤ γr`, which for `γ ≥ 1 > 0` is equivalent to `‖z_i‖ ≤ γ λ_N(Λ⊥(A))` because
  the set is nonempty (`q·e_1,…,q·e_N ∈ Λ⊥(A)`, p. 14 l. 8 "A lattice that contains `qℤ^m` … is
  called a q-ary lattice") and the successive minima are attained. `Real.sqrt`, `Real.log`,
  `Real.logb`, rpow are applied only to positive arguments (`N ≥ C > 0`, `q ≥ 2`, `N/ε > 1`),
  `(Fintype.card …)⁻¹` is a positive finite `ENNReal`, `nu α` has positive variance so `toNNReal`
  does not clamp and `gaussianReal` is not the degenerate Dirac, and `2^d ≠ 0` in `trunc`.
* **Measurability.** The failure set `{e | f (encInput … (bVal d A s e) …) ≠ encSecret s}` is a
  countable union of preimages of the countably many values of `bVal`, each a finite product of
  intervals, hence measurable; and in any case Mathlib's `μ s` is the outer measure, so the bound
  being asserted is `≥` the true probability — the safe direction.
* **Satisfiability.** All hypotheses are jointly satisfiable (e.g. `k = ⌊N/2⌋`, `q ≈ C²N`, `γ = 1`,
  `ε = 1/2`, `α` small, `d = ⌈log₂(CN/α)⌉`, `κ A = PMF.pure` of a minimal independent family), so
  the statement is not vacuous.
* **Joint law.** `(ℤ^N)^N` is countable and the `A`-space finite with every atom of positive mass,
  so "`κ : A → PMF`, product with `ν_α^{⊗N}` given `A`" is not a restriction: it is exactly the
  general law with `A` uniform, `e ∼ ν_α^{⊗N}` independent of `A` (Def. 3.1(a) p. 19 l. 1-3) and
  `z ⊥ e | A` (p. 54 l. 11-12). The failure probability is over `(A, z, e)` and over nothing else,
  as printed.
* **`C` is one constant**, as p. 12 l. 4-6 requires inside a statement that asserts its existence;
  every hypothesis is monotone in `C`, so nothing turns on this.

## The brief's last question: is `d` given to the algorithm?

**Only the `b_i` as numbers; the text does not hand over `d`.** Theorem C says "Given the instance
and `z_1,…,z_N`" (p. 54 l. 12), and the instance is defined as the `m` samples `(a_i,b_i)` (p. 19
Def. 3.1(a) l. 1-2), where the digit count is explicitly *not* part of the data: "The numbers
`b_i ∈ [0,1)` are truncated to a fixed number of binary digits; **this truncation is omitted from
the notation**" (p. 19 Def. 3.1(a) l. 5-6). That the paper does hand a digit count to an algorithm
when it means to is visible one page later, in the one place where it does: "A solver or
distinguisher that is given to one of our algorithms may read any number of binary digits of the
numbers `b_i`; **this number** and a bit that indicates whether the circuit is a solver or a
distinguisher **are given to the algorithm** together with the circuit" (p. 20 Def. 3.1(b) l. 4-7).
No such provision appears in Theorem C, whose algorithm receives no circuit.

The text does leave room for the other reading, since p. 12 l. 19-20 fixes only that bit length is
"the number of bits of its binary encoding" without fixing *which* binary encoding a truncated
`b_i ∈ [0,1)` has — a `d`-digit string would make `d` readable from the input and would also enlarge
the time budget to poly(`Nd`). So: **Underspecified**. Of the two, **"only the `b_i` as numbers" is
the stronger claim**, and it is the one the reading takes: it implies the `d`-digit-string version
(convert the `d`-digit strings to reduced rationals in time poly in the longer input, then run the
same machine), whereas the converse fails, since the `d`-digit form gives strictly more information
and strictly more time. It is also believable: the algorithm of the proof (Peikert inversion with
the SIVP solution as trapdoor, Babai rounding against the dual basis of `z_1,…,z_N`, p. 54 l. 16-18)
uses the `b_i` only as numbers; `d` enters the *proof*, through `log(CN/α)`, not the algorithm.

## Orchestrator's check of point 1 (run 2026-12-11T2228Z, after the referee returned)

Point 1 is false at this pin. Mathlib d13f23b declares `structure TM2ComputableInPolyTime {α β αΓ βΓ : Type}
(ea : α → List αΓ) (eb : β → List βΓ) (f : α → β)` (`Mathlib/Computability/TuringMachine/Computable.lean:179`):
the encodings are functions, so `id` elaborates, and the reading compiles (`lake env lean` in `/home/claude/pin-lat`:
only the `sorry` warning on line 121). Anthropic's own `ConsistencyDefs/Turing.lean:22` uses the same form. With
point 1 removed, the referee's table has no Translation error: points 2 and 3 are Underspecified and make reader G's
claim stronger than the text forces. So reader G's reading is taken as weight-bearing, and stronger than reader F's on
one point: the digit count `d` is not in its input (referee: Def. 3.1(a), p. 19, "this truncation is omitted from the
notation"; Theorem C gives the algorithm "the instance", with no provision like Def. 3.1(b)'s for solvers).
