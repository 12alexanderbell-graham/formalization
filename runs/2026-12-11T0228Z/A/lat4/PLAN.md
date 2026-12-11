# A5 paper 4: plan for the machine closures (readers A and B)

Run 2026-12-11T0228Z. What is done and what is left for `frozen ⇒ reading` on paper 4 (Theorems 1.2, 1.3,
Corollaries 1.4 (a), (b), 8.3; readers A and B; reader C's model is non-uniform, see `runs/2026-12-11T0028Z/A/COMPARISON.md`).

## Done (checked)
- `bridge/` (Closure.Bridge4*, 14 theorems, cold-built at the pin, standard axioms): frozen λ₁, nd_min, LWE test
  advantage, Regev IND-CPA advantage, ⌈log₂ n⌉, k(n), sample count, noise rate = readers A's and B's.
  Translation maps: `testA`/`testB` (a reader's oracle as a frozen `LWETest`), `advA`/`advB` (a reader's acceptance
  function as a frozen adversary). Reader A gets the basis transposed.

## The route for the machine (found this run, not yet used)
The frozen theorems speak of Anthropic's word machine (`PolyOracleProgram`). Anthropic's own proof also proves the
paper-4 theorems for **probabilistic oracle Turing machines**, outside any comparator config but in the project and
kernel-checked like any closure lemma:
- `proof/QL/Consistency/Turing/Papers.lean`: `QL.P04.End.main_turing` (Thm 1.2, time `(n (ln n)^k + |input| + 2)^C`,
  note **ln**, the readers' form), `easy_turing` (Thm 1.3, `(n^k + |input| + 2)^C`), `moduli_turing` (Cor 8.3),
  `polynomialModuli_turing` (abstract), `spp_turing` (Cor 8.4), `implementation_turing` (Prop A.1).
- Model: `QL.OracleTuring k Q` (`proof/QLStatement/Base/Model/Turing.lean`): a `Turing (k+3) Q Bool` with tape 0
  input/output, tape 1 random bits (τ coins drawn up front, `coins τ`), tape 2 queries, a call replaces the query by
  the answer; `Tests c u x 𝒪 Φ`: for every τ ≥ (u + |x| + 2)^c, halts within τ steps for all coins and all answers of
  ≤ 3 bits, and the output law satisfies Φ. Input and queries are `bitsOf` (Anthropic's `Enc`).
- A closure may import these modules (the replay `lake build`s the extras and their imports); trust needs only the
  closure's type to be the reading's type.

So the machine gap for readers A and B is: **one `OracleTuring k Q` (k+3 tapes, coins up front, Anthropic's
encodings) → the reader's machine** (reader A: `POTM`, read-only input tape, ONE work tape, query tape, fresh coin per
`flip`, oracle = independent coin per call with `O.prob`; reader B: `OracleTM` over `Sym`, `pOut` with fuel), with:
1. a multi-tape → one-work-tape simulation (quadratic time), proved step by step;
2. the coin semantics: τ coins up front vs a fresh coin per flip (same law: prove by induction on the run that the
   law of the output is the same; Anthropic's machine reads each random cell at most once per step);
3. the oracle: Anthropic's `StringOracle` obeying `𝒪.spec` with ≤ 3-bit answers vs the reader's `StatelessOracle`
   (probability of accept on the reader's encoding): define the frozen test from the reader's oracle by `testA`
   (done) and show the reader machine's query string is the reader encoding of the same samples (a translator
   `bitsOf (samples) ↦ ReaderLat4A.encSamples` run on the query tape before each call, and the input translator
   `ReaderLat4A.thmInput ↦ bitsOf (x.data, Bᵀ, d)` once at the start); both polynomial time;
4. the 2/3 conventions: frozen yes ⇒ P(some true) ≥ 2/3 and no ∧ Good ⇒ P(some false) ≥ 2/3; readers use the promise
   disjunction (`correctProb`); `x.Good 𝒪` must follow from the reader's advantage hypothesis (check what `Good` is);
5. time: `(n (ln n)^k + |x| + 2)^C` and the translators' polynomial overhead vs reader A's
   `((n (ln n)^k)^C · P(len))` (absorb `|x|` into P, use n (ln n)^k ≥ 1 for n ≥ 3) and reader B's clock.
Corollaries 1.4 (a), (b): no `_turing` version found; the frozen `EncryptionFromGapSVP` (with `PPTInParameter`
adversaries on the word machine) must be met from a reader's adversary machine: a reader-TM → word-machine
simulation (the other direction) plus `advA`/`advB`. Do 1.2/1.3/8.3 first.

## Order
1. Checked this run (reading only): `Numbers.Good 𝒪` (`proof/QLStatement/P04/Main.lean:46`) is
   `1/p ≤ |𝒪.signedAdvantage (lweRounded (k n) m q α) (uniformLaw _)|`, the frozen advantage with acceptance
   `some true`; so with `𝒪 := fun x => (testA O x).map some`, bridge `lwe_A` turns the reader's advantage hypothesis
   into `Good`. `Numbers.Basic`/`Bounded` (`Text/End.lean:41`, `Main.lean:39`) are the frozen `Parameters`
   conditions. The route stands.
2. The general tool (1)+(2): `OracleTuring k Q` → `POTM` with the output law and the step bound; write it as a
   general compiler (any k), test by `#eval` on a 2-tape copy machine before any proof (holder working note on stubs:
   instantiate at k = 0, τ = 0, empty input).
3. Translators (3) as small `POTM`s with proofs; glue per claim.
