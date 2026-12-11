DEFECT FOUND

Hostile referee, run 2026-12-11T0628Z, paper 1 Part 1 definitional bridges (24 theorems, `Bridge1Iface.lean`).

The 24 statements are proved. Each writer module compiled with no `sorry` or `axiom`. `Bridge1Final.lean` restates
the Iface text verbatim (checked by diff) but has no olean yet. One bridge rests on a hypothesis that reader B's own
1.4(c) does not provide. Corollary 1.5 also has a ∀/∃ difference that no bridge can close. So the claim "frozen, A and B
agree on every mathematical object of the six claims, as these 24 theorems show" is false as stated.

## Defects

**D1. `samples_B` assumes that reader B's 1.4(c) never fails, but reader B does not require it.**
`Bridge1Iface.lean:105` (`hp : ∑' n, p n = 1`) and `Bridge1Defs.lean:20-22` (`pushB … | none => 0`).
- Reader B's 1.4(c) (`B/reading.lean:479-480`) only requires `tvd (lawOf A inp (decRatVec m)) (gaussLaw …) ≤ ε`. The
  `none` value collects crashes and undecodable outputs and is counted in the distance (B's comment, l.614-615).
- Unlike B's 1.4(b), 1.4(d) and Corollary 1.5, B's 1.4(c) has no clause saying the output is always decodable.
- So B accepts a law with failure mass `δ ≤ ε`. Example: `L none = ε` and `L (some y) = (1-ε) D y` gives `tvd = ε`.
- The frozen `Samples` requires `probability univ = 1` (`Common/Lattices.lean:332`), so it rejects every such law.
  Reader A rejects it too, through `AlwaysOutput` (`A/reading.lean:585-586`).
- `pushB` puts mass 0 on `none` by definition, and `hp` excludes the rest. So `samples_B` proves only frozen ⇒ B on
  1.4(c). It never compares B's law when `L none > 0`.
- Effect: reader B's 1.4(c) is strictly weaker than the frozen 1.4(c) and reader A's. This is a reading gap that the
  bridge's hypothesis hides; it is not a proof gap.
- Lean check (compiled, standard axioms only): `/tmp/claude-0/-home-claude-formalization/72e9e15a-ce65-5ef0-a5e8-b484c188d150/scratchpad/Ref1.lean`
  (module `Scratch.Ref1`). It proves `tvd_failure_mixture`: for any `q` with `q none = 0` and total mass 1, the law
  (`ε` on `none`, `(1-ε)·q` elsewhere) has `ReaderLat1B.tvd ≤ ε`. It also checks `pushB G p none = 0` (rfl) and
  `P univ ≠ 1 → ¬ Samples D ε P`.
- `hp` is fine everywhere else:
  - frozen side: it follows from `Samples` itself;
  - reader A, 1.4(c) and 1.5: it follows from `AlwaysOutput` and `haltProb = 1`;
  - reader B, Corollary 1.5: it follows from `massOut (¬ decodable) = 0` (l.528-529) and `StepsAtMost`.
- Fix:
  - a statement-level fix needs a ruling on whether B's 1.4(c) misreads "returns an element of Λ♯";
  - alternatively, generalise `pushB` to put mass `1 - ∑ p` on `none` and state the one-way implication honestly.

**D2. Corollary 1.5: the advice quantifier cannot be bridged (∀/∃ structure).**
- Frozen (`Notions.lean:329-331`):
  - `A₀` is Las Vegas with `good χ := IsShortDualSet G χ ∧ bitSize χ ≤ (64κ)^C`;
  - `A₁` must work for every χ with `IsShortDualSet G χ`.
- Readers (`A/reading.lean:636-653`, `B/reading.lean:519-538`):
  - `A₀` has no correctness predicate on its output, only a length bound;
  - `A₁` must work only for advice strings in the support of `A₀`.
- Frozen ⇒ readers (take adv = the encoding of χ). The converse fails: a reader pair may use advice that is not a
  full-rank short dual set, or may work only on `A₀`'s own outputs.
- The frozen object `IsShortDualSet G χ` as a property of the advice has no counterpart in A or B.
- PartOne's docstring (l.25-26) presents this as the intended reading, not as a departure. The print (excerpt
  l.306-313) states no property of χ. This is a strengthening relative to both readers and needs a ruling.

## Checks that found no defect
- **Hypotheses used by the bridges.** Each one is available wherever its bridge is used.
  - `hG`: from `IsGramMatrix`, `IsPosDefQ` (via `gram_A`) or `IntGram` (via `gram_B`).
  - `1 ≤ m`: in every claim.
  - `0 < ε`: in 1.4(b)-(d) and 1.5, on all three sides.
  - `hS`: frozen gets it from `IsWideEnough`, the readers from `IsSigma ∧ WidthCond` or `GaussOK`, via `width_A/B`.
  - `hp`: see D1.
- **Junk values.**
  - `dist_*`: `√x < 1/2 ↔ x < 1/4` holds for all real x, so there is no hypothesis to check.
  - `famNorm` over `Fin 0`: excluded by `hm`.
  - `sSup ∅` in `maxEig`, `spectrum` or `lamMax`: does not arise under `IsSigma`/`SigmaOK`. Both sides would agree
    on it anyway.
  - `width_*` with `ε ≤ 0`: same junk on both sides, and never used there.
  - `Rat.num` in `dualCoords`: applied only to `dualVector G n`, where `coords_A` shows the value is the integer.
  - ENNReal `x/0` in `discGauss`, and the real tsum in `gaussLaw`: finite and nonzero under `hS`; the writer proved
    summability.
  - `(Σ.map ℝ)⁻¹ = (Σ⁻¹).map ℝ`: holds unconditionally.
- **`probOf`.**
  - The frozen `Returns` passes `S ↦ outputWeight (∃ y ∈ S, Says r y)`.
  - `Enc (Fin m → ℤ)` is injective and `prefixCode` is prefix-free (`BinaryTree.eq_of_prefixCode_append`), so each
    result says at most one `y`. The set function is therefore `probOf p` for a finitely supported `p`.
  - This step is not bridged; it belongs to the machine step.
- **`pushA`.**
  - Reader A's 1.4(c) law is `y ↦ [y ∈ Λ♯]·outProb(encVQ y)`. Its 1.5 law is `y ↦ [y ∈ Λ♯]·outProb(encVZ(dualCoords y))`.
  - Both have `pushA` shape by `dual_A`, `dualInj` and `coords_A`. That shape is derivable but not stated as a bridge.
- **`decRatVec`.** B's 1.4(c) decoder accepts unreduced fractions. `lawOf` sums the preimages, so the `some`-part is
  `pushB`-shaped. Only the `none` part fails (D1).

## Coverage table (frozen object vs reader A / B)

| Claim | Object | Status |
|---|---|---|
| 1.1 | hypothesis `∃B unit, G = BᵀB` vs A `∃U, IsUnit det U, UᵀGU=1` / B `∃V unit, VᵀGV=1` | `iso_A`, `iso_B` |
| 1.1 | output `IsUnit U ∧ UᵀGU=1` | B identical; A `isoOut_A` |
| all | `m ≥ 1`, `0<ε≤1/2`, `t`/`c` rational, `ε : ℚ` | syntactically identical |
| all | `T(m,β)` formula | `time_A`, `time_B` (β = 64κ). C ∈ ℕ vs ℝ: judgment J3 |
| 1.4 | `IsGramMatrix` vs `IsPosDefQ`/`IntGram` | `gram_A`, `gram_B` |
| 1.4(a) | output `IsShortDualSet G X` (integers `b(y,e_i)`) vs full-rank set in Λ♯, norm ≤ 12m (rational coordinates) | `short_A/B`. Correspondence X ↔ χ via `dual_A/B` (onto) + `dualInj` |
| 1.4(b)-(d) | input set X/χ | same as above |
| 1.4(b) | acceptable outputs `{o \| ∀ v∈o, sqd<1/4}` | `dist_A/B`. `none`/point encodings (A `[false]`/`true::`, B `[0]`/`1::`) NOT covered (machine) |
| 1.4(b) | uniqueness clause; `1-ε ≤ P{some v}` | `dist_*` + identical shape (A conditions on ∃v, which is equivalent). ENNReal vs ℝ arithmetic: machine |
| 1.4(b) | frozen qubits ≤ T (not in print or readers) | NOT covered (frozen-only, stronger) |
| 1.4(c), 1.5 | (Width) + Σ b-symmetric positive definite | `width_A/B` |
| 1.4(c), 1.5 | discrete Gaussian, statistical distance ≤ ε | `samples_A`; `samples_B` valid for 1.5 only. **B 1.4(c): NOT covered (D1)** |
| 1.4(c) | "returns an element of Λ♯" (always) | frozen `univ = 1`, A `AlwaysOutput`; **B: absent (D1)** |
| 1.4(d) | ok: summands, unimodular, pairwise orthogonal | `summands_A/B` |
| 1.4(d) | good: exactly the indecomposable unimodular summands | `allSummands_A/B` |
| 1.4(d) | probability of good ≥ 1-ε (A: ∑ over L; B: massOut) | NOT covered (machine). The predicate is covered |
| 1.5 | `A₀` correctness `IsShortDualSet G χ` | **NOT covered: frozen-only (D2)** |
| 1.5 | `bitSize χ ≤ (64κ)^C`; `P{bitSize y ≤ (64κ₀)^C} = 1` vs `Cp β^dp` / `k β^k` | NOT covered (encoding/machine) |
| 1.5 | output written as integers `b(y,e_i)` | A `coords_A` (+ `dual_A`, `dualInj`); B `decPairing_B` |
| 1.5 | "conditionally on χ and all earlier executions" | frozen: docstring only; A: vacuous by A.9; B: product law, reduces to one-run law if `joint hist ≠ ⊤` (needs massOut ≤ 1, a machine fact). NOT covered |
| 1.5 | advice not counted (`ReturnsWithAdvice` κ₀) vs β bounding (G, Σ, c, ε) | NOT covered (machine) |
| all | Las Vegas / worst-case steps / qubit counts / encodings | NOT covered (deliberately deferred to the machine step) |

## Judgment items (no bridge can settle them)
- **J1 (= D2).** Corollary 1.5: the frozen `∀ χ, IsShortDualSet G χ → …` with a correctness predicate on `A₀`, against
  the readers' `∀ adv ∈ supp(A₀)` with no predicate. Frozen is strictly stronger.
- **J2 (= D1).** B's 1.4(c) allows a failure mass ≤ ε, counted in the distance. Frozen and A forbid it.
- **J3.** Constants: frozen `C : ℕ`; A `CT : ℝ, 0 < CT`; B `C : ℝ` unrestricted. Equivalent via `⌈C⌉` because β ≥ 1
  makes the bound monotone in C. That step is not in any bridge.
- **J4.** Frozen 1.4(b) also bounds qubits by T. The print and both readers do not. Frozen is stronger and harmless
  if true.
- **J5.** Reader A's Corollary 1.5 uses one β for both (a) and (b). Its `A₀` bound therefore only applies for β ≥
  |G| + |Σ, c, ε| of some valid call, which is weaker than the print's (a) by a polynomial factor. Frozen and B use the
  Gram size. This is size accounting, for the machine step.
- **J6.** Frozen programs are told κ; reader programs are never told β. This is for the machine step.
