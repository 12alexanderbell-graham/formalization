import Readings.matchings
import ComparatorChallenges.MatchingFPRAS

/-!
# Closure (family matchings): FPRAS readings against `OAI.MatchingFPRAS.thm_main`

Links:
* `ReaderC.reading_fpras`: gap proved, the reading is false (`gap_C_fpras`). Its input encoding `encIn` and
  output encoding `encQ` are universally quantified parameters. With `encQ` constant, the zero clause (every run
  outputting `encQ Zh` on a graph with `Z = 0` has `Zh = 0`) is violated by `Zh = 1` on the edgeless graph on one
  vertex, whatever the machine.
* `ReaderA.reading_fpras_main`, `ReaderB.reading_fpras`: open, at the level of the claim they say what the frozen
  `MainStatement` says (one uniform machine, all coin strings halt within the bound with a nonnegative rational,
  zero on every coin string when `Z = 0`, success fraction at least `1 - δ`, bound polynomial in the input length,
  `ε⁻¹`, `log δ⁻¹`; reader A uses the natural `Real.log`, reader B `Nat.clog 2 ⌈δ⁻¹⌉₊` as the frozen one, both
  equivalent up to constants because `δ < 1/2`). Named bridges:
  - (F1, count) `ReaderA.Zcount G = OAI.MatchingFPRAS.Z G'` (and the same for `ReaderB.Z`), `G'` the
    `GraphInput` with edges the pairs `(i, j)`, `i < j`, `G.Adj i j`: a bijection `Sym2` edge sets to
    increasing pairs.
  - (F2, machine model) a frozen `RandomMachine` (Post-Turing tape, one fresh fair bit per tick, exactly
    `timeBound` ticks, output on the tape right of the head) is simulated by a `FinTM2` with all alphabets finite
    reading the coins from its input stack after the instance (reader A: `coinInput`, separator `none`; reader B:
    coins after the instance as `c0`/`c1`), with polynomial overhead, extra coins ignored (the success fraction
    is unchanged because the event depends on the first `timeBound` coins only).
  - (F3, encodings) polynomial-time translators between the readers' encodings (reader A: adjacency matrix and
    self-delimiting binary over `Bool`; reader B: `ε`, `δ` first, edge list over `Sym`) and the frozen
    `encodeInput`, and from `encodeRat` on the frozen tape to the readers' `encRat` / `encQ` on the output
    stack (both reduced fractions, so the value is unchanged).
Findings on the frozen statement: the encodings `encodeNat`, `encodeRat`, `encodeInput` are injective (binary
digits `1`, `2`, delimiter `3`, no blank symbol inside, so `ListBlank.mk` loses nothing); the time bound is
`C (L + ⌈ε⁻¹⌉ + clog₂⌈δ⁻¹⌉ + 1)^d` with no junk for `0 < ε`, `0 < δ`; the graph is the explicit sparse edge list
with binary `n`, so a graph with many isolated vertices has short input (the algorithm must answer `0` then, which
is easy); no vacuity.
-/

namespace ClosureMatchingsFPRAS

theorem Zc_bot : ReaderC.Zc (⊥ : SimpleGraph (Fin 1)) = 0 := by
  have h : {M : Finset (Sym2 (Fin 1)) | ReaderC.IsPMS ⊥ M} = ∅ := by
    ext M
    simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hE, hv⟩
    obtain ⟨e, ⟨he, -⟩, -⟩ := hv 0
    simpa using hE e he
  unfold ReaderC.Zc
  rw [h, Set.ncard_empty]

theorem gap_C_fpras : ¬ (type_of% @ReaderC.reading_fpras) := by
  intro h
  obtain ⟨A, p, q, hA⟩ := h (fun _ _ _ _ => []) (fun _ => [])
  obtain ⟨h1, h2, -⟩ := hA 1 ⊥ (1 / 2) (1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨Zh, -, hrun⟩ := h1 (fun _ => false)
  have := h2 (fun _ => false) 1 hrun Zc_bot
  norm_num at this

end ClosureMatchingsFPRAS

#print axioms ClosureMatchingsFPRAS.gap_C_fpras
