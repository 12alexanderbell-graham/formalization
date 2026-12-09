# Addendum for replacement reader B2 (run 2026-12-09T1628Z), committed before the reader runs

Reader B's reading of this family was vacuous (its claim is provable with the zero datum; see the family's
`REFEREE.md`, which you must NOT read). A replacement reader B2 (Sonnet) reads the same `BRIEF.md` and
`sources/excerpts.tex`, writes `runs/2026-12-09T1628Z/O/boltzmann/B2/reading.lean` in `namespace ReaderBzB2`, and
additionally checks two traps that this brief now names for every existential claim:
1. **a.e. equality of a curried function is a.e. in the first variable only.** For `F : Tor → Vel → ℝ`,
   `F₁ =ᵐ[volume] F₂` compares whole velocity profiles for a.e. x. State equality and distinctness of phase-space
   densities on the product (uncurried, `Tor × Vel`, with the product measure).
2. **every test class must contain more than 0.** A class asked to be "independent of v" and "compactly supported in
   v" contains only 0. Check, for each class of tests or renormalizations you define, that a nonzero member exists.
Before replying, try to prove your own `reading_main` with the trivial witness (zero datum, F₁ = 0 and F₂ a function
that is zero almost everywhere on phase space): if that proof seems to go through, your reading is too weak; fix it.
