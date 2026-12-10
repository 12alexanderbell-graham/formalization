# Reader C, Theorem 2: the translator as three composed machines (run 2026-12-10T1828Z)

Run 1628Z's `ETHC2Closure.C_thm2_of_translator` needs a `Translator`: a FinTM2 mapping reader C's word
`encInst I` to `encInput 3 (padT (toFrozen I))` in K(n+1)^d steps. 1628Z began one large machine
(`ETHC2MachineOpen.lean`, literal phase only). This run splits it into three machines joined by `TM2Compose.comp`,
each with a generic interface, so that two writers can work in parallel and no machine parses clauses twice:

1. `ETHCTrans.tmT` (exists, proved): `encInst I` → `encClauses 3 (toFrozen I)` = 1ⁿ0 ++ slots of width size n + 1.
2. `ETHC2Widen.widenTM` (new): 1ⁿ0 ++ blocks of width size n + 1 → 1³0 1ⁿ⁺⁴0 ++ each block followed by
   size(n+4) − size n zeros. Blocks are not parsed. Equals `encInput 3 (φ.map (List.map liftLit))`, because a slot
   value below 2^(size n + 1) has the same bits at the wider width plus zeros.
3. `ETHC2Gen.genTM` (new): 1³0 1ⁿ⁺⁴0 ++ rest → the same ++ rest ++ `genBits n`, the frozen bits of
   `unitClauses n ++ tautClauses n` at width size(n+4) + 1.

Since `padT φ = φ.map (map liftLit) ++ unitClauses n ++ tautClauses n` and `encInput` is a flatMap over clauses,
the composite outputs `encInput 3 (padT (toFrozen I))`. Assembly (`ETHC2Assemble.lean`): the two encoding identities,
the composite, the time bound, the `Translator` instance, and `C_thm2 : MainTheorem → type_of% reading_thm_2`.
