# A3 (eth) closure plan: frozen ⇒ readings A, B, C (run 2026-12-10T1628Z)

Readings: `runs/2026-12-10T1228Z/A/eth/{A,B,C}/reading.lean` (brief e.., committed 195e7abd). Frozen statements:
`MainResults.ethIsFalse : ETHIsFalse`, `MainResults.mainTheorem : MainTheorem` (zeta-23-lean 6bb031d7e, `eth/MainResults.lean`).
All three readings looked true given the frozen statements (read by the holder, 16:45Z); none is refuted yet.

Every reading uses Mathlib's `FinTM2`/`TM2OutputsInTime` with its own input encoding, so each closure is
  reader word --(translator, poly time)--> frozen word --(frozen machine)--> frozen output --(output map)--> reader output
composed with `TM2Compose.outputsInTime` (`runs/2026-12-04T0028Z/tm2/Compose.lean`), translators written as
`StackMachine.Spec` (`runs/2026-12-04T0228Z/tm2/StackMachine.lean`).

Frozen-side reductions (semantic, `closure/EthPad.lean`):
- ETH readings: from `ethIsFalse` (s₃ = 0) take `InTime 3 δ'` with δ' < δ; translate to `encClauses 3 φ` (no padding).
- Theorem 2 readings (3-CNF, variables need not occur): `padT φ` = φ on x₀…x_{n−1} plus four fresh variables
  y₀…y₃ forced true by unit clauses and one clause (xᵢ ∨ y₀) per i: all occur, n+4 ≥ 4, ≥ 4 clauses, k = 3, same count.
  Then `mainTheorem` with k = 3: 2^{C·expN 3 (n+4)} = 2^{o(n)} ≤ c_δ 2^{δn}.
- Theorem 1 readings (all variables occur): `pad4 φ` (only the four unit clauses: the extra n clauses of padT would put a
  factor k into the m-exponent), k' = max(1, longest clause), then `mainTheorem` with k'.
- Outputs: frozen `binary (n+4) c`; reader C wants `binary n c` (drop the last 4 bits); A and B want `Nat.bits c`
  (drop trailing zeros); ETH: frozen `[b]`, A and C `[b]`, B `Nat.bits (if b then 1 else 0)`.

Bounds (`closure/EthBounds.lean`): poly(n) ≤ c·2^{δn}; timeMin C 3 m (n+4) ≤ c_δ 2^{δn}; for Theorem 1,
timeMin C k' (m+4) (n+4) + poly(n+m+k') ≤ 2^{C'(E+1)} with E the readers' exponent (min of the n- and m-terms, junk at
n ≤ 2 and m ≤ 1 checked), using m ≤ (2n+1)^{k'} and n ≤ k'm.

Order: (1) EthPad + EthBounds; (2) reader C ETH end to end (C's encoding is the frozen one up to the literal code:
unary n, fixed-width indices; slot 2i+1+b in width size n + 1 is `true :: bits i` or `false :: inc(bits i)`); (3) C's
Theorems 1 and 2 (same translator plus the padding clauses and k'); (4) readers A and B: alphabet front end (6 and 4
symbols → Bool) and binary n → unary n, then into C's format.
