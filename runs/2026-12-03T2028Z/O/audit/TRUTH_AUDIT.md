# Truth audit of the remaining named bridges of target O (auditor run 2026-12-03T2028Z)

One reader (Opus prover, read-and-judge, no Lean unless a Prop were false), applying run 1628Z's working note
("attack a named bridge Prop before recording it as open"). Judgment, not machine-checked; a second reader is needed
before any of these verdicts is relied on. O133 not audited (run 2026-12-03T2228Z holds it).

| Family | Prop | Verdict | Reason (short) |
|---|---|---|---|
| O131 | `SimB_opt` | TRUE | frozen `Produces` output determined by the halting configuration (`bitSymbol` never blank, deterministic run); `encodeAnswer (some (slots τ))` determines τ (length prefix, prefix-free `encodeNat`); reader B's machine parses, re-encodes, simulates on spare tapes, decodes; ∃ M' uniform in n, E, τ; nothing asked when M does not halt. Not formalizable quickly. |
| O131 | `SimB_dec` | TRUE | same; the two frozen outputs `[false]` and `true :: …` are distinct and mapped to reader B's codes. |
| O130 | `BridgeA_Boundary` | TRUE (standard hyperbolic-geometry facts) | same graph by hypothesis; each reader-A class contains a ray based at 1 (König limit of geodesics, thin triangles); frozen space compact (rays in ∏ closedBall(1, n)); continuous into reader A's `mkOfNhds` topology, which is Hausdorff; compact-to-Hausdorff bijection. Degenerate cases (finite group, ℤ) agree; universes agree. |
| O144 | `LiFractionalBridge` | UNSURE, leaning true | an outside theorem (Li Cor. 3.1 in Park's covering form). Exact LP (`li_lp.py`) on every down-closed family on 1–5 points, p on a 50-point grid, μ_p(A) > 1/2: worst optimal cost ≈ 0.30 < 1/2; extreme A = {∅} costs np/2 < (ln 2)/2. The constant 1/2 at p/2 is not checked against the paper (no web in the prover's brief). |
| O143 | `BridgeA_noConj` | TRUE | frozen `NoConjugatePoints` quantifies over every open interval (not vacuous); reader A's C² complete geodesics and coordinate Jacobi equation (symmetric Γ) are frozen ones on `univ` after smoothness of ODE solutions. |
| O143 | `BridgeA_nonpos` | TRUE | sign conventions checked index by index: both are ⟨R(X,Y)Y,X⟩ with R(X,Y) = ∇_X∇_Y − ∇_Y∇_X − ∇_[X,Y] (a flip would have made it false, e.g. on S³); gluing and chart independence remain. |
| O143 | `BridgeB_noConj` | TRUE | transported metric is an `RMetric`; variation fields of smooth families of complete geodesics are frozen Jacobi fields. |
| O143 | `BridgeB_nonpos` | TRUE | `Gam`, `Riem`, `rm` give ⟨R(X,Y)Y,X⟩, same sign; `extChartAt` charts cover M and curvature is tensorial. |

No Prop found false, so no Lean file.
