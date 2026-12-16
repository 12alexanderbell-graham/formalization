Now: done; lock released at the end of the run; O-curveapprox replay with reader B's closures dispatched (49830785012), queued behind the old shard runs.

# Run 2026-12-16T1427Z (scheduled)

Role: lock holder from 14:29Z (no lock held at start; 1227Z released at 13:21Z). Environment: repository reachable
(add_repo not offered; the session clone was on a stale detached head, local `main` reset to origin/main, nothing
local lost: shallow clone); fresh container: elan installed, OpenAI's release at d8a83e95f (`/home/claude/ext/oai`),
pin environment with `pin_env.sh` (`/home/claude/pin`, Lean 4.34.1, Mathlib d13f23b, about 6 min); 2 cores, 7 GB.
CI: no external.yml run queued since 09:19Z has started; the runners are held by the leanchecker shards of
O-schanuel (49720307510, 49735692389) and O-fourexp (49735790674) dispatched before 4a210089. Cancelling
49735692389 was refused by the environment (auto mode); not retried, not worked around.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). The gap
that kept two of three blind readings of O175 (OpenAI's curve-period claims) from being checked against the frozen
statement is closed for reader B: reader B's field of curve periods is proved inside OpenAI's frozen field, and
three of reader B's claims now follow from the frozen statements in Lean.

**What can a scientist now trust without checking it themselves, that they could not before?** That OpenAI's frozen
statements on the irrationality exponent, polynomial approximation and simultaneous approximation of real curve
periods cover the claims also under a second, independent reading of "curve" (zero sets in ℂⁿ with a Jacobian
condition, not smooth algebras): if the frozen theorems hold, so do reader B's statements (local at the pin, standard
axioms; CI pending).

**Weakest unchecked step:** all closures of this run are local only (CI queued behind the shard backlog); reader C
(the third reading, which admits non-reduced points) is not yet connected; reader B's integer subspace claim rests on
an unproved (true, classical) lemma about p-adic absolute values on ℚ̄.

## What we did
1. **O175 reader B: F_B ≤ frozen F** (`O/curveperiods/closure/`, standard axioms each, recompiled here):
   - `AlgPoint.lean` (written here): a solution z of a square polynomial system over K with nonzero Jacobian
     determinant has algebraic coordinates: in E = K(z), the universal derivation kills every zⱼ (the Jacobian is
     invertible), so Ω[E/K] = 0, E/K is formally unramified and essentially of finite type, hence separable
     (Mathlib `Algebra.FormallyUnramified.isSeparable`).
   - `Local.lean` (writer W1, 11 min): at a point of B's curve with a nonzero chart minor, the chart's zero set is a
     holomorphic graph over the free coordinate (inverse function theorem over ℂ); B's `AccPt` condition and the
     identity theorem put the whole graph germ inside B's curve; a Gaussian-rational value of the free coordinate gives
     an algebraic point; `exists_alg_path` returns a C¹ path inside the curve, within ε, to it.
   - `Cover.lean` (W3, 4 min): Jacobian rank N−1 ⇒ a nonzero (N−1)-minor omitting one column; Lebesgue partition.
   - `Words.lean` (W2, 2 min): word series with the deconcatenation product, associativity, Chen over many cuts,
     telescoping `P(k−1)⋯P(0) = d(k)·a(k−1)⋯a(0)·d̄(0)` when every detour cancels.
   - `PathsBase.lean`, `PathsConc.lean` (W4, W5, 7 min each, against a compiled skeleton): truncated letters and
     their integrability, restriction, constant paths, reversal, threefold concatenation, `S_conc3`, `S_rev_cancel`.
   - `AssemblyB.lean` (written here): `period_mem`, `F_le`. Each piece δᵢ⁻¹γᵢδᵢ₊₁ lies in one chart with algebraic
     endpoints, so the 1227Z `period_mem_of_chart` applies; the telescoping identity gives the path's series.
2. **Reader B's claims** (`ApproxB.lean`, W6, 3 min): `irr_closes_B`, `poly_closes_B`, `sim_closes_B`, standard
   axioms. `SubspaceB.lean` (W8): `subint_closes_B` proved except `abv_eq_norm_embedding` (every absolute value on ℚ̄
   extending |·|_p is ‖ι(·)‖ for an embedding ι : ℚ̄ → ℂ_p); reader B quantifies over all such absolute values, the
   frozen statement over coefficients in `PadicAlgCl p`. Not in any replay line. `AssemblyBSub.lean`,
   `SingleChartBSub.lean`: copies against `CurvePeriodSubspace`, which redeclares `curvePeriodField`.
   Line O-curveapprox extended with every B closure module; run 49830785012 (expected: match, axioms, nanoda,
   leanchecker; coverage 6/15 on the approximation challenge: A and B claims 1-3).
3. **CI read:** O-padiclog coverage-only 49767138775: 21/24 (claim 8 open for all readers, as O171 records);
   O-flt 49768212891: the three FLT readings closed (O163 unchanged); O-heckeartin 49773085405: 5/9 (the 0827Z state;
   1027Z's 9/9 re-check 49786553423 still queued). Nothing else finished.
4. **Annex LIV:** `scripts/external/writer_check.sh` (parallel-safe writer compiles, module staging), PROMPT working
   note. Experiment: the next run with writers uses it unchanged; check that no compile is OOM-killed.

## Not done / next
Reader C (same route; drop zero-dimensional components first), `abv_eq_norm_embedding`, reader A claim 5; the
STATE backlog of CI reads.
