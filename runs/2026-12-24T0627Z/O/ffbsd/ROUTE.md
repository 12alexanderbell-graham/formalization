# O176 FunctionFieldBSD: route after run 2026-12-24T0627Z

Continues `runs/2026-12-24T0427Z/O/ffbsd/ROUTE.md`. All new Lean in `analytic/` (standard axioms, `axioms.txt`; local
compile at OpenAI's pin against the O-ffbsd-b build of 51499885691; CI coverage-only 51531590083 at fdcbf684).

Done this run:

* **Analytic part of rank and leading claims** (`Half.lean`, Mathlib only, general): `FFBSDHalf.transfer`: order and
  leading limit at `s = 1` of a meromorphic continuation do not depend on the half-plane of agreement.
  `LRank.lean`: **`FFBSDLRank.order_and_leading`**: from `TheoremA.functionBSD`, EVERY meromorphic `f` agreeing with
  OpenAI's Euler product `∏' v, (atShift v.q (P v) s)⁻¹` on ANY half-plane has order `BSD.rank` at 1 and limit
  `BSD.formula` for every dual, height, regulator, Néron model.
* **Rank split** (`RankSplit.lean`): `FFBSDRankSplit.rank_iff`: reader B's rank claim ⟺ (order from some half-plane)
  ∧ (a continuation agreeing on `3/2 < Re s` exists). The second is Weil's bound; referee (`referee/REFEREE.md`): it is
  background, the readers A/B existential form is a brief-caused Translation defect; reader C's universal rank claim
  and reader B's leading claim are faithful on this point; OpenAI's statement says the same as the textbook here.
* **Kummer comparison** (`Kappa.lean`): `FFBSDKappa.kappa_bijective`: OpenAI's untwisted `FFPoly.Kummer.rational`
  (`Dual V_ℓ(A(bar K Kv)) → cohomQ (geom A Kv) ℓ 1`) is bijective for every abelian variety over every field
  (`geom_eq`: the base change is `LocalPoly.geom` by `rfl`).

Next, in order:

1. **Galois equivariance of κ** for `LocalPoly.semi A σ` (σ : `Gal Kv`): `FFPoly.Deck.cl_pull D' D f u v hp hf χ`
   holds for ANY scheme maps `u v`; take `D = D' = FFPoly.division a hn` (deck group `torsion G.ratPt n`, covering
   `[n]`), `u = v = semi σ`, `f` = σ's action on torsion points. Needs `[n] ≫ semi σ = semi σ ≫ [n]` and
   `tr t ≫ semi σ = semi σ ≫ tr (f t)` (OpenAI's `AGp.Cart.comm_addHom`: base-change maps commute with addition;
   `Cart.twist`, `MixedTate/AV/Twist.lean`), then lift to κ as in `FFPoly.Kummer.integral_pull` (`Kummer.lean:104`).
   Then `FFPoly.dual_transfer` gives equal characteristic polynomials; restrict to inertia invariants.
2. **Galois groups and Tate modules**: reader B's `Lx = SeparableClosure (D.Kv x)`, `Gx`, `TateData` against OpenAI's
   `AlgebraicClosure v.K`, `Gal`, `Tate.V`; `FFBSDCurve.psi` (run 0427Z) for the fields; OpenAI's
   `LocalPoly.desc_V`/`changeClosure` (separable vs algebraic closure); OpenAI's `LocalFactors/Residue.lean` for the
   inertia and Frobenius conventions (roots of unity vs residue field).
3. **Euler product**: places (`FFBSDCurve.places`), `Equiv.tprod_comp`, the normalization `P(qX)` vs reader B's
   `localPoly`; then reader C's rank claim and reader B's leading claim have no unproved link left except the curve
   model (C) and reader B's unpinned `NeronTateData` (B's own note: stronger than true for rescaled pairings).
4. Unchanged: universe (STATE step 3), reader A's curve model, reader C's Ш (referee DEFECT).
