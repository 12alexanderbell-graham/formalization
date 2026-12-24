# O176 FunctionFieldBSD: route after run 2026-12-24T1027Z

Continues `runs/2026-12-24T0827Z/O/ffbsd/ROUTE.md` (its step 1, pieces (a)-(e)). All new Lean here (standard axioms,
`axioms.txt`: 84 declarations; local compile at OpenAI's pin 25d68c071, Lean 4.34.1, Mathlib d13f23b, against the
O-ffbsd-b build of 51554140501; CI coverage-only 51577217203 (ten modules) and 51579163320 at fd7aa935 (all eleven)).

Done this run (`D : CurveData.{0}`, `x` a place, `v = FFBSDCurve.vOf D x`, `Ω = AlgebraicClosure v.K`):

* **The fields** (`compl/`): `FFBSDComplSurj.theta_surjective`, `thetaEquiv` (general, Mathlib only: the integers of
  Mathlib's uniform completion `v.adicCompletion K` ARE `AdicCompletion v.asIdeal R`, any Dedekind domain);
  `FFBSDCurve.psi_bijective`, **`psiEquiv : D.Kv x ≃+* v.K`** over `K` (`psiEquiv_algebraMap`), carrying reader B's
  valuation ring onto `v.Ô` (`psiEquiv_integers`).
* **(c) and (d), Galois groups with inertia and Frobenius** (`residue/`): `FFBSDGalLink.iota : Lx D x →ₐ[D.Kv x] Ω`,
  `iota_integral`; **`up`** (every `g : Gx D x` extends to some `σ : Gal v.K`, `σ ∘ ι = ι ∘ g`) and **`down`** (every
  `σ` restricts to some `g`), each with **`IsInertia D x g ↔ inertia σ`** and **`IsGeomFrob D x g ↔ geomFrob v.q σ`**
  (`FFBSDResidue.isInertia_iff`, `isGeomFrob_iff`: one direction by roots of unity, general `root_mem_range`,
  `root_or_zero`; the other through OpenAI's public `StatementComparison.LocalSetup`); `exists_geomFrob_iff`.
* **(e), uniqueness of reader B's `TateData`** (`tate/TateUnique.lean`, general): automatic `ℤ_ℓ`-linearity
  (`compat`, Krull's intersection theorem), `tateEquiv`; **`FFBSDTateData.equiv`**, `equiv_rho`, **`localPoly_eq`**:
  reader B's local factor is the same for every `TateData`.
* **(a), points** (`tate/PtEquiv.lean`): **`FFBSDPtEquiv.ptEquiv`** (OpenAI's `G.pt (Sp.pt (algebraMap K L)) ≃+` reader
  B's `AP AB L`, every `K`-algebra `L`), `ptEquiv_map` (OpenAI's `G.map φ` is reader B's `ptMap φ`), `tateEquiv`,
  `tateEquiv_act` (reader B's `TateGroup` is OpenAI's `TateModule`, Galois-equivariantly).
* **Existence** (`tate/TateExists.lean`): **`FFBSDTateExists.tateData`**: reader B's `TateData` built from OpenAI's
  `Tate.V (G.pt (sL L)) ℓ` for separably closed `L` (finite: `FFPoly.finite_torsion`; lattice: a finite generating set
  of OpenAI's `T_ℓ`); `localPoly_eq_tateData`: EVERY reader-B `TateData` has its local factor (so reader B's `∀ T`
  claims are not vacuous).
* **(b), first half** (`tate/TateChange.lean`): `FFBSDTateChange.changeEquiv : V_ℓ G(L) ≃ V_ℓ G(E)` along any
  `K`-map of separably closed fields (`FFPoly.bij_torMap` level by level), `changeEquiv_rho` (reader B's `ρ g` to
  OpenAI's `Tate.map (G.map σ)` for every compatible pair).

* **(b), second half** (`tate/TateClosure.lean`, any `K`, `Kv`, `A`): `FFBSDTateClosure.closureEquiv : Tate.V
  (FFBSDKappa.G A Kv).ratPt ℓ ≃ Tate.V (A.pt (sL (AlgebraicClosure Kv))) ℓ` (`Tate.map` of OpenAI's `onPoints`, then
  `changeEquiv` along `bar K Kv ⊂ AlgebraicClosure Kv`), **`closureEquiv_conj`**: `map (A.map σ) (closureEquiv (map
  (conj σ) w)) = closureEquiv w` (from `FFBSDEquiv.cart_conj`).

* **Assembly** (`assembly/LocalB.lean`): `Psi : V_ℓ G(Lx) ≃ Tate.V (FFBSDKappa.G G v.K).ratPt ℓ`, `Psi_rho`, `E_contra`,
  `mem_inv_iff`, `localPoly_eq_rev`, **`FFBSDLocalB.reader_localPoly`**: from `IsLocalPoly G v.K v.q P` (OpenAI's
  `v.loc` algebra), for every `ℓ` invertible in `K`, every `F` with `IsGeomFrob D x F` and EVERY reader-B `TateData`
  `Tr` at `x`: `P ⊗ ℚ_ℓ = (Tr.localPoly (IsInertia D x) F)(X/q_v)`; **`euler_factor`**: `((Tr.localPoly …).map emb).eval
  (q_v^{-s}) = BSD.atShift v.q P s` for every `emb : ℚ_ℓ →+* ℂ` (the per-place half of step 1 below, done).

Next, in order:

1. **Euler product**: reader B's `LFun D T F emb s = ∏' x, ((T x).localPoly (IsInertia D x) (F x)).map emb).eval (q_v^{-s}))⁻¹`
   against OpenAI's `∏' v, (atShift v.q (P v) s)⁻¹` (`StatementComparison/LSeries.lean`, `continuation_iff`): reindex
   by `FFBSDCurve.places` (`Equiv.tprod_comp`), and at each place use `reader_localPoly` with `emb : ℚ_ℓ →+* ℂ`
   (`P.map emb ∘ (ℚ → ℚ_ℓ) = P.map (ℚ → ℂ)`) and OpenAI's `atShift` definition; reader B's `F x` must be a geometric
   Frobenius (it is: `reading_ffbsd_rank` and `reading_ffbsd_leading` assume `∀ x, IsGeomFrob D x (F x)`). Per place,
   with `P v` from OpenAI's `BSD.LocalPolynomials`: `reader_localPoly` gives `localPoly = (P ⊗ ℚ_ℓ)(q_v X)`; then
   `(localPoly.map emb).eval (q_v^{-s}) = (P.map (algebraMap ℚ ℂ)).eval (q_v · q_v^{-s})` (every ring map out of `ℚ`
   is the canonical one, `RingHom.ext_rat`-style, so `emb ∘ algebraMap ℚ ℚ_ℓ = algebraMap ℚ ℂ`) and
   `q_v · q_v^{-s} = exp ((1 - s) log q_v)` for `q_v > 0` (`Complex.cpow_def`), which is OpenAI's `atShift v.q (P v) s`
   (`BirchSwinnertonDyer.lean:22`). Reader B's `ℓ ≠ ringChar D.k` gives `(ℓ : D.K) ≠ 0` (OpenAI's `CharP B.K B.p`).
   Then reader B's rank and leading claims from `FFBSDLRank.order_and_leading` and `FFBSDRankSplit`.
2. Unchanged: universe (STATE step 3), reader A's curve model, reader C's Ш (referee DEFECT).
