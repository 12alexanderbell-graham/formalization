# O176 FunctionFieldBSD: route after run 2026-12-24T1027Z

Continues `runs/2026-12-24T0827Z/O/ffbsd/ROUTE.md` (its step 1, pieces (a)-(e)). All new Lean here (standard axioms,
`axioms.txt`: 69 declarations; local compile at OpenAI's pin 25d68c071, Lean 4.34.1, Mathlib d13f23b, against the
O-ffbsd-b build of 51554140501; CI coverage-only 51574824326 at ec1103b0 with all nine modules).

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

Next, in order:

1. **(b), second half: `V_ℓ G(Ω)` against OpenAI's `Tate.V (FFBSDKappa.G A v.K).ratPt ℓ`**: `Ω` as a `K`-algebra
   (OpenAI's `Algebra K v.K`, AlgebraicClosure's instance) and `iota` as a `K`-map (`(FFBSDGalLink.iota x)
   .restrictScalars K` needs `IsScalarTower K (D.Kv x) Ω`, from `psi_algebraMap`); `bar K v.K ⊂ Ω` with
   `LocalPoly.changeClosure` (bijective `Tate.map` from `bar K v.K` to `Ω`); OpenAI's points of the base change
   `(A.baseChange u).ratPt` against `G.pt (sL (bar K v.K))` (`AGp.Cart.pt` for `A.cart u`); the action: `conj σ`
   against `G.map (onBar σ)` (`FFBSDEquiv.cart_conj`).
2. **Assemble reader B's local factor**: for `T` any reader-B `TateData` at `x` and `F` with `IsGeomFrob D x F`:
   `T.localPoly (IsInertia D x) F = tateData.localPoly …` (`localPoly_eq_tateData`) `=` the reversed charpoly of
   OpenAI's `contra σ` on `(Dual V_ℓ)^I` for the `σ` of `FFBSDGalLink.up F` (step 1 plus: the inertia invariants agree
   because `IsInertia ↔ inertia` along `up`/`down`), `= P(qX)` by `FFBSDLocalRev.isLocalPoly_iff_rev`.
3. **Euler product** (was step 2): places (`FFBSDCurve.places`), `Equiv.tprod_comp`, `atShift v.q (P v) s` against
   reader B's `localPoly.eval (q_v^{-s})`.
4. Unchanged: universe (STATE step 3), reader A's curve model, reader C's Ш (referee DEFECT).
