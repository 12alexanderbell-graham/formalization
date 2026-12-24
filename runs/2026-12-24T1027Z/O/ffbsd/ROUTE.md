# O176 FunctionFieldBSD: route after run 2026-12-24T1027Z

Continues `runs/2026-12-24T0827Z/O/ffbsd/ROUTE.md` (its step 1, pieces (a)-(e)). All new Lean here (standard axioms,
`axioms.txt`: 74 declarations; local compile at OpenAI's pin 25d68c071, Lean 4.34.1, Mathlib d13f23b, against the
O-ffbsd-b build of 51554140501; CI coverage-only 51577217203 at 4a2b5ed0 with all ten modules).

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

Next, in order:

1. **Assemble reader B's local factor** (all pieces exist): with `letI := v.loc.toAlgebra` (OpenAI's own
   `Algebra K v.K`, as in its `BirchSwinnertonDyer.lean`) and Mathlib's derived `Algebra K Ω`, `iotaK :=
   (FFBSDGalLink.iota x).restrictScalars D.K` (needs `IsScalarTower D.K (D.Kv x) Ω`: `psi_algebraMap`), and
   `Ψ := (closureEquiv A a hℓ).symm ∘ changeEquiv A ℓ a hℓ iotaK : V_ℓ G(Lx) ≃ V_O`. For a pair `(g, σ)` with
   `σ ∘ ι = ι ∘ g` (`FFBSDGalLink.up`/`down`): `map (conj σ) (Ψ (ρ g v)) = Ψ v` (`changeEquiv_rho` and
   `closureEquiv_conj`, with `σ.restrictScalars K`). Then `E := Ψ.symm.dualMap`: `E (contra_B g χ) = contra_O σ (E χ)`
   (reader B's `TateData.contra` against `FFBSDEquiv.contra`), `χ ∈ inv (IsInertia) ↔ E χ ∈ FFBSDEquiv.dualInv`
   (both directions by `up`/`down` and `isInertia_iff`), and for `F` with `IsGeomFrob D x F` and its `σ` from `up F`
   (`geomFrob v.q σ`): `(tateData …).localPoly (IsInertia D x) F` is the reversed charpoly of OpenAI's `contra σ` on
   `dualInv` (`FFBSDTateData.charpoly_eq_of_intertwine` on `LinearEquiv.ofSubmodules E`), which
   `FFBSDLocalRev.isLocalPoly_iff_rev` writes as `P(qX)`. With `FFBSDTateExists.localPoly_eq_tateData`: every
   reader-B `TateData`. The `Γ` of `tateData` is reader B's `Gx D x` with `Gx.toAut`; the `L` is `Lx D x` with reader
   B's `Algebra D.K (Lx D x)` (`IsSepClosed` from `SeparableClosure.isSepClosed`).
2. **Euler product** (was step 2): places (`FFBSDCurve.places`), `Equiv.tprod_comp`, `atShift v.q (P v) s` against
   reader B's `localPoly.eval (q_v^{-s})`.
3. Unchanged: universe (STATE step 3), reader A's curve model, reader C's Ш (referee DEFECT).
