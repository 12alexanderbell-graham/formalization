# O176 FunctionFieldBSD: route after run 2026-12-24T0827Z

Continues `runs/2026-12-24T0627Z/O/ffbsd/ROUTE.md`. All new Lean in `equiv/` (standard axioms, `equiv/axioms.txt`,
19 declarations; local compile at OpenAI's pin 25d68c071 against the O-ffbsd-b build of 51531590083; CI coverage-only
51554140501 at acbcd63c).

Done this run (route step 1, the Galois equivariance, closed):

* **Why the planned route could not work as written**: OpenAI's `FFPoly.Kummer.integral_pull` is proved with `char`,
  `char_eval`, `raw`, `equiv`, which are PRIVATE to `FrobeniusPolynomials/Kummer.lean` (Lean module system; listed as
  `_private.` in the `.ilean`), and `Kummer.integral`'s value is not exposed. So no closure can prove anything about
  `Kummer.rational` beyond its public lemmas (`rational_inj`, `rational_pull` for group maps over the same base).
* **General tool** (`KummerSemi.lean`): the same Kummer map rebuilt from OpenAI's PUBLIC pieces (`division`,
  `Deck.cl`, `Deck.cl_post`, `Deck.cl_pull`, `Deck.cl_inj`, `division_cl_pull`, the `ATower` API), with
  **`FFBSDKummerSemi.rational_semi`**: natural along ANY scheme map `τ : G.X ⟶ H.X` and additive `f` with
  `[n] ≫ τ = τ ≫ [n]` and `tr x ≫ τ = τ ≫ tr (f x)` (no compatibility with the base). `rational_inj` as OpenAI's.
* **Instance** (`Equiv.lean`): `tw σ` = OpenAI's `AGp.Cart.twist` of `A.cart (Spec bar → Spec K)` by `σ`;
  **`tw_alg`**: its scheme map is `LocalPoly.semi A σ`; `hp` from `Cart.Comm.twist` of `comm_natCast`; `hf` from
  OpenAI's `Cart.comm_ratTranslation`; `conj σ := (tw σ).reverse.liftRat`; **`cart_conj`**: on OpenAI's `onPoints`,
  `conj σ` is `A.map` along `σ⁻¹`. **`kappaEquiv_act`**: `kappaEquiv : Dual V_ℓ(A(bar K Kv)) ≃ H A Kv ℓ` with
  `kappaEquiv (χ ∘ conj σ) = act σ (kappaEquiv χ)` for EVERY `σ : Gal Kv` (bijective by `FFBSDKappa.finrank_eq`).
* **OpenAI's local factor without étale cohomology**: `map_dualInv` (OpenAI's `invSpace` is the image of the inertia
  invariants of the dual), **`isLocalPoly_iff`** (IsLocalPoly as a determinant on `(Dual V_ℓ)^I` under the
  contragredient action), **`FFBSDLocalRev.isLocalPoly_iff_rev`** (OpenAI's `P ⊗ ℚ_ℓ` is the reversed characteristic
  polynomial of the contragredient geometric Frobenius on `(Dual V_ℓ)^I` at `X/q`: reader B's `localPoly` form;
  general `eval_reverse_charpoly`, `eval_det_iff`).

Next, in order:

1. **Reader B's TateData against OpenAI's points** (was step 2): every `T : TateData A ℓ (Lx D x) (Gx D x) _` (reader B,
   `runs/2026-12-23T0827Z/O/ffbsd/B/reading.lean:131`) is equivariantly isomorphic to `Tate.V (FFBSDKappa.G A Kv).ratPt ℓ`
   with `ρ(g) ↔ conj`-inverse: (a) reader B's `AP A L` against OpenAI's points (the abelian-variety link of runs
   0027Z-0427Z, `FFBSDCurve`); (b) `Lx = SeparableClosure Kv` against `bar K Kv ⊂ AlgebraicClosure Kv`: torsion prime to
   the characteristic is the same (OpenAI's `LocalPoly.desc_V`, `changeClosure`); (c) `Gx` against `Gal Kv` (a
   separable-closure automorphism extends to the algebraic closure, uniquely: purely inseparable top); (d) reader B's
   `IsInertia`/`IsGeomFrob` (residue field of the integral closure) against OpenAI's `inertia`/`geomFrob` (roots of
   unity), with OpenAI's `LocalFactors/Residue.lean`; (e) `TateData` is determined by `incl` and `spans`, so the
   reader's `∀ T` reduces to one `T`. Then `isLocalPoly_iff_rev` gives reader B's `localPoly = P(qX)`.
2. **Euler product** (was step 3): places (`FFBSDCurve.places`), `Equiv.tprod_comp`, OpenAI's `atShift v.q (P v) s`
   against reader B's `localPoly.eval (q_v^{-s})` with `P(qX)` from step 1.
3. Unchanged: universe (STATE step 3), reader A's curve model, reader C's Ш (referee DEFECT).
