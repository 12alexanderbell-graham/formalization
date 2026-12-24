# O176 FunctionFieldBSD: route of the Ш link, after run 2026-12-24T0227Z

Continues `runs/2026-12-24T0027Z/O/ffbsd/ROUTE.md` (pieces P1, P2, P2', P5 there). Target: discharge the two hypotheses
of `FFBSDGal.readerB_sha_finite_of_bridge` (`GalSha.lean`, run 0027Z) for OpenAI's `A = G.et (𝟙 _)`, `G` from
`BSD.Covers` for reader B's `AB`, and `S = B.shaKer A` (finite by `TheoremA.bsd` once `B : Base` is built from `D`).

## P3 (the `Bridge`): DONE this run

`FFBSDStalk.bridge G AB he hg : FFBSDGal.Bridge (k := K) Ω (G.et (𝟙 _)) (galAct AB)` for any `he : G.over = AB.X`,
`hg : he ▸ G.overGrp = AB.grp` (`sha/GalStalk.lean`; built on `LocSep.lean`, `GalRes.lean`, `GalPt.lean`).

## P4 (the landing): general part DONE this run, reader-side identifications open

Needed: for reader B's cocycle `f` (locally trivial at every place `x` for reader B's embeddings
`σ x : K^sep →ₐ[K] K_x^sep`), `B.resH1 A v (bridge.cls f hf) = 0` for every place `v` of OpenAI's `Base`.

Proved (general, any field extension `L/k`):

* `FFBSDGen.gen_surj`/`gen_injective`; `FFBSDDec.dec ι` (decomposition map along `ι : Ω →ₐ[k] Ω'`, continuous);
* `FFBSDArrow.arrow` (Arrows along `Spec L → Spec k` from equivariant stalk maps at the base points);
* **`FFBSDLocal.H1_cls1`**: for any `u : ((base k L).pullAb A).Hom A'`,
  `(Arrow.ofHom (base k L) u).H 1 (cls1 c) = cls1 (resC ι u c)`, `resC ι u c τ = alphaA ι u (c (dec ι τ))`,
  `alphaA ι u = u.app (pt L Ω') ∘ (pi ι).act`; `H1_cls1_eq_zero`.

Apply with `k = B.K`, `L = v.K`, `A' = G.et (Sp.map v.loc)`, `u = (G.etPull (Sp.map v.loc) (Category.comp_id _)).hom`
(then `Arrow.ofHom (base k L) u` is `G.etPull …` by `rfl` if `Sp.map v.loc` is `Sp.map (algebraMap B.K v.K)`: check
first, `rfl` probe, PROMPT note of run 0427Z), so `B.resH1 A v = (Arrow.ofHom …).H 1`.

Open, in order (hardest first):

* **(P4-iii) the local coboundary**: from reader B's `LocallyTrivial D AB σ x f` (relational: `∃ m ∈ A(K_x^sep), ∀ h g,
  (∀ y, σ x (g y) = h (σ x y)) → ptMap (σ x) (f g) = galAct h m − m`) produce `m'` with
  `(resC ι u c).f τ = m' − ρ' τ m'` for OpenAI's local stalk. Needs: a choice of `ι : Ω → Ω'` compatible with reader B's
  `σ x` through the bridges at both ends (`toKsep` globally, its analogue at `v.K`), so that `dec ι τ` corresponds to
  the `g` paired with `h = rB_v τ`; if the chosen `ι` gives another embedding than `σ x`, the cocycle algebra of a
  change of embedding (`f ↦` conjugate, coboundary shift) — Lean facts about reader B's cocycles, no geometry.
* **(P4-ii) local stalk bridge**: `G.pt ((Sp.map v.loc).pt y.locPoint)` at `y = pt (v.K) Ω'` against reader B's
  `AP AB (Lx D x)`: as `FFBSDStalk.stalkEquiv`, with `Over.mk (y.locMap ≫ Sp.map v.loc)` and `y.O ≃ₐ[v.K] v.K^sep`
  (`FFBSDLoc.isSepClosure_O` at `v.K`); and `alphaA` (OpenAI's `etPull` at `y`, `AGp.map` along `y.mapO`) against reader
  B's `ptMap (σ x)`.
* **(P4-i) curve link** (LIBRARY piece 4 of `runs/2026-12-23T0827Z/O/ffbsd/library/LIBRARY.md`): `B : Base` from
  `D : CurveData` (`B.K = D.K`, places `B.V` = closed points), and `v.K` (`FractionRing (AdicCompletion …)`) `≃ₐ[K]`
  reader B's `D.Kv x` (`adicCompletion` of the DVR stalk). Print `Base` and `v.K`, `v.loc` first
  (`ilean_decls.py <art> 'FunctionFieldBSD\.Base\.'`).

Then compose: `readerB_sha_finite_of_bridge D AB σ Ω (G.et (𝟙 _)) (FFBSDStalk.bridge …) (B.shaKer A) hland`, `G` from
`TheoremA.coverage`, `Finite (B.Sha A)` from `TheoremA.bsd`; this closes `reading_ffbsd_sha` for reader B at universe 0.
