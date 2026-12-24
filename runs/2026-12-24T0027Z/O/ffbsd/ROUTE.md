# O176 FunctionFieldBSD: route of the Ш link (run 2026-12-24T0027Z)

Goal of the link: reader B's `Finite (ReaderFFBSDB.Sha D A σ)` (locally trivial continuous cocycles
`Gal(K^sep/K) → A(K^sep)` modulo coboundaries, run 0827Z's reading) from the field `sha : Finite (B.Sha A)` of
OpenAI's `TheoremA` (`B.Sha A = ⨅ v, ker (B.resH1 A v)` in OpenAI's Godement cohomology `(A.et (𝟙 _)).H 1` on
`EtSite (Sp K)`; `TateShafarevich/Definition.lean`). It suffices to give an injective map from reader B's Ш into
`B.Sha A`.

What OpenAI's library already gives (read from the sources at 25d68c071 and the O-tatediv-b build; no search was needed
in Mathlib, the cohomology is OpenAI's own):

- `AbSh.H 1` is degree-one Godement cohomology on a pointed site; `ShortExact.conn` and `ShortExact.les` (long exact
  sequence), `conn_natural` (maps of short exact sequences), `conn_arrow` (pullback along an arrow of sites, which is
  how `Base.resH1` is defined: `(A.etPull _ _).H 1`), `Hom.H_hZero`, `hZero : Sections ≃+ H 0`
  (`Geo/Topos/AbLES.lean`, `AbCohom.lean`).
- On `EtSite (Sp k)` with a geometric point `pt k Ω`: global sections are the Galois-fixed stalk elements
  (`Edge.Gen.sections`), sheaf maps are the equivariant stalk maps (`Edge.Gen.hom`), the action is continuous
  (`Edge.Gen.lc`); `FunctionFieldBSD/EtaleCohomology/Field.lean`, any characteristic, separable charts.
- `Edge.realize` (every discrete continuous Galois module is a sheaf) exists only under `[CharZero k]`
  (`MumfordTate/H/AJ/Galois.lean`).

Pieces (hardest last):

- **(P1) DONE this run** `sha/GalRealize.lean`: `FFBSDGal.realize_sep` (`realize` in any characteristic; new point
  `fixes_of_sep`: an automorphism fixing `E ⊓ separableClosure k Ω` fixes `E`).
- **(P2) DONE this run** `sha/GalExt.lean`: for a family `φ : N →+ (Gal(Ω/k) → M)` of continuous 1-cocycles on the
  stalk `M` of any abelian sheaf `A` on `EtSite (Sp k)`: the extension sheaf `E φ` (stalk `M × N`,
  `σ (m, n) = (ρ σ m + φ n σ, n)`), `shortExact : 0 → A → E φ → N → 0`, the class map `cls φ n` (connecting map
  on the section `n`), **`cls_eq_zero_iff`** (`cls φ n = 0 ↔ φ n` is a coboundary) and `cls_add`. With
  `N = ℤ × ℤ`, `φ (a, b) = a f + b f'`, this gives `cls (1,0) = cls (0,1) ↔ f − f'` is a coboundary: the class map
  is well defined and injective on cocycle classes.
- **(P2') DONE this run** (`GalExt.lean`: `cls_comp`, `cls1_eq_iff`) one map independent of the auxiliary `N`: `Φ f := cls φ_f 1` (`N = ℤ`) equals `cls φ_{f,f'} (1,0)`
  by `conn_natural` along the map of short exact sequences `E φ_f → E φ_{f,f'}` (identity on `A`, `n ↦ (n, 0)`);
  then `Φ f = Φ f' ↔ f − f'` coboundary.
- **(P3) next, the named structure `FFBSDGal.Bridge`** (`GalSha.lean`): for `A = A.et (𝟙 _)` of OpenAI's `AGp`, a
  continuous `r : Gal(Ω/K) ≃* Gal(K^sep/K)` and `e : stalk ≃+ AP AB (Ksep D)` intertwining `rho` with reader B's
  `galAct`. Pieces, as read from OpenAI's sources: (P3a) the stalk at a geometric point `x` is `A.pt (s.pt x.locPoint)`,
  points over `x.O`, OpenAI's strict henselization (`Deep/Et/Loc.lean`: a direct limit of the étale chart rings,
  `StrictHenselian x.O`, local hom `x.val : x.O →+* Ω`); for `x = pt K Ω`, show `x.O` is a field, separable algebraic
  over `K` and separably closed, so `IsSepClosure K x.O` and `x.O ≃ₐ[K] SeparableClosure K` (Mathlib:
  `Algebra.Etale.iff_exists_algEquiv_prod`, `RingTheory/Etale/Field.lean`; `IsSepClosure.equiv`); (P3b) `r` by
  restriction along `x.val` and that equivalence; (P3c) `e`: OpenAI's points `A.pt` of the `AGp` given by `BSD.Covers`
  from reader B's `AbelianVariety` against `Additive (specOver K Ksep ⟶ AB.X)` (LIBRARY piece 3), and the action
  `(gen σ).act` on stalks (through `OverPoint.mapLoc`) against `galAct`. Probed this run (`sha/ProbeAGp.lean`):
  `BSD.Covers` gives `G` with `G.over = X` and `e ▸ G.overGrp = grp`; `G.pt s = Scheme.Hom.fiberPt G.alg.π s` (the
  lifts of `s : Sp R ⟶ S`), so as sets the stalk is the Over-morphisms `Sp x.O ⟶ X`; the group laws must be matched
  through OpenAI's `AGp.overGrp` (not yet read). The basis behind `x.O` is an arbitrary `AffineBasis` (chosen by
  `Classical.ofNonempty`, `Deep/Et/Basis.lean`): only its axioms (stages étale over `X`, transitions, `dominates`)
  can be used for P3a.
- **(P4) the landing hypothesis of `readerB_sha_finite_of_bridge`**: a cocycle locally trivial at every place (reader
  B's `LocallyTrivial`, with its embeddings `σ_v : K^sep → K_v^sep` and decomposition groups) has its class in
  `B.shaKer A`, i.e. `B.resH1 A v (b.cls f hf) = 0`: `ShortExact.conn_arrow` along `Sp K_v → Sp K` (`Base.resH1` is
  `(A.etPull _ _).H 1`) turns it into the class of the pulled-back extension on `EtSite (Sp K_v)`, then
  `cls1_eq_zero_iff` at `K_v` with the bridge of `K_v`. `conn_arrow` needs Arrows of the extension sequence over
  `EtSite.map (Sp K_v → Sp K)`: look first at OpenAI's pullback of sheaves along a `Geom` (`Geom.isPull_pullCxArrow`,
  `Arrow.pullSheets`, used in `MumfordTate/H/AJ/DirectImage.lean` and `Galois.lean`'s `eq_arrow_iff`, `compat_iff`),
  whose stalks are the stalks at the image point, so the pulled-back sequence is short exact pointwise.
- **(P5) DONE this run as a scaffold** (`GalSha.lean`: `finite_quot_of_bridge`, `readerB_sha_finite_of_bridge`):
  given P3 and P4, `Finite (ReaderFFBSDB.Sha D A σ)` from `Finite (B.Sha A)` (`TheoremA.bsd`); applying `TheoremA` to
  reader B's data also needs the curve link (LIBRARY piece 4: reader B's `CurveData` against OpenAI's `Base`).
