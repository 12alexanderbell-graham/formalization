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
- **(P2') next** one map independent of the auxiliary `N`: `Φ f := cls φ_f 1` (`N = ℤ`) equals `cls φ_{f,f'} (1,0)`
  by `conn_natural` along the map of short exact sequences `E φ_f → E φ_{f,f'}` (identity on `A`, `n ↦ (n, 0)`);
  then `Φ f = Φ f' ↔ f − f'` coboundary.
- **(P3)** the stalk of `A.et (𝟙 _)` at `pt K Ω` with OpenAI's Galois action against reader B's `A(K^sep)` with
  `galAct` (`Gal(Ω/K) ≃ Gal(K^sep/K)` by restriction, `K^sep` = separable closure inside `Ω`; the stalk is a
  colimit over separable charts, `Edge.Gen.chart_refine`); `rfl` probes first (PROMPT notes).
- **(P4)** local compatibility: a cocycle locally trivial at `v` (reader B's embeddings `σ_v : K^sep → K_v^sep`)
  maps to `0` under `B.resH1 A v`: `conn_arrow` along `Sp K_v → Sp K` turns `resH1 v (Φ f)` into the class of the
  pulled-back extension on `EtSite (Sp K_v)`, whose stalk at a geometric point of `K_v` is the restriction of the
  extension module to the decomposition group; then `cls_eq_zero_iff` at `K_v`.
- **(P5)** assemble: `Φ` maps reader B's Ш injectively into `B.Sha A`, so `Finite (B.Sha A)` gives reader B's
  `reading_ffbsd_sha`; the abelian variety and curve links of `library/LIBRARY.md` (pieces 3-4) are needed to apply
  `TheoremA` to reader B's data.
