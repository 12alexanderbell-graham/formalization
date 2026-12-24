# Route: reader A's rank claim for FunctionFieldBSD (row O176), from OpenAI's frozen `TheoremA`

Run 2026-12-24T2227Z. Written before any Lean of this route (STATE step 2, PROMPT sizing note). Reader A's claim
(`ReaderFFBSDA.reading_ffbsd_rank`): for every `ℓ ≠ p` and every family `c` of local choices (an embedding
`K^sep → K_v^sep` over `K` and a global geometric Frobenius), `∃ P Q ∈ ℂ[X]`, `IsRatContinuation (Lfun ℓ A c) q P Q`
(`Q ≠ 0`, `Q(q^{-s}) ≠ 0` and `Lfun = P(q^{-s})/Q(q^{-s})` on `Re s > 3/2`) and `ord_{s=1} P(q^{-s})/Q(q^{-s}) = rank A(K)`.

Reader A's local factor differs in shape from reader B's: reader A uses the GLOBAL Tate module
`Tate ℓ A = Hom(ℚ_ℓ/ℤ_ℓ, A(K^sep))` (a `ℤ_ℓ`-module by precomposition), `H¹ = Hom_{ℤ_ℓ}(Tate, ℚ_ℓ)`, the global Galois
group, and inertia/Frobenius as global elements that are restrictions (through the embedding) of local ones. Reader B
uses a local `TateData` on `K_x^sep` with the local group. So the route goes through reader B's local factor, whose
equality with OpenAI's is done (`FFBSDLocalB.euler_factor`, run 1027Z).

Pieces, sized from the library (searches of this run: `ilean_decls.py` on the O-ffbsd-b build of 51669449773):

* **(a1) analytic split** (Mathlib only; like `FFBSDRankSplit.rank_iff` for reader B): reader A's conclusion for any
  `L : ℂ → ℂ` and `q ≥ 2` is equivalent to an order part from SOME half-plane plus reader A's convergence part
  (`∃ P Q, IsRatContinuation L q P Q`, background as judged by run 0627Z's referee for reader B). Small.
* **(a2) `Hom(ℚ_ℓ/ℤ_ℓ, M) ≅ TateModule M ℓ`, `ℤ_ℓ`-linearly**, for any abelian group `M` (OpenAI's `TateModule` has the
  `ℤ_ℓ`-action `(z • x).ev n = (toZModPow n z).val • x.ev n`, `TateModule.smul_ev`). General; about 120 lines
  (generation of `ℚ_ℓ/ℤ_ℓ` by the `ℓ^{-n}`, `k • ℓ^{-N} ∈ ℤ_ℓ ↔ ℓ^N ∣ k`, `PadicInt.ker_toZModPow`).
* **(a3) global → local Tate module**: `TateModule (MKs A) ℓ ≅ TateGroup (avB A) ℓ (Lx D x)` along `localE ∘ locPush e`
  (`FFBSDShaGen.localE_locPush`: it is reader B's `ptMap` along `sigmaG`); bijective on `ℓ^n`-torsion because both
  fields are separably closed and `ℓ ≠ p` (`FFBSDTateChange.tate_bijective` for OpenAI's `G`, moved by
  `FFBSDPtEquiv.ptEquiv`); `TateModule.induced_bijective_of_torMap`. Medium.
* **(a4) `H¹` comparison**: `Hom_{ℤ_ℓ}(Tate ℓ A, ℚ_ℓ) ≅ Dual(T.V)` for any reader-B `TateData` `T` at `x`, by
  restriction along `T.incl ∘ (a3) ∘ (a2)`; injective by `T.spans`; surjective by extension from the lattice
  (`FFBSDTateUnique.extFun`), with `ℤ_ℓ`-compatibility from `FFBSDTateUnique.compat` (lattice `ℤ_ℓ`-structures agree)
  and (a2). Medium.
* **(a5) Galois**: under (a4), `galH1 σ` is `T.contra τ` whenever `e.Over σ τ` (via `localE_gal`, `galvE`); every
  local `τ` restricts to a global `σ` (the image of `K^sep` is `τ`-stable: it is the separable closure of `K` in
  `K_v^sep`); so reader A's `inertiaInv` is `T.inv IsInertia` and its Frobenius is `T.contra (galvE τ_F)`. Medium.
* **(a6) residue conditions**: reader A's `IsIntegralKvs`/`IsMaxKvs`/`IsInertiaLoc`/`IsGeomFrobLoc` on `K_v^sep` are
  reader B's `InB`/`InMax`/`IsInertia`/`IsGeomFrob` on `L_x` along `kvsE` (needs: `complK` carries `Valued.v` to the
  adic valuation; the residue cardinalities `v.card = D.qv x` agree). Medium; the valuation comparison is the least
  certain part (look for it in `FFBSDLocalA`/`FFCurveFin.completionEquiv` first).
* **(a7) assembly**: `localPolyZ ℓ A (c v)` maps to OpenAI's `P x` (`reader_localPoly`; `localPolyQl`'s
  finite-dimensionality branch from (a4)); `Lfun ℓ A c = FFBSDLRank.euler (base D) P` reindexed along
  `placeEquivK` and `placesB`; with (a1), `FFBSDLRank.order_and_leading` and `rank_eq`-style transport of
  `rank_ℤ A(K)` along `modelKB` (`ptsEquiv`), reader A's rank claim at universe 0 modulo the convergence part.

Order: (a1), (a2) this run (both general, no kernel-heavy objects); then (a6), (a3), (a4), (a5), (a7).
