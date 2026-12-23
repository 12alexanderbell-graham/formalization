# TateDivisorsSurface: OpenAI's own statement and the comparison layer to Mathlib (run 2026-12-23T1227Z)

Printed at the pin (Lean 4.34.1, Mathlib d13f23b) on the O-tatediv build (`ext-build-O-tatediv` of coverage run
51297280415, OpenAI 25d68c071), after the three blind readings (`runs/2026-12-23T0627Z/O/tate/`) and their referee
(`runs/2026-12-23T0827Z/O/tate/referee/`). Only `.olean`/`.ilean` files of the build were read, never openai/math's
sources. Verbatim output: `PrintSurface.txt`, `PrintCycle.txt`, `PrintCycle2.txt`, `PrintEtID.txt` next to this file.
Everything below "Reading" is this session's judgment, not a Lean fact.

## OpenAI's internal statement (Lean facts, from the prints)

`Mu.SurfaceDivisor : Prop` (module `OAI.AlgebraicGeometry.FunctionFieldBSD.KummerCohomology.Statement`, standard axioms):
for every finite field `k : Type`, every `Y : SchFT k` with `Smooth Y.π`, `IsProjective Y.π` and
`Order.krullDim Y.X ≤ 2`, every algebraic closure `Ω` (`IsAlgClosure k Ω`), every `X : SchFT Ω` with a cartesian square
`c : Mu.Geo Y X` (`SFT.Cart (Sp.map (algebraMap k Ω)) X Y`), every prime `ℓ` with `(ℓ : k) ≠ 0`:
`Function.Surjective (Mu.cycleQ ℓ c h {Mu.geometric k Ω})`, where

- `Mu.cycleQ ℓ c h S : ℚ_ℓ ⊗[ℤ] Y.X.Pic →ₗ[ℚ_ℓ] Mu.invQ ℓ c S` is `pullQ ℓ 2 c.hom ∘ liftBaseChange (c1Q …)`, co-restricted;
- `Mu.invQ ℓ c S = {x : Mu.HQ ℓ X.X 2 | ∀ σ ∈ S, pullQ ℓ 2 (galMap c σ) x = x}`, and `S = {Mu.geometric k Ω}`,
  `Mu.geometric k Ω = (FiniteField.frobeniusAlgEquivOfAlgebraic k Ω)⁻¹` (the geometric Frobenius);
- `Scheme.Pic X = Additive (X.Line ⧸ X.principalLine.range)` (OpenAI's line bundles modulo principal ones, not H¹(𝔾_m));
- `Mu.H n X i = (Mu.mu n X).H i`: cohomology of OpenAI's native sheaf `μ_n` in OpenAI's own topos
  (`OAI.NumberTheory.Transcendence.Site`, `Sheets`, `AbSh`: inductive types in `Geo.Topos.Defs`, not Mathlib's `Sheaf`).
- It is used by `Mu.FinishSurface` (`KummerCohomology.Finish`), whose instance `Mu.FinishSurface.functionBSD` is
  assembled in `Assembly.TateSurface`; `StatementComparison.TateForDivisors.surface : Mu.SurfaceDivisor → Surface`
  derives the comparator from it.

## The comparison layer to Mathlib (Lean facts)

`OAI.NumberTheory.Transcendence.Et.CohomologyComparison` and `.Et.AbelianComparison`:

- `EtID.Ab X = Sheaf X.smallEtaleTopology AddCommGrpCat` (Mathlib's small étale site), `EtID.H A n = Sheaf.H A n`
  (Mathlib's sheaf cohomology);
- **`EtID.toH (A : AbSh (EtSite X)) (n : ℕ) : AbSh.H A n ≃+ EtID.H ((EtID.E X).obj A) n`**, standard axioms
  (`#print axioms`): OpenAI's native étale cohomology IS Mathlib's `Sheaf.H` of the transported sheaf, through an
  equivalence of categories `EtID.equivAb X` and `AbSh.compareExt`;
- naturality lemmas next to it: `toH_pull` (pullbacks), `toH_conn` (connecting maps), `toH_intClass`;
  `EtID.Identification`/`MathlibIdentification` (relative cohomology, closed immersions, boundary as an Ext class);
- `StatementComparison.EtalePullback` (`Et.isoH`, `isoH_pull`, `isoH_conn`, `isoH_one`): the same for the comparator's
  objects;
- `Geo.Smooth.DimensionSmooth` (`Scheme.Hom.SmoothAt.rdim_eq`, `rdim_le`, …): dimension theory of smooth morphisms
  (for `SmoothOfRelativeDimension 2 ⇒ krullDim ≤ 2`).

## Reading (judgment)

OpenAI's internal statement is the textbook Tate conjecture for divisors in a stronger form: dimension `≤ 2` (curves and
points included), and surjectivity onto the invariants of the geometric Frobenius alone, which contain the invariants
of the whole Galois group. The readers (A, B) state surjectivity onto (B: equality of the range with) the invariants of
all of `Gal(K/k)`. So OpenAI's form implies the readers' surjectivity as soon as the two cycle maps are compared; B's
equality also needs the readers' cycle classes to be Galois invariant (functoriality; the referee's remark).

Before this run the O176 closures were filed as needing "a comparison of étale cohomology with the readers' objects"
not in Mathlib (`runs/2026-12-23T0827Z/O/ffbsd/library/LIBRARY.md`, pieces 1-2). The comparison of cohomology THEORIES
exists, machine-checked, in OpenAI's library (`EtID.toH`). What remains is comparing OBJECTS and MAPS.

## Pieces of a closure of reader B (`runs/2026-12-23T0627Z/O/tate/B/reading.lean`), hardest first

1. **Pic**: reader B's `Pic X = H¹(X_et, 𝔾_m)`; OpenAI's is line bundles mod principal. Only a map
   OpenAI-Pic → reader-Pic commuting with the two `c1`s is needed (surjectivity transfers along it), not Hilbert 90.
   Search first: OpenAI's `Mu.c1Z` definition (Kummer boundary of the class of a line bundle?), `LineDescent`, `RelPic`.
2. **μ and the boundary**: reader B's `μ_N = ker(N : 𝔾_m → 𝔾_m)` (sheafified units) and its Kummer boundary against
   `(EtID.E X).obj (Mu.mu n X)` and OpenAI's boundary (`toH_conn`).
3. **Towers and ⊗ℚ_ℓ**: reader B's `Tl` (compatible families in `∏ₙ H²(μ_{ℓⁿ})`) and `ℚ_ℓ ⊗_{ℤ_ℓ} Tl` against
   `Mu.HQ ℓ X 2` (`pullTower … .rat`).
4. **Galois action**: reader B's `conj σ` on `X ×_k K` against `Mu.galMap c σ`; `geometric k Ω` is one `σ`.
5. **Site and universe**: reader B's site is `ULiftHom.{u+1} Y.Etale` with the induced topology and values in
   `AddCommGrpCat.{u+1}`; OpenAI's is `Y.smallEtaleTopology` itself. Mathlib has `Equivalence.sheafCongr`
   (`Sites/Equivalence.lean`) and `Adjunction.extEquiv` (`Ext/MapAdjunction.lean`); a general `Sheaf.H` transport
   along an equivalence of sites is not in Mathlib at the pin (grep of `Mathlib/CategoryTheory/Sites/SheafCohomology/` and of
   every `sheafCongr` use: none). Universe: OpenAI `k : Type`, reader B every
   `u`: UNIVERSE-SPECIALIZED at best (PROMPT note of run 0827Z).
6. **Surface and base change**: reader B's `IsProjectiveOver` (closed immersion into `Proj k[x₀..xₙ]`) against
   `IsProjective`; `SmoothOfRelativeDimension 2` against `Smooth` + `krullDim ≤ 2` (OpenAI's `DimensionSmooth`);
   reader B's `X ×_k K` (Mathlib pullback) against an `X : SchFT Ω` with `Mu.Geo`.

## Added later in the run: the frozen comparator is in Mathlib's vocabulary (Lean facts, `PrintComparator*.txt`)

`OAI.ArithmeticGeometry.FunctionField.Surface` (the comparator `StatementComparison.TateForDivisors.surface` derives from
`Mu.SurfaceDivisor`) is `∃ P : Picard, ∀ ℓ prime, ∃ T : Kummer P ℓ, ∀ k : Type finite, X : Scheme, f : X ⟶ Spec k`
with `[Smooth f]`, `Projective f`, `krullDim X ≤ 2`, `∀ Ω` algebraic closure, `(ℓ : k) ≠ 0`:
`Set.range (cycleQ f Ω T h) = {x : T.HQ (bar f Ω) | T.pullQ (galMap f (geometric k Ω)) x = x}`. Its objects:

- `EtSh X = Sheaf X.smallEtaleTopology AddCommGrpCat` and `H F i = Sheaf.H F i`: exactly the target of
  `SheafHTransport.hEquivU` (`../transport/ExtTransport.lean`);
- `Gm X`: a sheaf with `sections U : F(U) ≃+ Additive Γ(U, 𝒪)ˣ`, compatible with restriction (`res`): pinned up to
  isomorphism by its sections;
- `Kummer P ℓ` (data, existentially quantified, but pinned by its axioms): `F X n` with `incl : F X n ⟶ 𝔾_m` mono and
  exact against `ℓⁿ` (so `F X n ≅ μ_{ℓⁿ}`), `ses` for ℓ invertible, `transition`, `canonical` (pullback on sections);
  `HZ X` with `proj n : HZ X →+ H (F X n) 2` and `Adic.limit` (`∃!` lift of every compatible family: `HZ X` is the inverse
  limit), `pullZ` with `pullZ_proj`; **`picIso X : P.Pic X ≃+ H (g X).sheaf 1`** and `c1_proj`: the n-th component of
  `c1 x` is `Ext.comp (picIso x) (Kummer extClass)`;
- `Projective f`: a closed immersion `prod.lift f g` with `g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)`.

**Plan change (judgment): close reader B from the comparator, not from `Mu.SurfaceDivisor`.** The Pic piece (hardest
above) disappears: the comparator's Pic is identified with `H¹(𝔾_m)` by `picIso`, and reader B's Pic IS `H¹(𝔾_m)`.
Pieces, hardest first: (a) the Kummer boundary: reader B's `delta` against `Ext.comp _ extClass` through `hEquivU`
(`hEquiv_map`, and `hEquiv_comp_extClass`, proved later in this run: `hEquiv` commutes with composition with the `Ext¹` class of a short exact sequence); (b) rigidity: `g X ≅ congrU (Gm X)`
from `sections`/`res`, `F X n ≅ congrU (mu X (ℓⁿ))` from `incl`/`kernel`/`mono`, `HZ X ≅ Tl` from `Adic.limit`/`Adic.compat`;
(c) pullbacks: `pullZ`, `coeff`, `invImage` against reader B's `pullH`/`muMap`, and `galMap f (geometric k Ω)` against
reader B's `conj σ`; then `range = Gal-invariants` from `range = Frobenius-invariants` plus invariance of cycle classes
under every σ; (d) surface: reader B's `IsProjectiveOver` (closed immersion into `Proj k[x₀..xₙ]`) against `Projective`
(into `Spec k × Proj ℤ[x]`: base change of `Proj`), `SmoothOfRelativeDimension 2` against `Smooth` and `krullDim ≤ 2`.
