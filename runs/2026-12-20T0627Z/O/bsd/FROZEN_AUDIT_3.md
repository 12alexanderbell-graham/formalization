# O176: the definitions behind ShaAV, FunctionFieldBSD and TateDivisorsSurface, printed and read (run 2026-12-20T0627Z)

Main session, not blind. Everything below was printed at OpenAI's pin (Lean 4.34.1, Mathlib d13f23b) from the
challenge modules' own .olean files (statement-probe builds `ext-build-O-ffbsd-stmt`, `-O-tatediv-stmt`,
`-O-shaav-stmt` of run 50583203370), with the probe files in `probe/`. openai/math itself was not read.

## What was open before this run

Run 0427Z's referee (Sonnet) called FunctionFieldBSD "faithful with gaps" because 20 definitions were not printed
(Line/Coboundary, EtSh/Const/Sheaf.H, InverseImage.pull, Zar/thick/thin, orderAt, Component.Fixed, AlgTrivial/reindex,
Place.Inertia/ResidueAction/semi/closure, the cast in `↑ℓ ≠ 0`). ShaAV's referee named the topology of the absolute
Galois group. Tate had no referee.

## Printed this run (files in this folder)

- `frozen_ffbsd_defs.txt`: 90 definitions of the FunctionFieldBSD challenge, every one the referee named.
- `frozen_ffbsd_defs2.txt`: `Adic.HQ` (= HZ ⊗ ℚ_ℓ), `pullQ` (base change of pullZ), `Curve.K`, `η`, the cast in
  `LocalPolynomials` (**`(↑ℓ : Curve.K B) ≠ 0`, so ℓ = p is excluded**), `instHasExtEtSh` (proved in the challenge,
  standard axioms), `Sheaf.H` (Mathlib: Ext from the constant sheaf ℤ).
- `frozen_ffbsd_instances.txt`: every `B.Generic` instance in the statement (in Completions, Restrictions, Sha,
  LocalPolynomials) is `Curve.canonical B` (function field, generic point, canonical stalk maps). No prover choice.
- `frozen_ffbsd_projective.txt`: `Projective f` = closed immersion of (f, g) into Y × Proj ℤ[x_ι], ι finite (real
  projectivity; with g arbitrary it would have meant only "separated").
- `frozen_tate_defs.txt`, `frozen_tate_defs2.txt`, `frozen_tate_defs3.txt`: Gm, Extension, Kummer (μ_{ℓⁿ} as the
  kernel of ℓⁿ on G_m, picIso to H¹(G_m) through the extension class of the line bundle's torsor, c1 the Kummer
  boundary), et/etUnit/leEt/unitMap/unit, InverseImage (all fields), `InverseImage.pull` (a definition:
  Ext.mapExactFunctor of the left adjoint, with the constant-sheaf iso), `onSections` (the adjunction transpose),
  Projective (Proj ℤ[x_ι]), and the Preorder on scheme points (Mathlib's `Scheme.instPreorder…`).
- `frozen_shaav_binders.txt`, `frozen_shaav_topology.txt`: the two place families are
  `NumberField.InfinitePlace k` (with `InfinitePlace.Completion`) and `HeightOneSpectrum (𝓞 k)` (with
  `adicCompletion`): every place, finite and infinite, once. The topology on `Field.absoluteGaloisGroup ℚ` is
  `krullTopology` (checked by `rfl`); the module A(k̄) is discrete; the cohomology is continuous homogeneous cochains.

## Reading (main session)

FunctionFieldBSD, the definitions the referee could not see:
- Line is a Čech 1-cocycle of units on a point-indexed open cover (cocycle in germs); Coboundary is
  ∃ u, g_ij = u_j/u_i in germs; so Pic = Čech H¹(O*). Not trivially true.
- orderAt L a v = ord_v(a · g_{v,η}): the order at v of the rational section that is a in the chart at the generic
  point. Degree = Σ_v log q_v · ord_v, so degree(L) = deg L · log q; a sign error would only negate heights, and the
  regulator takes |det|.
- Component.Fixed: Galois-fixed connected components of N ×_B Spec κ(v)‾; c_v = #Φ_v(κ(v)), the Tamagawa number.
- Family0/AlgTrivial/Dual: rigidified along 0, algebraically trivial on every geometric fibre (a connected family
  joining it to 0): Pic⁰; the universal such family is the Poincaré bundle on A × A^∨.
- Place.ResidueAction m σ: σ(x)^m ≡ x mod the maximal ideal of the integral closure; Inertia (m = 1) and Geometric
  (m = q_v: σ acts as Frob⁻¹ on the residue field). The operator is the pullback along id × Spec σ. Checked by hand
  (and by the Opus referee independently): for σ geometric this is the pullback along the relative Frobenius, so
  det(1 − (t/q_v)·σ) at t = q_v^{1−s} is det(1 − Frob_geom q_v^{−s} | H¹(A_K̄, ℚ_ℓ)^{I_v}), the standard factor.
- LieBundle: sections over affine U = ker(G(O(U)[ε]) → G(O(U))) = Lie(N)(U); χ = h⁰ − h¹ over F_q (card = q^dim).
- Projective, Coboundary, InverseImage.pull, Sheaf.H, Const: standard.
No junk value and no degenerate witness found.

TateDivisorsSurface: the Opus referee's one degenerate witness (pull := 0 if `pull` were a free field) is impossible:
`pull` is a definition from the left adjoint `star`, which is unique up to unique iso, and `constant` is pinned by
`canonical`; `onSections` is the adjunction transpose, so `coeff` is pinned by `Kummer.canonical`; Projective maps
to Proj ℤ[x_ι]. Frobenius-fixed = Galois-fixed (continuous action, Frobenius topologically generates). Integral
version: equivalent to the rational one for divisors (referee's argument, Kummer sequence and Lang).

ShaAV: every place included, Krull topology, discrete module, restriction to decomposition groups (equal kernel to
the standard Sha by the injectivity argument both referees give).

## Referees this run (Opus; each shown only printed text; `referee/`)

- FunctionFieldBSD (`REFEREE_FFBSD_OPUS.md`): FAITHFUL WITH GAPS. Every witness pinned; Frobenius convention
  checked independently; gaps: Mathlib's order on scheme points (`Good.codim`), `Scheme.ord`, the bodies of the three
  challenge instances, Mathlib's Sheaf.H/meromorphicOrderAt/HasProd. Its judgment: an error there would make the
  statement false or unprovable, not weaker.
- TateDivisorsSurface (`REFEREE_TATE_OPUS.md`): FAITHFUL WITH GAPS after `frozen_tate_defs2.txt`; the gaps it then
  named (onSections, the codomain of g, the order on points) are printed in `frozen_tate_defs3.txt` (transpose;
  Proj ℤ[x_ι]; Mathlib's instance). Not re-shown to the referee.
- ShaAV (`REFEREE_SHAAV_OPUS.md`): EQUAL WITH GAPS after `frozen_shaav_binders.txt` (places confirmed); remaining:
  mapOfAlgebra, cochainsMap, GeometricallyIntegral, the monoidal structure on Over (Spec k), all Mathlib; any junk
  there would make the statement stronger, not trivially true. `mapOfAlgebra` printed in `frozen_shaav_topology.txt`.

Agreement: for each of the three statements, two referees of two models (Sonnet in 0427Z, Opus here) and the main
session read the statement as the standard conjecture. These are judgment links, not Lean facts.
