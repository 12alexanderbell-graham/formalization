# FunctionFieldBSD: OpenAI's own statement next to the comparator (run 2026-12-23T0827Z)

Printed at the pin (Lean 4.34.1, Mathlib d13f23b) on the O-tatediv build (`ext-build-O-tatediv` of coverage run
51297280415, OpenAI 25d68c071; same solution module `OAI.AlgebraicGeometry.FunctionFieldBSD.Comparator` as O-ffbsd), by
importing `OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer` (`PrintTheoremA.lean`, `PrintDefs.lean`,
`PrintDefs2.lean`; verbatim output in the `.txt` files next to them). Done AFTER the three blind readings were committed
(904caef0) and refereed. openai/math's sources were not read; only `.olean`/`.ilean` of the build.

## The statement

`class TheoremA : Prop` (module `OAI.AlgebraicGeometry.FunctionFieldBSD.BirchSwinnertonDyer`) with three fields; its field
`TheoremA.bsd` depends on the standard axioms only (`#print axioms`), and `TheoremA.functionBSD : TheoremA` is the
instance assembled in `Assembly.BirchSwinnertonDyer`; the comparator is derived from it in
`StatementComparison.BirchSwinnertonDyer` (`birch`, private helpers `for_curve`, `formula_eq`, `polys`, `VolumeMatch`).

- `coverage : BSD.Covers`: for every field k, every `X : Over (Sp k)` with `GrpObj X`, `IsProper X.hom`,
  `GeometricallyIntegral X.hom`, there is `G : AGp (Sp k)` with `G.AbVar` (smooth, geometrically connected, PROJECTIVE)
  and `G.over = X` carrying the same group object. This is exactly the readers' definition of an abelian variety (all
  three readers: a `GrpObj` in `Over (Spec K)`, proper, geometrically integral) turned into OpenAI's `AGp`.
- `bsd : ∀ (B : Base) (A : AGp (Sp B.K)), A.AbVar → BSD.Claim B A`, where `Base` = finite field k of characteristic p,
  X projective, smooth of relative dimension 1 and geometrically connected over k, `B.K = X.functionField`; places
  `B.V` = closed points; `v.K = FractionRing (AdicCompletion 𝔪 O_{X,v})`, `v.q = #κ(v)`, `B.q = #k`.
- `BSD.Claim B A`:
  - `sha : Finite (B.Sha A)`, `B.Sha A = ⨅ v, (B.resH1 A v).ker` in `H¹_et(Spec K, A)` (étale cohomology of Spec K with
    coefficients the étale sheaf of A; every closed point);
  - `mw : Module.Finite ℤ A.ratPt`, `torsion : torOrd A.ratPt ≠ 0`;
  - `dual`: a dual D with a biextension, `heights`: `rank A = rank D`, a unique ℚ-valued `IsHeight` pairing h
    (h(x, y) = `absDeg` of the pullback of a model of the biextension along any extension of (x, y) to a section over
    X; `absDeg L = B.deg * L.degree`), a unique regulator;
  - `neron`, `finiteness` (Lie bundle has finite cohomology, c_v ≠ 0, c_v = 1 off a finite set);
  - `polynomials : ∃! P, LocalPolynomials B A P`, with `IsLocalPoly A v.K v.q (P v)`: a geometric Frobenius exists
    (`geomFrob q σ`: σ(x)^q = x for every root of unity x of K̄_v), H = `Et.cohomQ (A over K̄_v) ℓ 1` is finite over ℚ_ℓ
    for every prime ℓ with ℓ ≠ 0 in K, and for every geometric Frobenius σ, P(T) = det(1 − (T/q_v)·σ | H^{I_v})
    (`invSpace` = inertia invariants);
  - `rational`: every such P has a rational continuation (`Continuation`: num/den, Euler product `HasProd` of
    `atShift q_v (P v) s`⁻¹ on some right half-plane; `atShift q P s = P(q^{1−s})`, so the local factor is
    det(1 − q_v^{−s} σ | H^{I_v}): the textbook factor with the geometric Frobenius on H¹);
  - `leading`: for every dual, height, regulator (`|det(log p · h(x_i, y_j))|` over bases mod torsion), local
    polynomials, continuation and Néron model, `BSD.Leading (lValue num den) (rank A) (formula …)`, i.e. the limit of
    L(s)/(s−1)^r is `#Ш · reg / (#A(K)_tors · #D(K)_tors) · q^{lieEuler} · ∏ᶠ c_v` and is nonzero, with
    `rank = Module.finrank ℤ A.ratPt`.

## Reading (this session, after the readings; a judgment, not a Lean fact)

This is the textbook statement of the brief in OpenAI's vocabulary, not the comparator's existential interface:
Ш with every place, the geometric Frobenius on étale H¹ with inertia invariants and the standard local factor, the
regulator with natural logarithms (log p · absolute degree = log q · degree over 𝔽_q, if `B.deg` = [k : 𝔽_p]: to be
printed), the formula with q^{χ(Lie)} and Tamagawa numbers, ord and leading coefficient in s at s = 1. The
characteristic-p point the referee raised for reader C does not arise: Ш is étale H¹ of Spec K, i.e. Galois cohomology
of the separable closure.

## What a closure from `TheoremA` needs (pieces, hardest first)

1. **L-function link** (rank and leading claims of every reader): OpenAI's H = étale H¹(A_{K̄_v}, ℚ_ℓ) as an inverse
   limit with constant coefficients; the readers use Hom(T_ℓ A, ℚ_ℓ) with T_ℓ A from A(K^sep)[ℓⁿ]. The comparison
   H¹_et(A_{K̄}, ℤ/ℓⁿ) ≅ Hom(A[ℓⁿ](K̄), ℤ/ℓⁿ), Galois-equivariantly, is not in Mathlib at the pin; search OpenAI's
   library first (`EtaleCohomology`, `KummerCohomology`, `FrobeniusPolynomials`, `LFunctions` directories).
2. **Ш link** (Sha claims): étale H¹(Spec K, A) ↔ Galois cocycles of K^sep (readers A, B), with the local maps; same
   search first.
3. **Abelian variety link**: `BSD.Covers` (a field of `TheoremA`) gives `AGp` from each reader's structure; then the
   points `A.ratPt` against Hom(Spec K, X) (probe by `rfl` at the concrete objects first, PROMPT note).
4. **Curve link**: reader B's `CurveData` against `Base` (projective vs reader B's notion, smooth of relative dimension 1,
   geometrically integral vs geometrically connected); readers A and C need a curve model of an abstract function field
   (not in Mathlib at the pin).
5. **Universe**: reader A states `Type u`; `Base.k : Type` (UNIVERSE-SPECIALIZED at best; PROMPT note).
