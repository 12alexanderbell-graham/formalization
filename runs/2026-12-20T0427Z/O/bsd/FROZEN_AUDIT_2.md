# O176: first reading of the other three frozen statements (run 2026-12-20T0427Z)

Source of the text: our own CI's build of each challenge module alone (statement probes O-shaav-stmt, O-ffbsd-stmt,
O-tatediv-stmt, run 50584079620; `fetch_build.sh`, `#print` at the pin, Lean 4.34.1 + Mathlib d13f23b), printed
verbatim in `frozen_shaav_print.txt`, `frozen_ffbsd_print.txt`, `frozen_ffbsd_structures*.txt`,
`frozen_tate_print.txt`, `frozen_tate_structures.txt`. Not a replay: these lines check nothing about the proofs; their
axiom/compare check fails by design. This is the main session's reading (one reader, not blind, no referee yet): a plan
for referees and closures, not a verdict. No blind readings exist for these three (their objects, étale cohomology,
Néron models, abelian varieties as schemes, are absent from Mathlib, so a blind reader cannot write them; the audit
starts from the frozen definitions, PROMPT note of run 2026-12-20T0227Z).

**What the four claims are, in the literature (stated once):** finiteness of Sha for every elliptic curve over ℚ and
for every abelian variety over every number field (the Tate–Shafarevich conjecture), the rank part of BSD over ℚ
(Clay Millennium problem), BSD with Sha finite for every abelian variety over every global function field, and the
Tate conjecture for divisors on every smooth projective surface over a finite field are all open problems as far as
this program knows. If OpenAI's proofs replay (match, standard axioms, two kernels) against statements that mean
what they say, that is a machine-checked solution of each. Whether the mathematics is right is what the kernel
decides; what this file decides is only whether the statements say those things.

## `ComparatorChallenges.ShaAV`: `SAV.AbVar.finite_tateShafarevich`

    ∀ (k : Type) [Field k] [NumberField k] (A : SAV.AbVar k), Finite ↥A.tateShafarevich

- `SAV.AbVar k`: a structure: an object of `Over (Spec k)` with `IsProper`, `GeometricallyIntegral` and a
  `GrpObj` structure. That is the standard definition of an abelian variety (a proper geometrically integral group
  scheme over a field; smoothness follows in characteristic 0). Commutativity is a THEOREM of the challenge
  (`instIsCommMonObjOverSchemeSpecOfSch`, standard axioms at the pin), not a field.
- Points `A.Point R = Additive (Spec R ⟶ A.sch)` over `Spec k`; Galois module `A(k̄)` (discrete), action through
  `A.map σ`.
- `A.tateShafarevich` has the same shape as the elliptic-curve one (`FROZEN_AUDIT.md`): ⨅ over infinite places
  (`v.Completion`) and finite places (`adicCompletion`) of the kernels of restriction
  H¹(G_k, A(k̄)) → H¹(G_{k_v}, A(k̄)). Same local-coefficient question as for `ShaFiniteness`; the referee's argument
  of run 0227Z (the image of A(k_v) in (A(k̄_v)/A(k̄))^{G_v} is divisible; for an abelian variety A(k_v) still has an
  open subgroup ≅ ℤ_p^g by the formal group, and A(k_v ∩ k̄) is dense) carries over in plain words: **to be confirmed
  by a referee shown only these definitions**.
- Junk scan (`junk_scan.sh`): not run on this build yet (it reports only junk-prone operations inside outside
  definitions; the ℚ version reached one `iInf`, an infimum of subgroups over a non-empty set of places, not junk).
- Non-vacuity: the trivial group scheme Spec k is an `AbVar k`; a non-trivial one (an elliptic curve as a projective
  scheme) is not constructible from Mathlib today. The statement is ∀ A, so a trivial instance trivializes nothing.

## `ComparatorChallenges.FunctionFieldBSD`: `…Comparator.birch_swinnerton_dyer`

    ∃ (P : Picard) (T : AllPrimes), ∀ (B : Curve), ∃ (_ : B.Good) (_ : B.Completions) (d : B.Degrees P),
      (∀ v, v.Setup) ∧ ∀ (A : AV B.K), ∃ (R : Restrictions A) (V : ∀ M : Neron A, VolumeData M),
        Finite (Sha A R) ∧ Module.Finite ℤ A.points ∧ Finite A.tor ∧ (∃ D F, Dual P A D F) ∧ (… uniqueness of the
        Néron–Tate pairing and the regulator …) ∧ Nonempty (Neron A) ∧ (∃! pol, LocalPolynomials T A pol) ∧ (…
        rational continuation …) ∧ ∀ D F h reg pol num den M, … →
          Meromorphic f ∧ meromorphicOrderAt f 1 = A.rank ∧ c ≠ 0 ∧ f(s)/(s − 1)^rank → c,
      f = L B num den,  c = #Sha · reg / (#A_tor · #D_tor) · q^χ · ∏ᶠ_v c_v

`Curve`: a scheme X smooth, projective, geometrically connected, of Krull dimension 1 over a finite field k. The
function field K, the generic point and the stalk maps are canonical (`Curve.canonical`: `B.X.functionField`,
`fromSpecStalk (genericPoint)`), not chosen.

**The existential prefix is the point to audit**: P (Picard functor), T (ℓ-adic H¹ for every ℓ), the completions,
the degree map d, the restriction data R (hence Sha), the volume data V are all chosen by the prover. Each is a
structure of data plus axioms; the statement is faithful only if every witness is the standard object up to the
isomorphisms the conclusion cannot see. First pass, field by field (plain words):

| witness | what its axioms force | pinned? |
|---|---|---|
| `P : Picard` | `cl : Line X → Pic X` surjective, `cl L = cl M ↔ Coboundary (ratio L M)`, subtraction by `ratio`, pullback by `inverseImage`: Pic X = line bundles (cocycles on point-indexed atlases) modulo coboundaries, with its group law | yes, up to unique iso |
| `T ℓ : AdicOne ℓ` | `F X n ≅` constant `ZMod ℓ^n` with the reduction maps; inverse image a left adjoint of pushforward (unique up to iso), exact, constant-preserving; `HZ X` the unique-limit of `H¹(F X n)` (`limit`, `compat`), ℤ_ℓ-action by `smul` | yes (H¹_et(X, ℤ_ℓ) as the inverse limit) |
| `B.Completions` | `Ohat v ≃+* AdicCompletion` of the stalk, `Kv v` its fraction field, `localization` compatible | yes, up to iso |
| `d : B.Degrees P` | `degree (cl L) = ∑ᶠ_v log(q_v) · ord_v(a · L)` for every rational section a; `cl` surjective | yes (degree in natural-log units) |
| `R : Restrictions A` | `globalA`, `localA v`: étale sheaves over Spec K, Spec K_v whose sections ARE the points of A (`sections` iso, `res`); `inverseImage v` a left adjoint; `coeff v` fixed by `canonical`; `restriction v` fixed by `pull` | yes: Sha A R = ker(H¹_et(K, A) → ∏_v H¹_et(K_v, A)), the standard Sha (local coefficients A over K_v, unlike the ℚ challenge) |
| `V M : VolumeData M` | `lie`: a Zariski sheaf whose sections inject onto the tangent vectors at the identity (`tangent`, `inj`, `image`, `restriction`); `dim i` fixed by `#H^i(lie) = q^{dim i}` | yes; χ = dim H⁰ − dim H¹ of Lie of the Néron model |
| `Neron A` | smooth separated quasi-compact commutative group over X with generic fibre A and the Néron mapping property (`mapping`, `∃!`) | yes, up to unique iso |

Other definitions read: `Neron.c v` = #(component group fixed points) (Tamagawa number); `LocalPolynomials`:
P_v(t) = det(1 − (t/q_v)·σ | H¹(A_K̄, ℚ_ℓ)^{I_v}) for geometric Frobenius σ, all ℓ ≠ p, evaluated at t = q_v^{1−s}
(`atShift`), so the Euler factor is det(1 − σ q_v^{−s})^{−1} (the char. polynomial of geometric Frobenius on H¹
equals that of arithmetic Frobenius on V_ℓ); `Continuation`: the Euler product converges to num/den(q^{1−s}) on some
half-plane; regulator |det⟨x_i, y_j⟩| on bases modulo torsion of A(K) and of the dual; the leading-term formula is
Kato–Trihan's form of BSD with q^{χ(Lie)}. **First-pass verdict: the interface is pinned field by field; the statement
reads as BSD (rank, finiteness of Sha and the leading-term formula) for every abelian variety over every global
function field.** To confirm: a referee from a different model shown only the printed structures, one question per
row of the table (is every witness the standard object up to an isomorphism the conclusion is invariant under?),
and the two definitions not yet printed here: `Curve.Place.semi` (the Galois action on H¹) and `Curve.Place.Inertia`.

## `ComparatorChallenges.TateDivisorsSurface`: `…tate_divisors_surface` and `…_integral`

    ∃ (P : Picard), ∀ ℓ prime, ∃ (T : Kummer P ℓ), ∀ finite field k, ∀ X smooth projective over k with
      krullDim X ≤ 2, ∀ Ω an algebraic closure of k, ∀ ℓ ≠ 0 in k:
        range (cycleQ : Pic X ⊗ ℚ_ℓ → H²(X_Ω, ℚ_ℓ(1))) = {x | Frobenius fixes x}      (and the ℤ_ℓ version)

- `Kummer P ℓ` extends `Adic ℓ 2` (H² as the inverse limit) with a G_m sheaf `g X`, `F X n` the kernel of ℓ^n on it
  (`mono`, `kernel`, `ses` when ℓ is a unit): μ_{ℓ^n}, so the coefficients are ℤ_ℓ(1); `picIso : Pic X ≃ H¹(G_m)`
  compatible with `cl` (`picIso_cl`); `c1` fixed by `c1_proj` (the Kummer boundary). Pinned, as far as this reading
  goes.
- `cycleQ` maps Pic of X over k (not over Ω) ⊗ ℚ_ℓ, through c1 on X and pullback to X_Ω: the source of Tate's
  conjecture is the k-rational Néron–Severi group, so this is the standard statement. `krullDim ≤ 2` includes curves
  and points (a generalization).
- Open point for the referee: the integral version (ℤ_ℓ coefficients, `HZ`) is in general a different statement; by
  the plain-words argument here the cokernel of Pic X ⊗ ℤ_ℓ → H²(X_Ω, ℤ_ℓ(1))^G embeds in T_ℓ Br(X_Ω), torsion-free,
  so the integral version follows from the rational one; not checked.

## What next (ranked)

1. The replays (run 50584079620, dispatched with the per-library options of `lakefile_conf.py`): if the modules that
   failed in 50572225556 now build, the options were the cause; read each job's verdict line.
2. Referees (different models, only the printed text) for ShaAV's local condition, the FunctionFieldBSD table and the
   Tate integral version.
3. Print `Curve.Place.semi`, `Curve.Place.Inertia`, `Gm`, `Extension`, `EtSh`, `Zar`, `small`, `Const`.

## Referees (run 2026-12-20T0427Z, Sonnet, each shown only the printed files, not this reading)

- **ShaAV** (`referee/REFEREE_SHAAV.md`): **EQUAL (argued)**. At every place H¹(G_{k_v}, A(k̄)) → H¹(G_{k_v}, A(k̄_v)) is
  injective: with F = k̄ ∩ k_v (henselian, G_{k_v} ≅ Gal(k̄/F)) it is H¹(F, A) → H¹(k_v, A), and a torsor with a
  k_v-point has an F-point (implicit function theorem, Krasner, algebraicity; real places by Tarski transfer; complex
  places trivial). `SAV.AbVar` is the standard notion. Gaps it names: the topology on `Field.absoluteGaloisGroup` and
  the definition of `Field.absoluteGaloisGroup.map` (Mathlib's, not printed). Not in Lean.
- **FunctionFieldBSD** (`referee/REFEREE_FFBSD.md`): **FAITHFUL WITH GAPS**. All seven witnesses pinned up to
  conclusion-invariant isomorphism (agrees with the table above); the formula checked by hand on A = E₀ × P¹
  (L(1) = q/N², formula q^χ/N² with χ = 1: Frobenius convention, q^χ, the variable s and natural-log heights agree);
  no junk value (finiteness of Sha, torsion and points is asserted; finite supports forced). Gaps: definitions not
  printed (Line/Coboundary, EtSh/Const/Sheaf.H, InverseImage.pull, Zar/thick/thin, orderAt, Component.Fixed,
  AlgTrivial/reindex, Place.Inertia/ResidueAction/semi/closure, the cast in `↑ℓ ≠ 0`); its judgment: an error in one
  of them would make the statement false or unprovable, not weaker.
- TateDivisorsSurface: no referee yet.

Agreement: the main session's reading and two referees agree on ShaAV and FunctionFieldBSD. These are judgment links
(two readers, one model family for the referees), not Lean facts; the rows stay NOT DONE until the replays pass and
the named gaps are printed and read.
