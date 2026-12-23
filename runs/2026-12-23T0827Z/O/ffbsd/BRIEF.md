# Blind reading brief: target O, OpenAI release update of 2026-12-19 (rev 25d68c071): the FunctionFieldBSD challenge

Committed before any reader runs (run 2026-12-23T0827Z, auditor under 48.4). Readers A (Opus), B (Sonnet), C (Haiku),
each alone. The session that wrote this brief has NOT printed or read the frozen Lean statement; it has read the
program's one-paragraph descriptions of it (an earlier run's summary). This brief gives only the claim's name and the
standard textbook definitions in their usual notation, and makes no choice for you.

**Claim.** The release has a comparator challenge named `FunctionFieldBSD`. The claim is *the conjecture of Birch and
Swinnerton-Dyer for abelian varieties over global function fields, in full*: for every global function field K, every
abelian variety A over K and every prime ℓ different from the characteristic p of K,

1. (rank) ord_{s=1} L(A, s) = rank_ℤ A(K);
2. (Sha) Ш(A/K) is finite;
3. (leading term) the leading coefficient of L(A, s) at s = 1 is given by the formula below.

**Standard definitions (textbook notation; e.g. Tate, "On the conjectures of Birch and Swinnerton-Dyer and a geometric
analog", Sém. Bourbaki 306 (1966); Milne, Arithmetic Duality Theorems, Ch. I §6 and Ch. III; Kato–Trihan, Invent. Math.
153 (2003); the statement in §2.1 of arXiv:1806.01961):**

- *Global function field.* K is a field finitely generated of transcendence degree 1 over a finite field, with
  constant field 𝔽_q (the algebraic closure of 𝔽_p in K, q = p^f). Equivalently K = 𝔽_q(C) for a smooth, projective,
  geometrically connected curve C over 𝔽_q, of genus g. The places v of K are the closed points of C (equivalently the
  nontrivial valuations of K trivial on 𝔽_q); k(v) is the residue field, deg v = [k(v) : 𝔽_q], q_v = #k(v) = q^{deg v},
  and K_v the completion of K at v.
- *Abelian variety.* As usual: a geometrically integral, separated scheme of finite type over K that is proper over K,
  with morphisms of K-schemes m : A ×_K A → A, inv : A → A and e : Spec K → A making A a group object in K-schemes.
  d = dim A. The dual abelian variety is A^∨ = Pic⁰_{A/K}. A(K) is finitely generated (Lang–Néron, the constant field
  being finite); r = rank_ℤ A(K) = rank_ℤ A^∨(K).
- *L-function.* For ℓ ≠ p, T_ℓ A = lim_n A(K̄)[ℓⁿ], V_ℓ A = T_ℓ A ⊗_{ℤ_ℓ} ℚ_ℓ (dimension 2d), and
  H¹(A_K̄, ℚ_ℓ) = Hom_{ℚ_ℓ}(V_ℓ A, ℚ_ℓ) with the contragredient action of Gal(K̄/K). For each place v choose an
  embedding K̄ → K̄_v over K; this gives the decomposition group D_v ≅ Gal(K̄_v/K_v) ⊂ Gal(K̄/K), the inertia subgroup
  I_v ⊂ D_v (acting trivially on the residue field of K̄_v), and a geometric Frobenius Fr_v ∈ D_v (inducing
  x ↦ x^{1/q_v} on the residue field), well defined modulo I_v. Then
  L_v(A, T) = det(1 − Fr_v · T | H¹(A_K̄, ℚ_ℓ)^{I_v}) (a polynomial with integer coefficients, independent of ℓ ≠ p and
  of the choices), and L(A, s) = ∏_v L_v(A, q_v^{−s})^{−1}. The product converges for Re s > 3/2 and is a rational
  function of q^{−s} (Grothendieck); ord_{s=1} and the leading coefficient are taken for this rational function (as a
  meromorphic function of s, or equivalently in the variable u = q^{−s} at u = 1/q).
- *Sha.* Ш(A/K) = ker( H¹(K, A) → ∏_v H¹(K_v, A) ) over every place v, where H¹(F, A) = H¹(Gal(F̄/F), A(F̄)) is
  continuous Galois cohomology (Krull topology, discrete A(F̄); F̄ a separable or an algebraic closure, as you choose
  and justify) and the maps are restriction along D_v → Gal(K̄/K) composed with A(K̄) → A(K̄_v).
- *Néron model.* 𝒜 → C is the Néron model of A: a smooth, separated group scheme of finite type over C with generic
  fibre A, such that every K-morphism from the generic fibre of a smooth C-scheme Y to A extends uniquely to a
  C-morphism Y → 𝒜 (Néron mapping property). Φ_v is the group of connected components of the special fibre 𝒜_{k(v)},
  and c_v = #Φ_v(k(v)) (Tamagawa number; c_v = 1 for all but finitely many v); τ(A) = ∏_v c_v.
- *Differential height / Lie bundle.* ω_A = e^*Ω^d_{𝒜/C} (pullback along the zero section of the top exterior power
  of the relative differentials), a line bundle on C; H(A) = q^{deg ω_A}. Equivalently, with Lie 𝒜 = the Lie algebra
  bundle of 𝒜 on C (dual of e^*Ω¹_{𝒜/C}) and χ(C, Lie 𝒜) = dim_{𝔽_q} H⁰(C, Lie 𝒜) − dim_{𝔽_q} H¹(C, Lie 𝒜), Riemann–Roch
  gives q^{χ(C, Lie 𝒜)} = q^{−deg ω_A − d(g−1)} = 1 / (H(A) · q^{d(g−1)}).
- *Regulator.* ⟨ , ⟩ : A(K) × A^∨(K) → ℝ is the Néron–Tate height pairing (canonical height attached to the Poincaré
  bundle on A × A^∨). Reg(A) = |det(⟨P_i, Q_j⟩)| for ℤ-bases P_1..P_r of A(K)/tors and Q_1..Q_r of A^∨(K)/tors.
  Heights over K take values in ℚ · log q; write Reg_q(A) for the regulator of the pairing divided by log q (a rational
  number), so Reg(A) = (log q)^r · Reg_q(A).
- *Leading term formula.* With r as above, the claim is
  lim_{s→1} L(A, s) / (s − 1)^r = #Ш(A/K) · Reg(A) · τ(A) · q^{χ(C, Lie 𝒜)} / ( #A(K)_tors · #A^∨(K)_tors ),
  equivalently, with L*(A) = (1/(log q)^r) · (1/r!) · (d/ds)^r L(A, s)|_{s=1},
  L*(A) = Reg_q(A) · #Ш(A/K) · τ(A) / ( H(A) · q^{d(g−1)} · #A(K)_tors · #A^∨(K)_tors ).

You have NOT seen, and must not look for, any Lean formalization of this claim outside Mathlib: not OpenAI's
release, not any file under `/home/claude/ext/` except Mathlib's sources, not `runs/` other than your own folder, no
web. You may read Mathlib at `/home/claude/ext/pin/.lake/packages/mathlib` (the Mathlib of OpenAI's pin) for general
notions: `FunctionField`, `AlgebraicGeometry.Scheme`, `Spec`, `CategoryTheory.Over`, pullbacks, morphism properties
(`IsSmooth`, `IsProper`, `IsSeparated`, `LocallyOfFiniteType`, `QuasiCompact`, `GeometricallyIntegral` if present),
group objects (`CategoryTheory.GrpObj`, `CategoryTheory.MonObj`), sheaves of modules and sheaf cohomology if present,
`AlgebraicClosure`, `SeparableClosure`, `Field.absoluteGaloisGroup` (and `.map`, `.mapOfAlgebra`), `krullTopology`,
`IsDedekindDomain.HeightOneSpectrum` and `adicCompletion`, `Valuation`, `PadicInt`, `Padic`, `Polynomial`,
`LinearMap.charpoly`, `Matrix.det`, `Module.finrank`, `Real.log`, `iteratedDeriv`, `meromorphicOrderAt`, `Nat.card`.
Do not open Mathlib files whose name contains `Sha`, `Selmer`, `TateShafarevich`, `BSD`, `Neron` or `AbelianVariet`
(if any exist).

Write ONE Lean 4 file, `import Mathlib` only, at `runs/2026-12-23T0827Z/O/ffbsd/<your letter>/reading.lean`, inside
`namespace ReaderFFBSD<your letter>` (`ReaderFFBSDA`, `ReaderFFBSDB`, `ReaderFFBSDC`), with every definition the claim
needs written by you from the definitions above (Mathlib's general notions only), and the three claims as
`theorem reading_ffbsd_rank : … := sorry`, `theorem reading_ffbsd_sha : … := sorry` and
`theorem reading_ffbsd_leading : … := sorry`, as literally as possible (quantified over every global function field,
every abelian variety over it, every ℓ ≠ p, and every auxiliary choice your statement depends on). If some piece cannot
be defined from Mathlib (for instance the Néron model, the dual abelian variety, the Néron–Tate pairing, the curve C,
or ℓ-adic cohomology), define it with an explicit structure of data and axioms that pins it (say why the axioms
determine it, up to the isomorphism that matters for the claim) rather than leaving it free, and say so. Fix and
justify, in a comment block below the code:
- the global function field, its constant field, its curve C (if used), places, completions, residue fields, q_v;
- what an abelian variety is in your file, its dual, and A(K);
- T_ℓ A, V_ℓ A or H¹(A_K̄, ℚ_ℓ), the decomposition and inertia groups, the Frobenius, the local factors and L(A, s);
  how ord_{s=1} and the leading coefficient are defined (a function of s, or of u = q^{−s});
- Ш and its local conditions;
- the Néron model, Φ_v and c_v, ω_A or Lie 𝒜 and χ, the height pairing and the regulator (and the log q convention);
- the quantifiers, and which choices (ℓ, embeddings, bases, models) your statements quantify over and why the claim
  does not depend on them;
- junk values: a pinned object that no abelian variety has (so a claim is vacuous) or that every structure has, an
  `ord` or a limit that is junk (0 for a function with no limit, `Nat.card` of an infinite type = 0, division by 0), a
  rank of a non-finitely-generated group, an empty set of places, ℓ = p admitted. Say why your claims cannot be
  trivially true.

Check names and arities in Mathlib's source. Check the file compiles: `cd /home/claude/ext/pin && export
PATH=$HOME/.elan/bin:$PATH && timeout 1500 lake env lean -DautoImplicit=false <absolute path of your file>` (run it in
the background with output to a file inside your folder and poll it if one call may exceed ten minutes; `sorry` only
in the three claim theorems). No git commands. Reply with the file path, the three theorems' statements, and one line
each for the field and places, the abelian variety and dual, the L-function, Ш, the Néron model and Tamagawa numbers,
the height and regulator, and the quantifiers.
