# Blind reading brief: target O, O138 "A CH obstruction to a prescribed categoricity threshold", O139 "Sharp one-third stability of Brenier maps", O140 "Global uniqueness for the smooth isotropic elasticity inverse problem" (OpenAI release; scope documents 240, 374, 372)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `chobstruction/sources/chobstruction.tex` (sha256 prefix 5e287a634ad382db); `brenier/sources/brenier.tex`
(eb194476490bb313); `elasticity/sources/elasticity.tex` (c176484297386cd5). All paths are under
/home/claude/formalization/runs/2026-12-03T0628Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0628Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `chobstruction`, `brenier`, `elasticity` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says), and
the claims as `theorem reading… : … := sorry`, as literally as possible:
- O138 (chobstruction): set-sized structures in a finitary relational language (say how you write the language, its
  cardinality |τ|, structures, substructures and isomorphisms, and in which universe models live); an abstract
  elementary class (aec:definition: every axiom as printed, including closure under isomorphisms of objects and of the
  strong-substructure relation, coherence, unions of chains of every nonzero ordinal length and smoothness, the
  downward Löwenheim–Skolem property with θ ≥ |τ| + ℵ₀); LS(K) as the least such infinite θ (say how you avoid a junk
  infimum); I(K, κ) or "categorical in κ" (with existence, as the excerpt says) and "two nonisomorphic models of
  cardinality κ"; the beth function from ℵ₀, h(κ) = ℶ_{(2^κ)^+} (successor cardinals as initial ordinals: say how), CH.
  State as separate theorems: Theorem thm:main (CH ⇒ ∃ K in a countable relational language with (i), (ii), (iii)),
  with ℶ_{ω₂} = H(K) as printed; the "in particular" sentence (λ = Λ⁺ > H(K) is a categoricity cardinal and downward
  transfer to H(K) fails); and the negation under CH of the prescribed-threshold transfer (eq:target) for AECs in
  countable languages, or for all AECs, as you read it. Corollary cor:consistency speaks of formal consistency
  (Con(ZFC)); say whether you can state it in Lean and, if not, why.
- O139 (brenier): d ≥ 2, a compact convex K ⊂ ℝ^d with nonempty interior and the uniform probability measure ρ on K;
  a nonempty compact Y and Prob(Y) (Borel probability measures supported on Y: say how you write "supported on");
  couplings Π(μ, ν); W₂ as an infimum (say in which type and how an empty or infinite infimum is handled, and how you
  take the square root); the quadratic optimal transport map T_μ (a measurable map with T_#ρ = μ minimizing the
  cost; the excerpt says it is unique up to a ρ-null set: say whether your statement asserts existence and uniqueness
  or picks a map, and how), and ‖T_μ − T_ν‖_{L²(ρ)} (say how you avoid a junk integral). State as separate theorems:
  the estimate of main:stability (for every K, Y a finite constant C(K, Y), for all μ, ν ∈ Prob(Y)); "the exponent
  1/3 cannot be replaced by any larger exponent in general, even for K = Y = [−1, 1]^d and targets with exactly three
  atoms" (say exactly which quantifiers you read: for every larger exponent and every constant, some pair of
  three-atom targets violates it); and the abstract's sentences, including "the constant is uniform over all targets
  supported in a fixed compact set".
- O140 (elasticity): a bounded connected domain Ω ⊂ ℝ³ with C^∞ boundary (Mathlib has no smooth-boundary predicate:
  define one, e.g. by local charts flattening the boundary, and say why it is the usual notion); λ, μ ∈ C^∞(Ω̄) (say
  how: restrictions of smooth functions on a neighbourhood of Ω̄, or another choice you name) with μ > 0 and
  3λ + 2μ > 0 on Ω̄; H¹(Ω; ℝ³) and the trace space H^{1/2}(∂Ω; ℝ³) (Mathlib has neither: say how you define them,
  e.g. H¹ as a closure of smooth jets in L² and boundary data as H¹ modulo H¹₀, and what is lost); strain e(u),
  stress, div; the weak solution u_f with trace f and the displacement-to-traction map Λ_{λ,μ} through the energy
  pairing (eq:physical-dn) (say how you handle existence and uniqueness of u_f: assumed, proved, or chosen, and how
  you avoid `Classical.choose` of an unproved existence). State as separate theorems: Theorem thm:main
  (Λ_{λ₁,μ₁} = Λ_{λ₂,μ₂} ⇒ λ₁ = λ₂ and μ₁ = μ₂ throughout Ω); the excerpt's claim that for each f there is a unique
  u_f (eq:energy-positivity gives it); and the abstract's sentence.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ) and say how. Write no decimals or fractions in a
`/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH &&
lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes per compile; compile one file at a
time). Reply with the three paths and a one-line summary each; do not commit.
