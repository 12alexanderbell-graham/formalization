# Blind reading brief: target O, O126 "The isoperimetric profile of the cubic three-torus", O127 "Patterson's first moment for cubic Gauss sums", O128 "Zero entropy does not guarantee a smooth positive-volume model" (OpenAI release; scope documents 354, 023, 152)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `cubictorus/sources/cubictorus.tex` (sha256 prefix baf4ddc22df2de7b); `gausssum/sources/gausssum.tex`
(c8929f8c64c2591c); `smoothmodel/sources/smoothmodel.tex` (ca0b533b21b22ab7). All paths are under
/home/claude/formalization/runs/2026-12-03T0028Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \eqref, \ref, \label are references. Macros: \R, \Z, \N are ℝ, ℤ, ℕ; \Tr the trace z + z̄;
\Rea the real part; \E, \Pp expectation and probability; \one an indicator; \Id the identity.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T0028Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `cubictorus`, `gausssum`, `smoothmodel` (create the directory with `mkdir -p` of that
exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with every
definition written by you from the source (Mathlib's notions may be used where they say what the text says), and the
claims as `theorem reading… : … := sorry`, as literally as possible:
- O126 (cubictorus): the flat torus ℝ³/ℤ³ with its Haar (Lebesgue) probability volume; "finite-perimeter subset" and
  its perimeter (Mathlib has no BV functions or De Giorgi perimeter: say exactly how you define perimeter, e.g. the
  total variation of the indicator as a supremum over smooth compactly supported vector fields of ∫ 1_E div φ with
  ‖φ‖ ≤ 1, on the torus, or lifted to ℤ³-periodic sets in ℝ³; say what is lost); "minimum perimeter" (say how you write
  the infimum and that it is attained, or not); the profile I(V) = min{(36π)^{1/3} v^{2/3}, 2√(πv), 2} with
  v = min(V, 1 − V); "up to an ambient isometry and a null set" (say which isometries of the torus); a ball, a solid
  circular tube about a shortest closed geodesic, a slab between coordinate tori, as subsets of the torus. State as
  separate theorems: the profile (for V ∈ (0, 1) the infimum of perimeters over finite-perimeter sets of volume V equals
  I(V), and it is attained), the classification for 0 < V ≤ 1/2 (every minimizer is, up to an isometry and a null set,
  the listed region for its range), "both types occur at each common endpoint" and "no further equality cases", and the
  complements for V > 1/2.
- O127 (gausssum): ω = e^{2πi/3}, 𝒪 = ℤ[ω] (say how you write it: Mathlib's `EisensteinInt`-like structures if they
  exist, a subring of ℂ, or ℤ[X]/(X² + X + 1); say which), the norm, primary elements (≡ 1 mod 3), primes of 𝒪, the
  cubic residue symbol χ_b for primary b (say how you define it, for prime b at least: the unique cube root of unity
  ≡ v^{(N b − 1)/3} mod b, zero on nonunits), the normalized Gauss sum G(b) (sum over v mod b: say how you index the
  residues), c_* = (2π)^{2/3}/(3Γ(2/3)). State as separate theorems: Theorem 1.1 (the asymptotic over primary primes
  with N π ≤ X, as a little-o in Mathlib's `Asymptotics` or with an explicit ε, X₀ form), the log-weighted form, the
  rational-prime consequence with S_p (sum over x mod p of e(x³/p), p ≡ 1 mod 3), and the angular section's theorem (label thm:angular; each fixed angular
  mode ℓ: the comparison and, for ℓ ≠ 0, the cancellation).
- O128 (smoothmodel): an ergodic invertible measure-preserving transformation of a standard nonatomic probability space
  (say how you write "standard nonatomic": isomorphic mod null sets to [0, 1] with Lebesgue measure, or Mathlib's
  `StandardBorelSpace` with a nonatomic probability measure, and why); Kolmogorov–Sinai entropy h_μ(T) as the supremum
  over finite measurable partitions of the limit of (1/n) H(⋁ T^{−j}P) (say how you write the limit: a `Tendsto` with
  the value, a limsup, or an infimum by subadditivity; avoid a junk value when the supremum is over an unbounded set);
  a smooth positive-volume model: a compact C^∞ manifold of finite dimension (with smooth boundary allowed, not
  necessarily orientable: say what Mathlib structure you use, e.g. `IsManifold` with a model with corners for the
  half-space, and what you lose), a probability measure with strictly positive smooth local densities, a C^∞
  diffeomorphism preserving it, and a measure-preserving isomorphism F between invariant conull sets with F ∘ T = S ∘ F
  (F and F⁻¹ measurable, no continuity). State as separate theorems: Theorem 1.1 (existence of (X, μ, T) ergodic,
  invertible, h = 0, with no smooth positive-volume model in any finite dimension, with or without boundary) and the
  abstract's sentence if you read more into it.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0 then), `deriv`/`fderiv` of
non-differentiable maps (0 then), Bochner integrals of non-integrable functions (0 then), almost-everywhere equality
hidden by `Lp` classes, `Matrix.det` of a non-invertible matrix in a real power, division of polynomials) and say how.
Write no decimals or fractions in a `/-! -/` module doc. Check each file compiles: `cd /home/claude/formalization &&
export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the reading theorems; allow a few minutes
per compile; compile one file at a time). Reply with the three paths and a one-line summary each; do not commit.
