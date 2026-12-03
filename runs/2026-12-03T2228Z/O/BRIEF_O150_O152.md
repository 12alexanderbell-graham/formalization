# Blind reading brief: target O, O150 "The ionization and generalized ionization conjectures (energies; outer-electron radii)", O151 "Directional zero-one law under strict ellipticity; directional transience implies ballisticity", O152 "Exact reconstruction threshold for the three-state symmetric channel" (OpenAI release; scope documents 263, 220, 229)

Committed before any reader runs. Readers A (Opus), B (Sonnet), C (Haiku), each alone, all three families. You have
NOT seen, and must not look for, any Lean formalization of these claims. Read exactly these files and no others: this
brief; `ionization/sources/ionization.tex` (sha256 prefix 53e8034e65ccd5fa); `ionization/sources/radii.tex`
(1134c2ae1d5b5efb); `directional/sources/zeroone.tex` (99b2ee2ff617dcb3); `directional/sources/ballisticity.tex`
(1c3406bf9845193d); `threestate/sources/threestate.tex` (e8493835fe38cb23). All paths are under
/home/claude/formalization/runs/2026-12-03T2228Z/O/. Each excerpt's first line names the lines it copies. Do not list
directories (no `ls`, no `find`), do not use wildcards or globs in any path, do not open or print anything else in the
repository (not even its configuration files) or under /tmp or /home/claude/ext; no web. You may read Mathlib's source
(/home/claude/formalization/.lake/packages/mathlib) for names: search it with the Grep tool (a Bash `grep` may be
refused). \cite, \Cref, \cref, \eqref, \ref, \label are references. Macros are defined in the excerpts where they
appear.

Write each file at exactly /home/claude/formalization/runs/2026-12-03T2228Z/O/<family>/<your letter>/reading.lean, where
<family> is one of the three words `ionization`, `directional`, `threestate` (create the directory with `mkdir -p` of
that exact path). One Lean 4 file per family, `import Mathlib` only, wrapped in `namespace Reader<your letter>`, with
every definition written by you from the source (Mathlib's notions may be used where they say what the text says), and
the claims as `theorem reading… : … := sorry`, as literally as possible:
- O150 (ionization), two papers; keep each paper's definitions separate (`ionization.tex` has N-electron Hamiltonians
  H_{Z,N} for every N with E_Z(0) = 0; `radii.tex` has only the neutral H_Z with N = Z). From `ionization.tex`: the
  state space ⋀^N L²(ℝ³;ℂ²) (functions of N position-spin pairs, antisymmetric under every permutation of the pairs
  with the sign of the permutation, square integrable with the spins summed; say how you encode the spin and the
  measure on the configurations); H_{Z,N} and E_Z(N) = inf σ(H_{Z,N}) for a positive integer Z (Mathlib has no
  unbounded self-adjoint Schrödinger operators: say how you model the spectral infimum, e.g. as an infimum of the
  energy form ½Σ∫|∇_iψ|² − Σ∫Z|x_i|⁻¹|ψ|² + Σ_{i<l}∫|x_i−x_l|⁻¹|ψ|² over normalized antisymmetric states of a class you
  name; say why that infimum is the spectral infimum of the operator the text means, i.e. why your class is the form
  domain or a core of it; how you take the gradient; how every integral is meaningful, since the Coulomb terms are
  singular, without Bochner integrals of non-integrable functions; why the set is nonempty and bounded below, or which
  extended type takes the infimum); E_Z(0) = 0 as printed; I_m(Z) only for integers Z > m ≥ 1 (Z − m with m < Z, no
  truncated subtraction); T = (3/10)(3π²)^{2/3}; 𝒯_Z(ρ) and E^TF_Z(N) as an infimum over nonnegative densities of mass N
  with finite displayed terms (the class 𝒳 = L¹ ∩ L^{5/3} of the 06-fixed-sectors lines; say whether Z and N are real
  or integer in your definition: the introduction writes integer Z, Proposition prop:tf-identification allows real
  charges and real m > 0); I^TF_m(Z); a_TF as characterized by eq:tf-constant (do not define it by `Classical.choose`,
  `limUnder` or `lim` of a limit you have not proved: either state the claims as "there is a > 0 such that
  eq:tf-constant holds for every m > 0 and the claims hold with a", or define it otherwise and state the
  characterization and a_TF > 0 as theorems; say whether Z → ∞ in eq:tf-constant runs through integers or reals and
  whether m ranges over positive integers or positive reals); Theorem thm:main, eq:joint-limit (a limit over pairs of
  integers Z > m ≥ 1 as m → ∞ and Z/m → ∞ jointly, Z/m a real quotient, never ℕ division: state it as a `Tendsto`
  along a filter on pairs that you define, or with ε, a threshold on m and a threshold on Z/m quantified before the
  pair, or along every sequence of pairs; say which and why it is the text's; the positivity a_TF > 0 is part of the
  display), eq:iterated-upper and eq:iterated-lower as two further theorems with the same a_TF (the inner limsup and
  liminf are over integers Z → ∞ with m fixed and Z > m, and are not known in advance to be finite: Mathlib's real
  `limsup`/`liminf` of an unbounded sequence is a junk value, so say how you model them, e.g. in `EReal`, or state the
  boundedness you rely on as part of the claim; the outer limit is m → ∞ through integers as `Tendsto … atTop (𝓝 a)`;
  m^{7/3} as `Real.rpow` of a positive cast). Do not state the companion's first-ionization bound quoted from
  [Foundation] (a cited result), the absence of fixed-m convergence, or the priced-deficit material (not excerpted).
  From `radii.tex`: H_Z on ⋀^Z L²(ℝ³;ℂ²) with its closed bounded-below quadratic form; a normalized (neutral) ground
  state Ψ_Z (say how you define it: a normalized antisymmetric state of the form domain at which the form attains its
  infimum, or an eigenvector at the bottom of the spectrum; the theorem quantifies over every choice of a sequence
  (Ψ_Z)_{Z≥1} of ground states, so a state class too small to contain the ground states the text means makes the
  theorem vacuous: say why yours contains them); ρ_{Ψ_Z} with the factor Z, the spin sum and the Z = 1 convention;
  R_m(Ψ_Z) for integers 1 ≤ m < Z as an infimum over r ≥ 0 (say why the set is nonempty and how the exterior integral
  is real-valued: Bochner integral of an integrable ρ, or `lintegral` and how you avoid `ENNReal.toReal` of ⊤);
  b_TF = (81π²/2)^{1/3}; Theorem intro:main, displays intro:limsup and intro:liminf (two theorems, or one conjunction;
  ground states quantified before m; inner limsup/liminf over integers Z → ∞ with Z > m at fixed m, not known in
  advance to be finite, same caution as above; m^{1/3} times the inner limit, outer limit through integers m → ∞ to
  b_TF). The constants in the 01-introduction lines 116-140 explain b_TF; you need not state them, and the existence
  of ground states (a cited companion result) is not a claim to state.
- O151 (directional), two papers; keep each paper's setting separate (`zeroone.tex`: d ≥ 3, strict ellipticity, row law
  μ, any ℓ ∈ ℝ^d∖{0}; `ballisticity.tex`: d ≥ 2, uniform ellipticity with some κ > 0, row law ν, ℓ on the unit sphere
  S^{d-1} in thm:main and ℓ ∈ ℝ^d∖{0} in the corollary). Common objects (you may define them once if both papers'
  definitions coincide, and say so): U = {±e_1,…,±e_d} (2d steps: say how you index them and how a step acts on ℤ^d);
  the simplex of rows P_U = Δ_U (a subtype of functions U → ℝ or ℝ≥0, nonnegative, summing to one, with the Borel
  σ-field of the subspace); Ω = P_U^{ℤ^d} with the product σ-field; the product law μ^{⊗ℤ^d} over the countably
  infinite index set ℤ^d (search Mathlib for an infinite product of probability measures, e.g. `Measure.infinitePi`,
  and say what you use); the quenched law P_{x,ω} on the path space (ℤ^d)^ℕ with its coordinate σ-field: the Markov
  chain from x with P(X_{n+1} = X_n + e | X_0,…,X_n) = ω(X_n, e) (say how you construct it, e.g. through an
  Ionescu-Tulcea trajectory kernel if Mathlib has one, or by characterizing a walk on an abstract probability space; if
  you characterize rather than construct, say why such objects exist and why your conditions determine the probability
  of the events in the claims, or the reading is vacuous or ambiguous); the annealed law P_x(B) = ∫P_{x,ω}(B) ℙ(dω)
  (the environment is drawn once and the walk then moves in that fixed environment, revisiting the same rows; say how
  ω ↦ P_{x,ω}(B) is measurable, e.g. a kernel or a joint law on Ω × paths); A_ℓ = {X_n·ℓ → +∞} (the real dot product of
  X_n cast to ℝ^d with ℓ, `Tendsto … atTop atTop`; say how the event is measurable or why you need not). From
  `zeroone.tex`: strict ellipticity eq:ellipticity (μ of the set of rows with every entry positive equals one; no
  lower bound); Theorem thm:main (integer d ≥ 3, every probability measure μ on P_U with eq:ellipticity, every fixed
  ℓ ≠ 0, irrational directions included: P_0(A_ℓ) = 0 or P_0(A_ℓ) = 1; one direction at a time, not a statement
  uniform in ℓ). From `ballisticity.tex`: uniform ellipticity (∃ κ > 0 with ν{p : min_e p(e) ≥ κ} = 1); S^{d-1} as the
  Euclidean unit sphere of ℝ^d (say which type carries the Euclidean norm: Mathlib's `Fin d → ℝ` has the sup norm);
  Theorem thm:main (integer d ≥ 2, ℓ ∈ S^{d-1}, P_0(A_ℓ) = 1 implies the existence of a deterministic v ∈ ℝ^d, a vector
  and not a random variable, with v·ℓ > 0 and P_0(X_n/n → v) = 1, X_n/n as `(n : ℝ)⁻¹ •` of the cast, convergence in
  ℝ^d as `Tendsto … atTop (𝓝 v)` inside the event); its "in particular" sentence as a separate theorem (ballistic:
  P_0(liminf X_n·ℓ/n > 0) = 1; Mathlib's real `liminf` of a sequence not bounded below is a junk value, so say how you
  state "liminf > 0", e.g. with a positive c and "eventually", and whether c is chosen inside the event, per path, or
  outside it); the sentence that an almost-sure deterministic vector limit is unique, as its own theorem (two vectors
  each the P_0-a.s. limit of X_n/n are equal); Corollary cor:positive-transience (integer d ≥ 3, uniform ellipticity,
  ℓ ∈ ℝ^d∖{0}, P_0(A_ℓ) > 0: there is a deterministic nonzero v with v·ℓ > 0 and P_0(X_n/n → v) = 1, and, for that same
  v, the three sets of u ∈ S^{d-1} with P_0(A_u) = 1, with P_0(A_u) > 0, and with v·u > 0 are equal; one existential
  covering all of these clauses) and its "in particular" sentence (P_0(A_u) = 0 for every u ∈ S^{d-1} with v·u ≤ 0, same
  v) as its own theorem or as a further clause of the same existential. The proof sentences after the corollary are not
  claims to state.
- O152 (threestate), from `threestate.tex`: spins {1,2,3} (say whether you use `Fin 3`), λ with −1/2 ≤ λ ≤ 1 (a
  hypothesis of every claim), the channel K_λ eq:channel (say why its entries are nonnegative and rows sum to one on
  this range); the two tree models (the rooted b-ary tree for an integer b ≥ 2, with d = b; the Galton-Watson tree with
  independent Pois(d) offspring counts for a real d > 1; keep each model's parameter type and hypothesis); the joint law
  of tree and spins (root spin uniform and independent of the tree, each child's spin drawn through K_λ from its
  parent's spin independently given the parent; the tree constructed with ordered children as in the
  02-foundations lines 21-31: say how you index vertices, e.g. words over ℕ or over Fin b, and how you write the
  probability of a finite ordered tree of depth at most ℓ, e.g. a product of Poisson masses over its vertices at depth
  below ℓ; Mathlib's Poisson law: search for it by name); the observation O_ℓ (the tree through depth ℓ and the spins
  at depth exactly ℓ only, no interior spins, no root spin; the text's observation is unlabelled, and Lemma
  fnd:ordered says the ordered observation gives the same advantage: say which you model, and if the ordered one,
  cite the lemma in your comment instead of stating it); the posterior P(σ_ρ = · | O_ℓ) (the observation space at a
  fixed depth is countable, so you may define it on atoms of positive probability: say how, and what you do on atoms of
  probability zero); ‖·‖_TV as used in the 02-foundations lines 152-161 (half the ℓ¹ distance; say which convention you
  use); a_ℓ eq:advantage (an expectation over tree and spins together, without conditioning on survival, so the
  extinct trees count: a finite sum in the regular model and a countable sum in the Poisson model; say why it is
  summable if you use `tsum`, or use `ENNReal` and say how you return to ℝ); reconstruction as convergence of a_ℓ to a
  positive real limit and non-reconstruction as convergence to zero (`Tendsto … atTop (𝓝 L)` with L : ℝ, never
  `limUnder`/`lim`, which are junk when no limit exists). Claims: the printed existence of the limit ("The limit exists
  by information degradation", and Proposition fnd:limit's statement that the a_ℓ are nonincreasing) as its own
  theorem in each model for every admissible λ; Theorem thm:threshold for each model (regular: every integer b ≥ 2;
  Poisson: every real d > 1), stated so that each direction is visible: reconstruction when dλ² > 1 (with d = b in the
  regular model), non-reconstruction when dλ² ≤ 1, the equality case dλ² = 1 included, and the iff as printed;
  Proposition fnd:supercritical needs no separate statement beyond the reconstruction direction; the sentence after
  the theorem (for −1/2 ≤ λ < 0: reconstruction exactly when d > 4 and λ < −d^{-1/2}; in particular λ = −1/2 at
  branching parameter four is non-reconstructible in both models) as its own theorem in each model, with d^{-1/2} as a
  real power or an inverse square root of a positive number.
In a comment block below each file's code: every ambiguity and your choice. Avoid junk values (ℕ subtraction,
x/0 = 0, sSup/sInf of empty or unbounded sets, `Real.log` of non-positive numbers, `Real.rpow` of negative bases,
⊤/⊥ in extended quantities, `ENNReal.toReal` of ⊤, cardinalities of infinite sets (`Nat.card`, `Set.ncard` are 0
then), `deriv`/`fderiv` of non-differentiable maps, Bochner integrals of non-integrable functions, `Classical.choose`
of an unproved existence, `iSup` of a set not bounded above in ℝ, `tsum` of a non-summable family, `ContDiff ℝ ⊤`
for C^∞ (write `ContDiff ℝ ∞`; in this Mathlib `⊤` means analytic)) and say how. When a claim says the objects with a
property are exactly some list (an iff, a classification, 'no further cases'), state both sides over the same
admissible objects: the right side must carry every condition the left side's definition imposes (measurability,
periodicity, finiteness, the model's admissibility), or the reading is false at that edge. Write no decimals or
fractions in a `/-! -/` module doc. Check each file compiles:
`cd /home/claude/formalization && export PATH=$HOME/.elan/bin:$PATH && lake env lean <file>` (`sorry` only in the
reading theorems; allow a few minutes per compile; compile one file at a time). Reply with the three paths and a
one-line summary each; do not commit.
