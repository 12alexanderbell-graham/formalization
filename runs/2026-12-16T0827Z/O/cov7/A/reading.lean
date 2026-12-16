import Mathlib

/-!
# Blind reading, round 7 (target O, rows O46 and O59), reader A

Sources: `runs/2026-12-16T0827Z/O/cov7/BRIEF.md` and `sources/excerpts.tex` only.
Claims:
1. `reading_sieve`           -- Gaussian-moat paper, Theorem `thm:sieve` (Finite sieve obstruction).
2. `reading_height_four`     -- "Generalized Star Height at Most Four", Theorem `thm:main`.
3. `reading_height_thirteen` -- "Finite Monoid Computations and a Uniform Generalized Star-Height
                                Bound", Theorem `thm:main`.
Every `sorry` below is in one of these three theorems; the auxiliary lemmas are proved.
-/

namespace ReaderCov7A

universe u

/-! ## Claim 1: Gaussian integers, Gaussian primes, the sieve set 𝒜(𝒫) -/

/-- `N(a+bi) = a^2 + b^2` (excerpt line 4), written on the pair `(re, im) = (a, b)`. -/
def gaussNorm (z : GaussianInt) : ℤ := z.re ^ 2 + z.im ^ 2

/-- Sanity check: our `N` is Mathlib's `Zsqrtd.norm` on `ℤ√(-1)`. -/
lemma gaussNorm_eq_norm (z : GaussianInt) : gaussNorm z = Zsqrtd.norm z := by
  simp [gaussNorm, Zsqrtd.norm_def]; ring

/-- The Euclidean distance `|z - w| = √N(z - w)` (excerpt lines 4-5). -/
noncomputable def gdist (z w : GaussianInt) : ℝ := Real.sqrt (gaussNorm (z - w) : ℝ)

/-- A Gaussian prime is an irreducible element of `ℤ[i]` (excerpt line 3). -/
def IsGaussianPrime (z : GaussianInt) : Prop := Irreducible z

/-- A rational prime congruent to `1` modulo `4`. -/
def IsPrimeOneModFour (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1

/-- A choice of the factors of the excerpt (lines 12-13): for each `p ∈ 𝒫`, `π p` is a Gaussian
prime factor of `p` of norm `p`; its conjugate `π̄_p` is `star (π p)` (see `sieveSet`).
Values of `π` outside `𝒫` are irrelevant. -/
def IsFactorChoice (π : ℕ → GaussianInt) (P : Finset ℕ) : Prop :=
  ∀ p ∈ P, IsGaussianPrime (π p) ∧ π p ∣ (p : GaussianInt) ∧ gaussNorm (π p) = p

/-- `𝒜(𝒫) = {z ∈ ℤ[i] : z ≢ 0 (mod π_p), z ≢ 0 (mod π̄_p) (p ∈ 𝒫)}` (excerpt lines 16-18),
relative to the choice `π`. `z ≢ 0 (mod π)` is `¬ π ∣ z`. -/
def sieveSet (π : ℕ → GaussianInt) (P : Finset ℕ) : Set GaussianInt :=
  {z | ∀ p ∈ P, ¬ (π p ∣ z) ∧ ¬ (star (π p) ∣ z)}

/-- Non-vacuity check for the `∀ π` in `reading_sieve`: every rational prime `p ≡ 1 (mod 4)` has a
Gaussian prime factor of norm `p`, so every finite `𝒫` of such primes admits a factor choice. -/
lemma exists_factor (p : ℕ) (hp : IsPrimeOneModFour p) :
    ∃ π : GaussianInt, IsGaussianPrime π ∧ π ∣ (p : GaussianInt) ∧ gaussNorm π = p := by
  obtain ⟨hpp, h4⟩ := hp
  have := Fact.mk hpp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hN : Zsqrtd.norm (⟨a, b⟩ : GaussianInt) = p := by
    rw [Zsqrtd.norm_def]
    have : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = (p : ℤ) := by exact_mod_cast hab
    simp only
    linear_combination this
  refine ⟨⟨a, b⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · intro hu
      have := (Zsqrtd.norm_eq_one_iff (x := (⟨a, b⟩ : GaussianInt))).mpr hu
      rw [hN] at this
      simp at this
      exact hpp.one_lt.ne' this
    · intro x y hxy
      have h1 : (Zsqrtd.norm x).natAbs * (Zsqrtd.norm y).natAbs = p := by
        rw [← Int.natAbs_mul, ← Zsqrtd.norm_mul, ← hxy, hN]; simp
      have h2 := Nat.prime_mul_iff.mp (h1 ▸ hpp)
      rcases h2 with ⟨_, hy⟩ | ⟨_, hx⟩
      · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hy)
      · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp hx)
  · refine ⟨star ⟨a, b⟩, ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hN]; simp
  · rw [gaussNorm_eq_norm, hN]

/-- Every finite set of primes `≡ 1 (mod 4)` admits a factor choice (so `∀ π` is not vacuous). -/
lemma exists_factorChoice (P : Finset ℕ) (hP : ∀ p ∈ P, IsPrimeOneModFour p) :
    ∃ π : ℕ → GaussianInt, IsFactorChoice π P := by
  classical
  refine ⟨fun p => if h : IsPrimeOneModFour p then (exists_factor p h).choose else 0, ?_⟩
  intro p hp
  simp only [hP p hp, ↓reduceDIte]
  exact (exists_factor p (hP p hp)).choose_spec

/-- **Claim 1** (Theorem `thm:sieve`, Finite sieve obstruction). For every real `D ≥ 1` there is a
finite set `𝒫_D` of rational primes `≡ 1 (mod 4)` such that, for every admissible choice of the
factors `π_p, π̄_p`, the set `𝒜(𝒫_D)` contains no infinite sequence of distinct points
(`f : ℕ → ℤ[i]` injective) with successive distances `|f n - f (n+1)| ≤ D`. -/
theorem reading_sieve :
    ∀ D : ℝ, 1 ≤ D →
      ∃ PD : Finset ℕ, (∀ p ∈ PD, IsPrimeOneModFour p) ∧
        ∀ π : ℕ → GaussianInt, IsFactorChoice π PD →
          ¬ ∃ f : ℕ → GaussianInt, Function.Injective f ∧ (∀ n, f n ∈ sieveSet π PD) ∧
              ∀ n, gdist (f n) (f (n + 1)) ≤ D := sorry

/-! ## Claims 2 and 3: generalized regular expressions and generalized star height -/

/-- Generalized regular expressions over the alphabet `α`: `0`, `1`, letters, union,
concatenation, complement, Kleene star (both excerpts). -/
inductive GRE (α : Type u) : Type u
  | zero : GRE α
  | one : GRE α
  | letter (a : α) : GRE α
  | union (P Q : GRE α) : GRE α
  | concat (P Q : GRE α) : GRE α
  | compl (P : GRE α) : GRE α
  | star (P : GRE α) : GRE α

namespace GRE

variable {α : Type u}

/-- The language denoted by an expression; `0 ↦ ∅`, `1 ↦ {ε}`, `a ↦ {a}`, complement relative to
`Σ^* = List α` (all words over `α`). -/
def denote : GRE α → Language α
  | zero => (∅ : Set (List α))
  | one => ({[]} : Set (List α))
  | letter a => ({[a]} : Set (List α))
  | union P Q => ({w | w ∈ P.denote ∨ w ∈ Q.denote} : Set (List α))
  | concat P Q => ({w | ∃ x ∈ P.denote, ∃ y ∈ Q.denote, w = x ++ y} : Set (List α))
  | compl P => ({w | w ∉ P.denote} : Set (List α))
  | star P => ({w | ∃ ws : List (List α), w = ws.flatten ∧ ∀ x ∈ ws, x ∈ P.denote} : Set (List α))

/-- The height, exactly as displayed in both excerpts. -/
def height : GRE α → ℕ
  | zero => 0
  | one => 0
  | letter _ => 0
  | union P Q => max P.height Q.height
  | concat P Q => max P.height Q.height
  | compl P => P.height
  | star P => 1 + P.height

end GRE

/-- The generalized star height `h_Σ(L)`: the minimum height of an expression denoting `L`,
as an element of `ℕ∞` (it is `⊤` iff no expression denotes `L`, never a spurious `0`). -/
noncomputable def hSigma {α : Type u} (L : Language α) : ℕ∞ :=
  ⨅ (P : GRE α) (_ : P.denote = L), (P.height : ℕ∞)

/-- `h_Σ(L) ≤ k` iff some expression of height `≤ k` denotes `L` (the minimum is attained). -/
lemma hSigma_le_iff {α : Type u} (L : Language α) (k : ℕ) :
    hSigma L ≤ (k : ℕ∞) ↔ ∃ P : GRE α, P.denote = L ∧ P.height ≤ k := by
  constructor
  · intro h
    have h' : hSigma L < (k : ℕ∞) + 1 :=
      lt_of_le_of_lt h ((ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mpr le_rfl)
    simp only [hSigma, iInf_lt_iff] at h'
    obtain ⟨P, hP, hlt⟩ := h'
    refine ⟨P, hP, ?_⟩
    have := (ENat.lt_add_one_iff (ENat.natCast_ne_top k)).mp hlt
    exact_mod_cast this
  · rintro ⟨P, hP, hle⟩
    exact (iInf₂_le P hP).trans (by exact_mod_cast hle)

/-- Regular: accepted by a DFA with a finite state set, letter transitions, an initial state and
accepting states (finite-monoid excerpt lines 73-75). The run on `w` is `w.foldl δ q₀`. -/
def IsRegularDFA {α : Type u} (L : Language α) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (δ : σ → α → σ) (q₀ : σ) (F : Set σ),
    ∀ w : List α, w ∈ L ↔ w.foldl δ q₀ ∈ F

/-- Sanity check: our notion of regularity is Mathlib's `Language.IsRegular`. -/
lemma isRegularDFA_iff {α : Type u} (L : Language α) : IsRegularDFA L ↔ L.IsRegular := by
  constructor
  · rintro ⟨σ, hσ, δ, q₀, F, h⟩
    exact ⟨σ, hσ, ⟨δ, q₀, F⟩, Language.ext fun w => (h w).symm⟩
  · rintro ⟨σ, hσ, M, rfl⟩
    exact ⟨σ, hσ, M.step, M.start, M.accept, fun w => Iff.rfl⟩

/-- **Claim 2** (Theorem `thm:main` of "Generalized Star Height at Most Four"). -/
theorem reading_height_four :
    ∀ (α : Type u) [Fintype α] (L : Language α), IsRegularDFA L → hSigma L ≤ 4 := sorry

/-- **Claim 3** (Theorem `thm:main` of "Finite Monoid Computations and a Uniform Generalized
Star-Height Bound"). -/
theorem reading_height_thirteen :
    ∀ (α : Type u) [Fintype α] (L : Language α), IsRegularDFA L → hSigma L ≤ 13 := sorry

end ReaderCov7A

/-
## Choices, ambiguities, and why no choice makes a claim easier than the source means

### Claim 1 (`reading_sieve`)

* Gaussian integers: Mathlib's `GaussianInt` (`Zsqrtd (-1)`), whose elements are pairs
  `(re, im)`; this *is* the identification `a+bi ↦ (a,b) ∈ ℤ^2` of excerpt line 4. Gaussian prime =
  `Irreducible` in `GaussianInt` (line 3, "irreducible element"), wrapped as `IsGaussianPrime`.
* Norm and distance: `gaussNorm z = re^2 + im^2` written by hand (line 4) and checked equal to
  `Zsqrtd.norm` (`gaussNorm_eq_norm`); `gdist z w = √N(z - w)` (line 5). It is the Euclidean
  distance of `(a,b)` and `(c,d)` in `ℝ^2`, the same as `dist` of the images in `ℂ`.
* Rational primes `≡ 1 (mod 4)`: naturals `p` with `p.Prime ∧ p % 4 = 1` (`IsPrimeOneModFour`).
  "Rational prime" is read as a positive prime number; negative associates would not change
  `𝒜` anyway (their Gaussian prime factors are the same up to units).
* Choice of `π_p, π̄_p`: lines 12-13 say "choose conjugate Gaussian prime factors, each of norm p";
  line 20 says the choice does not change `𝒜(𝒫)`. My reading is the STRONGEST of the three options:
  the set `𝒫_D` is produced first and the statement then holds for EVERY admissible choice `π`
  (`IsFactorChoice`: `π p` irreducible, `π p ∣ p`, `N(π p) = p`, and `π̄_p := star (π p)`, the
  complex conjugate `(a, -b)`). Since the source asserts independence of the choice, "for every
  choice", "for a fixed choice", and "for a choice picked by the witness" are all the same claim in
  the source's mathematics; `∀` is the form that cannot be easier: the prover may not pick a
  convenient factorisation. To ensure `∀ π` is not vacuous I prove `exists_factorChoice`: every
  finite set of primes `≡ 1 (mod 4)` has an admissible choice (via `Nat.Prime.sq_add_sq` and
  norm-multiplicativity). The condition `π p ∣ p` follows from `N(π p) = p` and is kept only because
  the source says "factors". Values of `π` off `𝒫_D` do not enter `sieveSet`.
* `z ≢ 0 (mod π)` is `¬ π ∣ z` (divisibility in `ℤ[i]`).
* "Infinite sequence of distinct points": `f : ℕ → ℤ[i]` with `Function.Injective f` (pairwise
  distinct terms), all in `𝒜(𝒫_D)`. This is exactly an infinite one-way path without repeated
  vertices in the graph `G_D` restricted to `𝒜(𝒫_D)` (lines 6-9): consecutive terms are distinct
  by injectivity, so they are joined by an edge iff their distance is `≤ D`. A two-sided sequence
  would contain a one-sided one, so forbidding one-sided sequences is the stronger (not easier)
  reading.
* "Successive distances at most D": `∀ n, gdist (f n) (f (n+1)) ≤ D`.
* `D ≥ 1` is kept as a hypothesis, as in the source. It does not make the claim easier in any
  interesting way: for `D < 1` the claim is trivial (distinct Gaussian integers are at distance
  `≥ 1`), so the hypothesis only removes trivial cases. `D` ranges over all reals (`ℝ`).
* May `𝒫_D` be empty? The statement allows any finite set, including `∅`, but for `D ≥ 1` the empty
  set cannot be a witness: `𝒜(∅) = ℤ[i]` contains `n ↦ n` (injective, steps of length `1 ≤ D`).
  So emptiness is not a loophole. Finiteness is enforced by the type `Finset ℕ`.
* "The set `𝒫_D` depends only on `D`": captured by the quantifier order `∀ D, ∃ 𝒫_D, ∀ π, ¬ ∃ f`:
  `𝒫_D` is chosen before the factor choice and before the sequence, so it depends on nothing but
  `D`. It adds nothing beyond that (in particular no claim of computability or explicit form).
* The periodicity remark (line 20-21) and the "route to the proof" are not part of the claim.

### Claims 2 and 3 (`reading_height_four`, `reading_height_thirteen`)

* Shared definitions. The four paper (excerpt lines 34-51) and the finite-monoid paper (lines
  59-75) define the same objects: constructors `0, 1`, letters (lines 35-36 vs 60-62), union
  (`P ∪ Q` line 42 vs `P + Q` line 67, both "union" in the prose lines 37 / 60), concatenation,
  complement relative to `Σ^*` (line 37 "complement in Σ^*" vs line 63 "every complement is
  relative to the same Σ^*"), star; denotations `∅`, `{ε}`, singletons (lines 36 vs 61-62); the
  height table (lines 41-44 vs 66-69) agrees clause by clause (`1 + sh(P)` vs `sh(P) + 1` is the same
  natural number); `h_Σ(L)` is the minimum height over expressions denoting `L` (lines 47-48 vs
  72-73). So `GRE`, `GRE.denote`, `GRE.height`, `hSigma` are shared.
* Expressions are an inductive type `GRE α` (no length restriction, line 76); denotation is
  written by hand: union as `∨`, concatenation as `{x ++ y}`, complement as `{w | w ∉ ·}` inside
  `List α = Σ^*`, star as finite concatenations (including the empty one, so `ε ∈ P^*`).
* `h_Σ(L)` as an explicit minimum: `hSigma L = ⨅_{P, ⟦P⟧ = L} height P` in `ℕ∞`. In `ℕ∞` the
  infimum of the empty family is `⊤`, so if no expression denoted `L` we would get `⊤ ≤ 4` false:
  no spurious `0` (as `sInf ∅ = 0` in `ℕ` would give, which would make the claim easier). The proved
  lemma `hSigma_le_iff` shows `h_Σ(L) ≤ k ↔ ∃ P, ⟦P⟧ = L ∧ height P ≤ k`, i.e. the explicit
  minimum form and the existence form coincide (the infimum over a nonempty set of naturals is
  attained). The theorems are stated with `hSigma L ≤ 4` / `≤ 13` (the literal form). For a regular
  `L` some expression always denotes `L` (Kleene), so the minimum is a genuine natural number, but
  the reading does not rely on that.
* Regular: `IsRegularDFA`, written from the finite-monoid excerpt (lines 73-75): a finite state
  type (`Fintype`), transitions `δ : σ → α → σ`, initial state, accepting set; `w` accepted iff
  `w.foldl δ q₀ ∈ F`. Proved equal to Mathlib's `Language.IsRegular` (`isRegularDFA_iff`). The four
  paper only says "regular language"; the standard meaning (DFA/NFA/regular expression, all
  equivalent by Kleene's theorem) is the same class, and the finite-monoid paper says its
  conventions "agree with the standard ... model". So both claims use the same notion. A narrower
  notion of regular would make the claim easier; DFA-recognisable is the full class.
* Finite alphabet: an arbitrary type `α : Type u` with `[Fintype α]`, universe-polymorphic, `L` any
  `Language α` (= subset of `Σ^* = List α`). Every finite alphabet is in bijection with some
  `Fin n : Type`, and all notions are transported along bijections, so this covers every finite
  alphabet, including the empty one; it is not weaker than `Finset` or `Fin n` readings. `Fintype`
  is not even used by the definitions; it is the hypothesis the source states.
* `h_Σ` depends on `Σ` through the type `α` of letters of expressions; complements are taken in
  `List α`, so enlarging the alphabet is not allowed silently.
* Left open by the source: nothing in the statement itself; whether `h_Σ(L)` could be infinite is
  settled by Kleene's theorem and in any case handled by the `ℕ∞` minimum.
-/
