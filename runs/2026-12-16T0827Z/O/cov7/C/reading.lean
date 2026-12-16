import Mathlib

/-!
Blind reading C, round 7, target O (rows O46 and O59).
Sources: BRIEF.md and sources/excerpts.tex of this folder only, plus Mathlib names.
-/

namespace ReaderCov7C

/-! ## Claim 1: finite sieve obstruction (Gaussian moat paper, `thm:sieve`) -/

/-- Gaussian integers `ℤ[i]`, Mathlib's `ℤ√(-1)`; `a + b i` is the pair `(re, im) = (a, b)`. -/
abbrev GInt : Type := GaussianInt

/-- `N(a+bi) = a^2 + b^2` (equal to `Zsqrtd.norm` for `d = -1`, by `Zsqrtd.norm_def`). -/
def gnorm (z : GInt) : ℤ := z.re * z.re + z.im * z.im

/-- Euclidean distance `|z - w| = √N(z - w)`, valued in `ℝ`. -/
noncomputable def gdist (z w : GInt) : ℝ := Real.sqrt ((gnorm (z - w) : ℤ) : ℝ)

/-- A rational prime congruent to `1` modulo `4`. -/
def IsPrime1mod4 (p : ℕ) : Prop := p.Prime ∧ p % 4 = 1

/-- A choice of Gaussian prime factors: for each `p ∈ P`, `π p` is a Gaussian prime (irreducible)
of norm `p`. The conjugate factor is `star (π p)` (conjugation `a + bi ↦ a - bi`, Mathlib's `star`
on `ℤ√(-1)`). Only the values of `π` on `P` are constrained. -/
def GoodChoice (P : Finset ℕ) (π : ℕ → GInt) : Prop :=
  ∀ p ∈ P, Irreducible (π p) ∧ gnorm (π p) = (p : ℤ)

/-- `𝒜(𝒫) = {z ∈ ℤ[i] : z ≢ 0 mod π_p and z ≢ 0 mod π̄_p for all p ∈ 𝒫}`. -/
def sieveSet (P : Finset ℕ) (π : ℕ → GInt) : Set GInt :=
  {z | ∀ p ∈ P, ¬ (π p ∣ z) ∧ ¬ (star (π p) ∣ z)}

/-- There is an infinite sequence of distinct points of `S` with successive distances at most `D`.
Distinct = injective map `ℕ → ℤ[i]`. -/
def HasBoundedDistinctSeq (S : Set GInt) (D : ℝ) : Prop :=
  ∃ f : ℕ → GInt, Function.Injective f ∧ ∀ n, f n ∈ S ∧ gdist (f n) (f (n + 1)) ≤ D

/-- Theorem `thm:sieve`. The set `𝒫_D` is a function of `D` (`PD`), so the phrase "depends only on D"
is part of the statement. The obstruction is required for every choice of conjugate prime factors
(`∀ π`, subject to `GoodChoice`). `D ≥ 1` is a hypothesis. -/
theorem reading_sieve :
    ∃ PD : ℝ → Finset ℕ, ∀ D : ℝ, 1 ≤ D →
      (∀ p ∈ PD D, IsPrime1mod4 p) ∧
      ∀ π : ℕ → GInt, GoodChoice (PD D) π →
        ¬ HasBoundedDistinctSeq (sieveSet (PD D) π) D := by
  sorry

/-! ## Claims 2 and 3: generalized star height -/

/-- Generalized regular expressions over an alphabet `α`: constants `0`, `1`, letters,
union, concatenation, complement, Kleene star. -/
inductive GRE (α : Type) : Type where
  | zero : GRE α
  | one : GRE α
  | letter : α → GRE α
  | union : GRE α → GRE α → GRE α
  | concat : GRE α → GRE α → GRE α
  | compl : GRE α → GRE α
  | star : GRE α → GRE α

namespace GRE

variable {α : Type}

/-- Denoted language. `0` is `∅`, `1` is `{ε}`, a letter is its singleton, complement is relative
to `Σ* = List α` (all finite lists over `α`), star is Mathlib's `KStar` (Kleene star). -/
def denote : GRE α → Language α
  | zero => (∅ : Set (List α))
  | one => ({[]} : Set (List α))
  | letter a => ({[a]} : Set (List α))
  | union P Q => ((denote P : Set (List α)) ∪ (denote Q : Set (List α)) : Set (List α))
  | concat P Q => denote P * denote Q
  | compl P => (denote P : Set (List α))ᶜ
  | star P => KStar.kstar (denote P)

/-- The height exactly as displayed in both excerpts:
`ht 0 = ht 1 = ht a = 0`, `ht (P ∪ Q) = ht (PQ) = max`, `ht (¬P) = ht P`, `ht (P*) = 1 + ht P`. -/
def ht : GRE α → ℕ
  | zero => 0
  | one => 0
  | letter _ => 0
  | union P Q => max (ht P) (ht Q)
  | concat P Q => max (ht P) (ht Q)
  | compl P => ht P
  | star P => ht P + 1

end GRE

-- Regularity for Claims 2 and 3 is Mathlib's `Language.IsRegular` (a `DFA α σ` with `Fintype σ`
-- accepting `L`), shared by both claims; see the comment block.

/-- Theorem `thm:main`, four paper. `h_Σ(L) ≤ 4` is read as the existence of an expression of
height at most 4 denoting `L` (not as `sInf {heights} ≤ 4`, which would be trivially true for an
empty set of expressions because `sInf ∅ = 0` in `ℕ`). -/
theorem reading_height_four :
    ∀ (α : Type) [Fintype α] (L : Language α), Language.IsRegular L →
      ∃ e : GRE α, e.denote = L ∧ e.ht ≤ 4 := by
  sorry

/-- Theorem `thm:main`, thirteen paper. Same reading as `reading_height_four`, bound `13`. -/
theorem reading_height_thirteen :
    ∀ (α : Type) [Fintype α] (L : Language α), Language.IsRegular L →
      ∃ e : GRE α, e.denote = L ∧ e.ht ≤ 13 := by
  sorry

end ReaderCov7C

/-!
## Comment block: ambiguities, choices, and what the sources leave open

### Claim 1 (`reading_sieve`)

* Gaussian integers and primes. `GInt := GaussianInt = ℤ√(-1)`. The identification `a+bi ↦ (a,b)`
  is `re`/`im`. A Gaussian prime is read as `Irreducible` in Mathlib's sense (the excerpt says
  "irreducible element"). In `ℤ[i]` (a UFD) this is the same as prime, so nothing is lost.
* Norm and distance. `gnorm z = re*re + im*im`, which is `Zsqrtd.norm` at `d = -1` (`Zsqrtd.norm_def`).
  `gdist z w = √(gnorm (z - w))` is the excerpt's `|z - w| = √N(z - w)` written directly, not via
  `Complex.abs`. This is the same real number as the complex modulus of `(a,b)`.
* The choice of `π_p, π̄_p`. The excerpt says `π_p` and `π̄_p` are conjugate prime factors of norm `p`,
  and that changing associates does not change `𝒜(𝒫)`. I quantify over all choices: the statement is
  `∃ PD, ∀ D ≥ 1, … ∀ π, GoodChoice (PD D) π → …`. `GoodChoice` fixes only that `π p` is irreducible of
  norm `p`. The conjugate factor is `star (π p)`. Quantifying over all `π` is the stronger reading, so
  it cannot make the claim easier. If the source meant "the witness chooses", that would be weaker
  than what I wrote. The excerpt's sentence that the choice does not matter supports the universal
  reading. Whether `star (π p)` is literally the other factor or only associate to it does not matter
  here, because `𝒜` is defined by divisibility, which ignores units.
* Divisibility. `z ≢ 0 mod π` is `¬ (π ∣ z)` in `ℤ[i]`, the usual divisibility.
* "Infinite sequence of distinct points". I use an injective `f : ℕ → ℤ[i]` with every term in `𝒜`
  and `|f n − f (n+1)| ≤ D` for all `n`. "Successive" is read as consecutive terms. A sequence with
  repeats would allow a finite cycle, so "distinct" must mean injective. Requiring all terms to lie in
  `𝒜` is the natural reading of "𝒜 contains a sequence". Inside the set, "no infinite sequence" is the
  negation of the existence of such `f`.
* "Successive distances at most D". Consecutive distance `≤ D`, with `D : ℝ`.
* `D ≥ 1` is a hypothesis (`1 ≤ D`), as in the excerpt. For `D < 1` the claim is not asserted.
* Can `𝒫_D` be empty? For `𝒫 = ∅`, `𝒜 = ℤ[i]` and `f n = n` (as a Gaussian integer on the real axis)
  is injective with consecutive distance `1 ≤ D`. So `𝒫 = ∅` is not a witness for any `D ≥ 1`. The
  theorem therefore forces `𝒫_D ≠ ∅`. The emptiness is not a loophole. The statement does not require
  `𝒫_D` to be nonempty explicitly, and it need not be.
* "The set `𝒫_D` depends only on `D`". I encode this as a function `PD : ℝ → Finset ℕ` chosen before `π`,
  so `PD D` is fixed by `D` alone. Under AC, `∀ D, ∃ P` and `∃ PD, ∀ D` are equivalent, so the
  function form adds no truth content. It does rule out a reading where the witness depends on `π`.
* Rational primes `≡ 1 mod 4`. `IsPrime1mod4 p := p.Prime ∧ p % 4 = 1`, which is the excerpt's condition.
  `Finset ℕ` gives "finite set".
* Possible easing. Restricting `π` to a single choice, or letting `π` depend on `D`, would make it
  easier. I do neither.

### Claims 2 and 3 (`reading_height_four`, `reading_height_thirteen`)

* Expressions. `GRE α` has constructors `0, 1`, letters, union, concatenation, complement, star, as in
  both excerpts (four paper lines 35–37; Finite-Monoid lines 59–62). Both are the same syntax.
* Denotation. `0 ↦ ∅`, `1 ↦ {ε}`, letter `a ↦ {[a]}`, `∪`, concatenation via Mathlib's `Language`
  product `*`, complement `(·)ᶜ` in `Set (List α)`. Since `α` is the alphabet and `List α` is all of `α*`,
  this is complement in `Σ*`, as both excerpts require ("complement relative to `Σ*`"). Star is
  Mathlib's `KStar.kstar`, the usual Kleene star. Mathlib's `Language α` is `Set (List α)`, which is the
  right model for languages over `α`.
* Height. Written exactly as displayed in the sources. Four paper: `ht(P∪Q) = ht(PQ) = max`,
  `ht(¬P) = ht P`, `ht(P*) = 1 + ht P`. Finite-Monoid paper: `ht(P+Q) = ht(PQ) = max`,
  `ht(¬P) = ht P`, `ht(P*) = ht P + 1`. Union written `+` there; the same operation. Constants and
  letters have height 0. The two height definitions are equal, so `ht` is shared (see below).
* `h_Σ(L) ≤ k`. I state it as existence: `∃ e, e.denote = L ∧ e.ht ≤ k`. The source defines
  `h_Σ(L)` as a minimum over expressions denoting `L`. Those agree when the set of denoting expressions
  is nonempty, because then `sInf S ≤ k` iff `∃ e ∈ S, ht e ≤ k` (ℕ is well-founded). If no expression
  denoted `L`, `sInf ∅ = 0` in `ℕ` and "`≤ k`" would hold vacuously under the minimum reading. The
  existence reading does not have that defect, and it is stronger. So it cannot be easier than the
  source. For regular `L` the set is nonempty (the claim presupposes this), so the two readings coincide.
* Regular. `Language.IsRegular L` in Mathlib: there exist a type `σ` with `Fintype σ` and a `DFA α σ`
  with `accepts = L`. This is "accepted by a DFA with finite state set". Four paper only says "regular
  language". The standard meaning is the same notion, since by Kleene's theorem all standard definitions
  of regular coincide. So both claims use the same notion. Using a less standard notion, one that makes
  more languages count as regular, would make the claim harder, not easier. Using a narrower one would
  make it easier, and I do not use one.
* Finite alphabet. `(α : Type) [Fintype α]`. `Fintype` is the natural formal finite alphabet. Any
  `Finset` or `Fin n` alphabet is a `Fintype` type, and conversely. The claim is for all such `α`,
  including empty `α` (where `Σ* = {[]}`). Universe: `Type`.
* Sharing. Claims 2 and 3 share `GRE`, `denote`, `ht`, and `Language.IsRegular`. The four paper
  (lines 35–51) and Finite-Monoid paper (lines 59–79) define the same constructors, the same height,
  the same complement relative to `Σ*`, and the same regularity (the four paper's "regular language" is
  read as the DFA notion). The Finite-Monoid excerpt is explicit. The four paper's excerpt does not
  define regular, and I read it with the same notion. The only textual difference is the star clause,
  `1 + ht P` versus `ht P + 1`, which is the same number.
* Bounds. The number `4` and `13` appear only in the conclusions.
* `thm:main` label. Both papers use the label `thm:main`. I name them by paper and bound.
* Possibly easier readings. An expression language whose complement was not in `Σ*`, or a height that
  ignored `¬` would be weaker. I did not use them. The height ignores nothing, and `¬` keeps its
  operand's height, as displayed.

### Things the sources leave open

* Whether `sht(P∪Q)` and `sht(P+Q)` are the same operation: read as union, which the text says
  ("union, concatenation").
* Whether `1` denotes `{ε}` only: the text says it does.
* Whether the four-paper statement (`sht`, `h_Σ`) needs `L` regular to make sense: the theorem
  restricts to regular `L`, so I include `Language.IsRegular L` as a hypothesis.
-/
