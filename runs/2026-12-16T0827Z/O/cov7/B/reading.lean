import Mathlib

namespace ReaderCov7B

/-! ## Claim 1: finite sieve obstruction -/

/-- 𝒜(𝒫) for a chosen family `π p` of Gaussian primes of norm `p`: all `z ∈ ℤ[i]` with
`π p ∤ z` and `conj (π p) ∤ z` for every `p ∈ 𝒫`. -/
def sieveSet (π : ℕ → GaussianInt) (P : Finset ℕ) : Set GaussianInt :=
  {z | ∀ p ∈ P, ¬ (π p ∣ z) ∧ ¬ (star (π p) ∣ z)}

/-- Euclidean distance `|z - w| = √N(z - w)` under `a+bi ↦ (a,b)`. -/
noncomputable def gdist (z w : GaussianInt) : ℝ := Real.sqrt ((Zsqrtd.norm (z - w) : ℤ) : ℝ)

theorem reading_sieve :
    ∀ D : ℝ, 1 ≤ D →
      ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1) ∧
        ∀ π : ℕ → GaussianInt,
          (∀ p ∈ P, Irreducible (π p) ∧ Zsqrtd.norm (π p) = (p : ℤ)) →
          ¬ ∃ f : ℕ → GaussianInt, Function.Injective f ∧ (∀ n, f n ∈ sieveSet π P) ∧
              ∀ n, gdist (f (n + 1)) (f n) ≤ D := sorry

/-! ## Claims 2 and 3: generalized star height -/

/-- Generalized regular expressions over the alphabet `α`. -/
inductive GRE (α : Type) : Type
  | zero : GRE α
  | one : GRE α
  | letter : α → GRE α
  | union : GRE α → GRE α → GRE α
  | concat : GRE α → GRE α → GRE α
  | compl : GRE α → GRE α
  | star : GRE α → GRE α

namespace GRE
variable {α : Type}

/-- Denoted language; complement is relative to `α*` (i.e. `Set (List α)` complement). -/
def lang : GRE α → Language α
  | zero => (∅ : Set (List α))
  | one => ({[]} : Set (List α))
  | letter a => ({[a]} : Set (List α))
  | union P Q => lang P + lang Q
  | concat P Q => lang P * lang Q
  | compl P => (lang P)ᶜ
  | star P => KStar.kstar (lang P)

/-- Height exactly as displayed. -/
def sht : GRE α → ℕ
  | zero => 0
  | one => 0
  | letter _ => 0
  | union P Q => max (sht P) (sht Q)
  | concat P Q => max (sht P) (sht Q)
  | compl P => sht P
  | star P => 1 + sht P

end GRE

/-- `h_Σ(L) ≤ k`: some expression of height ≤ k denotes `L`. -/
def HeightLE {α : Type} (L : Language α) (k : ℕ) : Prop :=
  ∃ e : GRE α, e.sht ≤ k ∧ e.lang = L

theorem reading_height_four :
    ∀ (S : Type) [Fintype S] (L : Language S), L.IsRegular → HeightLE L 4 := sorry

theorem reading_height_thirteen :
    ∀ (S : Type) [Fintype S] (L : Language S), L.IsRegular → HeightLE L 13 := sorry

/-!
Comments.

Claim 1.
* ℤ[i] = `GaussianInt` (= `ℤ√(-1)`), a+bi ↦ (re, im). N = `Zsqrtd.norm`, which for d = -1 is re²+im²
  (`Zsqrtd.norm_def`). Distance |z-w| = √N(z-w) as a real (`gdist`); "at most D" is `gdist ≤ D`.
* Gaussian prime = `Irreducible`. π_p, conj π_p: conj is `star` (StarRing instance on ℤ√d).
  Choice of π_p: the theorem quantifies over ALL choice functions π (for p ∈ P, π p irreducible of
  norm p); P is chosen before π, so P does not depend on the choice. This is at least as strong
  as "witness chooses" or "fixed choice" since the excerpt says 𝒜 is choice independent (it is, but
  the reading does not use that). π p of norm p is automatically irreducible; the Irreducible
  hypothesis is redundant and only weakens nothing (hypothesis set equals that of norm = p).
  Values of π outside P are unconstrained and irrelevant.
* "z ≢ 0 mod π": `¬ π ∣ z`; same for star π.
* Infinite sequence of distinct points with successive distances ≤ D: f : ℕ → ℤ[i] injective with all
  values in 𝒜 and gdist (f (n+1)) (f n) ≤ D for all n. Distance symmetric so order is immaterial.
  Injective = pairwise distinct (all points distinct, not just successive); this is "distinct points".
  The theorem states nonexistence, so a larger class of sequences (e.g. only successive-distinct)
  would be stronger, but "distinct points" in the source is read as all distinct, matching "no repeated
  vertex" in the introduction.
* D ≥ 1 is a hypothesis (∀ D ≥ 1), as in the source. P_D may be empty a priori: no reading problem
  (it would just make the claim false, since 𝒜(∅) = ℤ[i] contains walks; not a way to make it easier).
  "𝒫_D depends only on D" is expressed by the ∃ P after ∀ D and before ∀ π and before the sequence f.
  The set P is a Finset ℕ with primes ≡ 1 mod 4 (`Nat.Prime`, `% 4 = 1`).

Claims 2 and 3.
* Excerpt comparison: four-paper lines 35-45 (0,1,letters; union, concat, complement in Σ*, star;
  height equations) and finite-monoid-paper lines 59-70 (same constants, same operations, complement
  relative to Σ*, same equations; P^* height is 1+sht P vs sht P+1, equal). So one shared GRE, lang,
  sht, HeightLE is used for both. Four-paper says h_Σ(L) is the min height of an expression defining L
  (line 47-48); monoid paper says min over expressions denoting L; same.
* h_Σ(L) ≤ k is stated as ∃ expression of height ≤ k denoting L. Equivalent to min ≤ k whenever some
  expression exists; if none existed the minimum would be undefined (or ∞) and the bound would not hold,
  and ∃ is false: the existential form is not weaker. For regular L expressions exist anyway.
* Regular: `Language.IsRegular` (∃ Fintype σ, DFA with accepts = L), matching the monoid excerpt. The
  four paper says only "regular language"; standard meaning, equivalent to DFA acceptance
  (Kleene); both readings use the same notion.
* Finite alphabet: a `Type` with `[Fintype S]` (S because Σ is reserved Lean syntax). Any finite set
  arises this way, and universe Type 0 loses nothing (finite alphabet up to bijection). Letters need no
  `DecidableEq`. Empty alphabet is allowed, as in the source ("every finite alphabet").
* Union is `+` on `Language` (set union; `Language.add`). Complement in `Language α = Set (List α)` is relative to all words. `Language` multiplication is
  concatenation of languages, `KStar.kstar` the Kleene star (Mathlib `Language.instKStar`).
-/

end ReaderCov7B
