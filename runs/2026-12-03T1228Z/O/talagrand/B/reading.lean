import Mathlib

/-!
Blind reading B of the two Talagrand-conjecture papers (expectation thresholds; discrete convexity).
Everything is stated through explicit feasibility predicates; no suprema or infima over reals are used.
See the comment block at the end of the file for every ambiguity and choice.
-/

open scoped Classical
open Finset

namespace ReaderB

/-- The constant `25 * 512^4` of the threshold paper. -/
def Cthr : ℝ := 25 * 512 ^ 4

/-! ## Paper 1: threshold.tex -/

section Threshold

variable {X : Type} [Fintype X]

/-- `⟨𝒢⟩ = {H ⊆ X : ∃ S ∈ 𝒢, S ⊆ H}`. Here `2^X` is `Finset X`. -/
def span (G : Finset (Finset X)) : Set (Finset X) := {H | ∃ S ∈ G, S ⊆ H}

/-- `c_p(𝒢) = ∑_{S ∈ 𝒢} p^{|S|}`; `p ^ 0 = 1` also for `p = 0` (Monoid.npow). -/
def cost (G : Finset (Finset X)) (p : ℝ) : ℝ := ∑ S ∈ G, p ^ S.card

/-- `⟨g⟩ = {H ⊆ X : ∑_{S ⊆ H} g(S) ≥ 1}`. -/
def fspan (g : Finset X → ℝ) : Set (Finset X) := {H | 1 ≤ ∑ S ∈ H.powerset, g S}

/-- `w(g,p) = ∑_{S ⊆ X} g(S) p^{|S|}`. -/
def wt (g : Finset X → ℝ) (p : ℝ) : ℝ := ∑ S : Finset X, g S * p ^ S.card

/-- increasing: closed under supersets. -/
def IsIncreasing (F : Set (Finset X)) : Prop := ∀ A ∈ F, ∀ B : Finset X, A ⊆ B → B ∈ F

/-- proper: not all of `2^X` (for an increasing family this is the same as `∅ ∉ F`). -/
def IsProper (F : Set (Finset X)) : Prop := F ≠ Set.univ

/-- `F` is `p`-small: some `𝒢` with `F ⊆ ⟨𝒢⟩` and `c_p(𝒢) ≤ 1/2`. -/
def PSmall (F : Set (Finset X)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset X), F ⊆ span G ∧ cost G p ≤ 1 / 2

/-- fractional smallness: some `g : 2^X → [0,1]` with `F ⊆ ⟨g⟩`, `w(g,p) ≤ 1/2`. -/
def FracSmall (F : Set (Finset X)) (p : ℝ) : Prop :=
  ∃ g : Finset X → ℝ, (∀ S, g S ∈ Set.Icc (0 : ℝ) 1) ∧ F ⊆ fspan g ∧ wt g p ≤ 1 / 2

/-- feasible parameter set for `q(F)`. -/
def intFeas (F : Set (Finset X)) : Set ℝ := {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ PSmall F p}

/-- feasible parameter set for `q_f(F)`. -/
def fracFeas (F : Set (Finset X)) : Set ℝ := {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ FracSmall F p}

/-- "`q` is `q(F)`": `q` is the greatest element of the feasible set (the printed `max`). -/
def IsQ (F : Set (Finset X)) (q : ℝ) : Prop := IsGreatest (intFeas F) q
/-- "`qf` is `q_f(F)`". -/
def IsQf (F : Set (Finset X)) (qf : ℝ) : Prop := IsGreatest (fracFeas F) qf

/-- "These maxima are well-defined" (for nonempty proper increasing `F`). -/
theorem readingThrWellDefined [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty)
    (hpr : IsProper F) (hinc : IsIncreasing F) :
    (∃ q, IsQ F q) ∧ (∃ qf, IsQf F qf) := sorry

/-- "In particular `q(F) ≤ q_f(F)`". -/
theorem readingThrQleQf (F : Set (Finset X)) (q qf : ℝ) (hq : IsQ F q) (hqf : IsQf F qf) :
    q ≤ qf := sorry

/-- Theorem thm:main of the threshold paper. -/
theorem readingThrMain [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty)
    (hpr : IsProper F) (hinc : IsIncreasing F) (q qf : ℝ) (hq : IsQ F q) (hqf : IsQf F qf) :
    qf ≤ Cthr * q := sorry

/-- The sentence after the theorem: every fractional cover of cost `≤ 1/2` at `r`
gives an integral cover of cost `≤ 1/2` at `r / (25 * 512^4)`. -/
theorem readingThrSentence [Nonempty X] (F : Set (Finset X)) (hne : F.Nonempty)
    (hpr : IsProper F) (hinc : IsIncreasing F) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (g : Finset X → ℝ) (hg : ∀ S, g S ∈ Set.Icc (0 : ℝ) 1) (hcov : F ⊆ fspan g)
    (hcost : wt g r ≤ 1 / 2) :
    ∃ G : Finset (Finset X), F ⊆ span G ∧ cost G (r / Cthr) ≤ 1 / 2 := sorry

/-- Abstract of the threshold paper: a universal constant factor, the same budget `1/2`. -/
theorem readingThrAbstract :
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X] [Nonempty X] (F : Set (Finset X)),
      F.Nonempty → IsProper F → IsIncreasing F →
      ∀ q qf : ℝ, IsQ F q → IsQf F qf → qf ≤ C * q := sorry

/-- `μ_p(𝒜) = P(X_p ∈ 𝒜)`, as the finite sum over `H ∈ 𝒜` of `∏_x (p if x ∈ H else 1-p)`. -/
noncomputable def muP (p : ℝ) (A : Set (Finset X)) : ℝ :=
  ∑ H : Finset X, if H ∈ A then ∏ x : X, (if x ∈ H then p else 1 - p) else 0

/-- `Bad₂(𝒜) = {S : ∀ A₁ A₂ ∈ 𝒜, S ⊄ A₁ ∪ A₂}`. -/
def Bad2 (A : Set (Finset X)) : Set (Finset X) :=
  {S | ∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ S ⊆ A₁ ∪ A₂}

/-- Corollary cor:two-unions of the threshold paper. -/
theorem readingThrTwoUnions [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    ∃ G : Finset (Finset X), Bad2 A ⊆ span G ∧ cost G (p / (2 * Cthr)) ≤ 1 / 2 := sorry

/-- "In particular `Bad₂(𝒜)` is `p/(2C)`-small." -/
theorem readingThrTwoUnionsSmall [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    PSmall (Bad2 A) (p / (2 * Cthr)) := sorry

end Threshold

/-! ## Paper 2: convexity.tex.  `[N] = Fin N`, `2^[N] = Finset (Fin N)`. -/

section Convexity

/-- `E_k(𝒟) = {S : ∀ D₁ … D_k ∈ 𝒟, S ⊄ D₁ ∪ ⋯ ∪ D_k}` (tuples `Fin k → _`, repeats allowed;
the union is `Finset.univ.sup`, which for `k ≥ 1` is the printed union). -/
def Ek {N : ℕ} (k : ℕ) (D : Set (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {S | ∀ T : Fin k → Finset (Fin N), (∀ i, T i ∈ D) → ¬ S ⊆ Finset.univ.sup T}

/-- `𝒢` covers `𝒜`: every `S ∈ 𝒜` contains some `I ∈ 𝒢`.  (This is `𝒜 ⊆ span 𝒢`.) -/
def Covers {N : ℕ} (G : Finset (Finset (Fin N))) (A : Set (Finset (Fin N))) : Prop :=
  ∀ S ∈ A, ∃ I ∈ G, I ⊆ S

/-- `c_ρ(𝒢) = ∑_{I ∈ 𝒢} ρ^{|I|}` (this is `cost` above). -/
def cRho {N : ℕ} (G : Finset (Finset (Fin N))) (ρ : ℝ) : ℝ := ∑ I ∈ G, ρ ^ I.card

/-- `p`-small as printed in convexity.tex: a cover `𝒢` with `c_p(𝒢) ≤ 1/2`. -/
def PSmall' {N : ℕ} (A : Set (Finset (Fin N))) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset (Fin N)), Covers G A ∧ cRho G p ≤ 1 / 2

/-- The universal integer of Theorem thm:main. -/
def kcvx : ℕ := 2 ^ 75

/-- Theorem thm:main of the convexity paper. -/
theorem readingCvxMain (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : Set (Finset (Fin N))) (hD : 1 - 1 / (kcvx : ℝ) ≤ muP p D) :
    PSmall' (Ek kcvx D) p := sorry

/-- Abstract of the convexity paper: a universal integer `k`. -/
theorem readingCvxAbstract :
    ∃ k : ℕ, 0 < k ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 - 1 / (k : ℝ) ≤ muP p D → PSmall' (Ek k D) p := sorry

/-- `φ(S) = sup_{t ∈ T} ∑_{i ∈ S} t_i` in `[0,∞]` (so no real-`sSup` junk). -/
noncomputable def phiSel {N : ℕ} (T : Set (Fin N → ℝ)) (S : Finset (Fin N)) : ENNReal :=
  ⨆ t ∈ T, ENNReal.ofReal (∑ i ∈ S, t i)

/-- `M = E_{μ_p} φ`, in `[0,∞]`. -/
noncomputable def meanSel {N : ℕ} (p : ℝ) (T : Set (Fin N → ℝ)) : ENNReal :=
  ∑ S : Finset (Fin N),
    ENNReal.ofReal (∏ x : Fin N, (if x ∈ S then p else 1 - p)) * phiSel T S

/-- The positive-selector consequence: for nonempty `T ⊆ [0,∞)^N` with `0 < M < ∞`,
`{S : φ(S) ≥ k² M}` is `p`-small, `k = 2^75`. -/
theorem readingCvxPositiveSelector (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (T : Set (Fin N → ℝ)) (hT : T.Nonempty) (hpos : ∀ t ∈ T, ∀ i, 0 ≤ t i)
    (hM0 : 0 < meanSel p T) (hM1 : meanSel p T < ⊤) :
    PSmall' {S | ((kcvx : ENNReal)) ^ 2 * meanSel p T ≤ phiSel T S} p := sorry

/-- Corollary cor:two-union of the convexity paper. -/
theorem readingCvxTwoUnion :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 / 2 < muP p D → PSmall' (Ek 2 D) (p / C) := sorry

end Convexity

end ReaderB

/-
AMBIGUITIES AND CHOICES (blind reader B).

Modelling of 2^X.  Threshold paper: `X : Type` with `[Fintype X]`, and 2^X = `Finset X`; families are
`Set (Finset X)`; the generator families 𝒢 are `Finset (Finset X)` (finite since 2^X is finite, so
sums are finite sums and there is no tsum). Convexity paper: [N] = `Fin N`, N ≥ 1 is an explicit
hypothesis in the theorems (the text says "every integer N ≥ 1"), 2^[N] = `Finset (Fin N)`.
X is in `Type` (universe 0) in readingThrAbstract only because a universal statement needs fixed
universe; this loses nothing since X is finite. "Nonempty X" is `[Nonempty X]`.

p^0 = 1 including p = 0: `p ^ S.card` is Monoid.npow with exponent a natural number, and
`0 ^ 0 = 1`; no rpow is used. The sums in c_p, w use `Finset.sum`. `∑ S ⊆ H` is
`∑ S ∈ H.powerset`; `∑_{S ⊆ X}` is a sum over `Finset.univ : Finset (Finset X)`.

g : 2^X → [0,1]: modelled as `g : Finset X → ℝ` plus the hypothesis `∀ S, g S ∈ Icc 0 1`
(bundled in `FracSmall`; in readingThrSentence as hypothesis hg). The families ⟨G⟩ and ⟨g⟩ are `span`, `fspan`.

"Proper": the paper never defines it. I use `F ≠ Set.univ` (F is not all of 2^X).
For an increasing nonempty F this is equivalent to `∅ ∉ F`, the form the paper actually uses
("Since ∅ ∉ F ..." and "proper because ∅ ∉ Bad₂"). Alternative reading: proper = ∅ ∉ F directly;
the two agree under `IsIncreasing` and `F.Nonempty` (hence no change to the theorems).
"Increasing": upward closed under ⊆. "Nonempty": F.Nonempty.

The maxima q(F), q_f(F): to avoid sSup junk I never define q as sSup. The feasible sets `intFeas F`,
`fracFeas F` are defined as sets of reals, and "q = q(F)" is `IsGreatest (intFeas F) q` (`IsQ`),
"qf = q_f(F)" is `IsQf`. Theorems quantify over q, qf with these predicates. Well-definedness (the
maximum exists; the paper proves it in a paragraph) is stated separately in readingThrWellDefined, so
the main theorem is not vacuous on any family where the max exists, and is genuinely false-able if
IsQ failed to have witnesses. The hypotheses of readingThrWellDefined include nonempty, proper,
increasing (needed for the printed argument "∅ ∉ F so 0 is feasible"); I did not require them in
readingThrQleQf, which is stated for any F and any q, qf that are the greatest elements, as the text
says "In particular q ≤ q_f" without hypothesis beyond the setup (the setup is nonempty proper increasing;
this extra generality is harmless but is a deviation: strictly the setup of the paper is the
standing hypotheses; the extra generality is true).
The cost and the feasibility parameter p range over `Set.Icc 0 1` explicitly (`p ∈ [0,1]` in the text).
Existence of the maximum for q_f uses compactness in the paper; not needed here.

The sentence after Theorem thm:main: "every fractional cover of cost ≤ 1/2 at a parameter r admits an
integral cover of cost ≤ 1/2 at r/(25·512⁴)". Formalised as readingThrSentence: for r ∈ [0,1], g : 2^X→[0,1]
with F ⊆ ⟨g⟩, w(g,r) ≤ 1/2, there is 𝒢 with F ⊆ ⟨𝒢⟩, c_{r/C}(𝒢) ≤ 1/2. The hypotheses (nonempty proper
increasing F, X finite nonempty) are those of the surrounding paragraph. Ambiguity: whether r is
restricted to [0,1] (I assume yes: "p ∈ [0,1] throughout"). Division by Cthr, a nonzero numeral, so no junk.
"The constant is independent of |X|": modelled in readingThrAbstract (∃ C ∀ X ...). The remark
"independent of the support of the fractional cover" is the same universality (no extra hypothesis on g).

μ_p(𝒜) = P(X_p ∈ 𝒜): defined as the explicit finite sum over H ∈ 𝒜 of ∏_x (p if x ∈ H else 1-p). This avoids the ℕ-subtraction
form p^{|H|}(1-p)^{|X|-|H|} and avoids Measure.pi; it is the standard mass function of independent inclusion.
For p ∈ (0,1) (the only range used) the product is the true probability. Real-valued, always a finite sum.
This sum is used for both papers (`muP`); in the convexity paper μ_p is on 2^[N] with p ∈ (0,1) (required explicitly).

Bad₂(𝒜): as printed, quantified over all A₁, A₂ ∈ 𝒜 (repeats allowed; the paper's A₁, A₂ may be equal).
Note when 𝒜 is empty Bad₂ is all of 2^X; but μ_p(𝒜) > 1/2 excludes that.
Corollary cor:two-unions: "There is a family 𝒢 ⊆ 2^X such that Bad₂(𝒜) ⊆ ⟨𝒢⟩ and ∑ (p/(2C))^{|S|} ≤ 1/2" is readingThrTwoUnions,
with C = Cthr (the corollary says "Set C = 25·512⁴"). I stated also "in particular p/(2C)-small" separately, as
PSmall. The final remark "No monotonicity assumption on 𝒜 is needed" is reflected by 𝒜 arbitrary.
Strictness: μ_p(𝒜) > 1/2 as printed (hA : 1/2 < muP). Real numbers `1/2` is ℝ-division of numerals, no junk.

Convexity paper.
E_k(𝒟): tuples as `Fin k → Finset (Fin N)` with all T i ∈ 𝒟; union is `Finset.univ.sup T`. For k = 0 this would be sup over the
empty index = ∅ (junk-ish) but all theorems use k ≥ 1 (k = 2^75, k = 2; in readingCvxAbstract `0 < k`).
2^75 is `kcvx : ℕ`; the type `Fin (2^75)` is a huge type but is only a type, never enumerated by computation.
"covers": 𝒢 covers 𝒜 iff ∀ S ∈ 𝒜, ∃ I ∈ 𝒢, I ⊆ S (`Covers`), as printed (equivalent to 𝒜 ⊆ span 𝒢).
c_ρ with ρ ∈ (0,1) in text; `cRho` is defined for all real ρ (npow, no junk); the ρ-range restriction is only
in the hypotheses of the theorems (p ∈ (0,1)).
"p-small as printed there": PSmall' (cover with c_p ≤ 1/2). Smallness of E_2(𝒟) at density p/C in readingCvxTwoUnion:
p/C with C ≥ 1 real; ∃ C with 1 ≤ C placed as in the text ("universal constant C ≥ 1").
Theorem thm:main: "μ_p(𝒟) ≥ 1 - 1/k ⟹ E_k(𝒟) p-small", k = 2^75 cast to ℝ (nonzero, no junk).
The abstract: "universal integer k" is ∃ k : ℕ, 0 < k (0 < k avoids 1/0 = 0 junk) ... "same density" is p.

Positive selectors: φ(S)= sup_{t ∈ T} ∑_{i∈S} t_i. This supremum could be +∞ if T is unbounded, so I take it in ENNReal
(`ENNReal.ofReal` of the sums, which are ≥ 0 anyway under the hypothesis hpos); M = E_{μ_p} φ is the ENNReal finite sum
(weights `ENNReal.ofReal` of the nonneg product). "0 < M < ∞" is `0 < meanSel ∧ meanSel < ⊤`. k²M uses ENNReal arithmetic, k cast
as ENNReal. Conclusion {S : φ(S) ≥ k² M} is p-small. Here the paper's proof sketch "Indeed, Markov ..." is not formalised
(it is an argument), only the stated consequence. Assumption N ≥ 1 added (the source's N ≥ 1), and T ⊆ [0,∞)^N as hpos.
Hypothesis p ∈ (0,1) is inherited from the section's standing assumption.

Other: all measures are finite sums, so no measurability issues. No sSup, no Nat.card, no ncard, no tsum are used.
Cor. cor:two-union in the convexity paper has "universal constant C ≥ 1"; its proof says C = 50·512⁴ suffices;
I state only the printed ∃ C. The "Related developments" statements (Park, Li, Hua–Song–Tudose, ... ) are citations and are not formalised.
The paper's claim "In particular q(F) ≤ q_f(F), by taking g to be the indicator of an integral cover" is readingThrQleQf.
Unformalised: the sentence "Its integral feasibility is a finite union of closed subsets of [0,1]" (proof remark).
-/
