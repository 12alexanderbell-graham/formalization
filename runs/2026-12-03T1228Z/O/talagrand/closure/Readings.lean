import Mathlib

section WrapA  -- (wrapper added in the concatenation; reader A's file verbatim below, imports removed)

/-!
# Blind reading (reader A) of O144: Talagrand's expectation thresholds and discrete convexity

Two papers.

* `threshold.tex`: integral and fractional expectation thresholds are within the universal
  factor `25 * 512 ^ 4` (Theorem `thm:main`), the budget-preserving restatement after it, and
  Corollary `cor:two-unions`.
* `convexity.tex`: Talagrand's discrete-convexity conjecture with `k = 2 ^ 75`
  (Theorem `thm:main`), the positive-selector consequence, Corollary `cor:two-union`
  and the abstract's sentence.

Modelling of `2 ^ X`: the ground set is a type `X` with `[Fintype X]`; a subset of `X` is a
`Finset X`; a family that is to be covered (`F`, `Bad_2(A)`, `E_k(D)`, ...) is a
`Set (Finset X)`; a cover `G` (over which we sum) is a `Finset (Finset X)`. Since `X` is finite,
every subfamily of `2 ^ X` is finite, so this loses nothing. For the second paper,
`[N] = {1, ..., N}` is modelled by `Fin N` (a relabelling).

All powers `p ^ |S|` are monoid powers with natural exponent, so `p ^ 0 = 1` also for `p = 0`,
exactly as the text stipulates.
-/

namespace ReaderA

open Finset

/-! ## Paper 1: `threshold.tex` -/

section Threshold

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `⟨G⟩ = {H ⊆ X : ∃ S ∈ G, S ⊆ H}`. -/
def upGen (G : Finset (Finset X)) : Set (Finset X) :=
  {H | ∃ S ∈ G, S ⊆ H}

/-- `c_p(G) = ∑_{S ∈ G} p ^ |S|` (natural-number exponent, so `p ^ 0 = 1` even for `p = 0`). -/
def costP (p : ℝ) (G : Finset (Finset X)) : ℝ :=
  ∑ S ∈ G, p ^ S.card

/-- `⟨g⟩ = {H ⊆ X : ∑_{S ⊆ H} g(S) ≥ 1}`. -/
def fracGen (g : Finset X → ℝ) : Set (Finset X) :=
  {H | 1 ≤ ∑ S ∈ H.powerset, g S}

/-- `w(g, p) = ∑_{S ⊆ X} g(S) p ^ |S|`. -/
def weightP (g : Finset X → ℝ) (p : ℝ) : ℝ :=
  ∑ S : Finset X, g S * p ^ S.card

/-- `g : 2 ^ X → [0, 1]`. -/
def IsUnitValued (g : Finset X → ℝ) : Prop :=
  ∀ S, g S ∈ Set.Icc (0 : ℝ) 1

/-- `F` is `p`-small: there is a family `G` with `F ⊆ ⟨G⟩` and `c_p(G) ≤ 1/2`. -/
def IsPSmall (F : Set (Finset X)) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset X), F ⊆ upGen G ∧ costP p G ≤ 1 / 2

/-- Feasible set of the integral threshold: `{p ∈ [0,1] : F is p-small}`. -/
def intFeasible (F : Set (Finset X)) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧ IsPSmall F p}

/-- Feasible set of the fractional threshold:
`{p ∈ [0,1] : ∃ g : 2^X → [0,1], F ⊆ ⟨g⟩, w(g,p) ≤ 1/2}`. -/
def fracFeasible (F : Set (Finset X)) : Set ℝ :=
  {p | p ∈ Set.Icc (0 : ℝ) 1 ∧
    ∃ g : Finset X → ℝ, IsUnitValued g ∧ F ⊆ fracGen g ∧ weightP g p ≤ 1 / 2}

/-- `q(F)` is *a* (hence *the*) maximum of `intFeasible F`; no `sSup` is used. -/
def IsIntThreshold (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest (intFeasible F) q

/-- `q_f(F)` is *a* (hence *the*) maximum of `fracFeasible F`; no `sSup` is used. -/
def IsFracThreshold (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest (fracFeasible F) q

/-- Increasing (up-closed) family. -/
def IsIncreasing (F : Set (Finset X)) : Prop :=
  ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F

/-- Proper: `F ≠ 2 ^ X`. For an increasing family this is equivalent to `∅ ∉ F`. -/
def IsProper (F : Set (Finset X)) : Prop :=
  F ≠ Set.univ

/-- The paragraph "These maxima are well-defined": both maxima exist. -/
theorem reading_threshold_maxima_exist [Nonempty X] (F : Set (Finset X))
    (hne : F.Nonempty) (hprop : IsProper F) (hinc : IsIncreasing F) :
    (∃ q, IsIntThreshold F q) ∧ (∃ qf, IsFracThreshold F qf) := sorry

/-- Theorem `thm:main` (threshold.tex), with the existence of both maxima included:
`q_f(F) ≤ 25 * 512^4 * q(F)`. -/
theorem reading_threshold_thm_main [Nonempty X] (F : Set (Finset X))
    (hne : F.Nonempty) (hprop : IsProper F) (hinc : IsIncreasing F) :
    ∃ q qf : ℝ, IsIntThreshold F q ∧ IsFracThreshold F qf ∧
      qf ≤ 25 * 512 ^ 4 * q := sorry

/-- Theorem `thm:main` (threshold.tex), in the form "for the maxima, whatever they are". -/
theorem reading_threshold_thm_main_forall [Nonempty X] (F : Set (Finset X))
    (hne : F.Nonempty) (hprop : IsProper F) (hinc : IsIncreasing F) :
    ∀ q qf : ℝ, IsIntThreshold F q → IsFracThreshold F qf →
      qf ≤ 25 * 512 ^ 4 * q := sorry

/-- The sentence after Theorem `thm:main`: every fractional cover of cost at most `1/2` at a
parameter `r` admits an integral cover of cost at most `1/2` at `r / (25 * 512^4)`.
Hypotheses on `X` and `F` are those of the theorem. -/
theorem reading_threshold_budget [Nonempty X] (F : Set (Finset X))
    (hne : F.Nonempty) (hprop : IsProper F) (hinc : IsIncreasing F) :
    ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ g : Finset X → ℝ, IsUnitValued g →
      F ⊆ fracGen g → weightP g r ≤ 1 / 2 →
      ∃ G : Finset (Finset X), F ⊆ upGen G ∧ costP (r / (25 * 512 ^ 4)) G ≤ 1 / 2 := sorry

/-- `μ_p(A) = P(X_p ∈ A) = ∑_{S ∈ A} p^|S| (1-p)^|X \ S|`. -/
noncomputable def muP (p : ℝ) (A : Set (Finset X)) : ℝ :=
  ∑ S : Finset X, A.indicator (fun T : Finset X => p ^ T.card * (1 - p) ^ (Tᶜ).card) S

/-- `Bad_2(A) = {S ⊆ X : S ⊄ A₁ ∪ A₂ for all A₁, A₂ ∈ A}`. -/
def bad2 (A : Set (Finset X)) : Set (Finset X) :=
  {S | ∀ A₁ ∈ A, ∀ A₂ ∈ A, ¬ S ⊆ A₁ ∪ A₂}

/-- Corollary `cor:two-unions` (threshold.tex), displayed form. -/
theorem reading_threshold_cor_two_unions [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    ∃ G : Finset (Finset X), bad2 A ⊆ upGen G ∧
      ∑ S ∈ G, (p / (2 * (25 * 512 ^ 4 : ℝ))) ^ S.card ≤ 1 / 2 := sorry

/-- Corollary `cor:two-unions` (threshold.tex), "in particular" form. -/
theorem reading_threshold_cor_two_unions_small [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    IsPSmall (bad2 A) (p / (2 * (25 * 512 ^ 4 : ℝ))) := sorry

end Threshold

/-! ## Paper 2: `convexity.tex` -/

section Convexity

/-- `μ_p(D)` on `2^[N]`, `[N]` modelled by `Fin N`:
`μ_p(D) = ∑_{S ∈ D} p^|S| (1-p)^(N - |S|)`, the complement cardinality written as `|Sᶜ|`. -/
noncomputable def muPC (N : ℕ) (p : ℝ) (D : Set (Finset (Fin N))) : ℝ :=
  ∑ S : Finset (Fin N), D.indicator (fun T => p ^ T.card * (1 - p) ^ (Tᶜ).card) S

/-- `E_k(D) = {S ⊆ [N] : S ⊄ D₁ ∪ ⋯ ∪ D_k for all D₁, …, D_k ∈ D}` (tuples may repeat). -/
def exceptional (N k : ℕ) (D : Set (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {S | ∀ Ds : Fin k → Finset (Fin N), (∀ i, Ds i ∈ D) →
    ¬ S ⊆ (Finset.univ : Finset (Fin k)).biUnion Ds}

/-- `G` covers `A`: every `S ∈ A` contains some `I ∈ G`. -/
def Covers {N : ℕ} (G : Finset (Finset (Fin N))) (A : Set (Finset (Fin N))) : Prop :=
  ∀ S ∈ A, ∃ I ∈ G, I ⊆ S

/-- `c_ρ(G) = ∑_{I ∈ G} ρ ^ |I|` (defined for every real `ρ`; the text uses `ρ ∈ (0,1)`). -/
def costC {N : ℕ} (ρ : ℝ) (G : Finset (Finset (Fin N))) : ℝ :=
  ∑ I ∈ G, ρ ^ I.card

/-- `A` is `p`-small: it has a cover `G` with `c_p(G) ≤ 1/2`. -/
def IsPSmallC {N : ℕ} (A : Set (Finset (Fin N))) (p : ℝ) : Prop :=
  ∃ G : Finset (Finset (Fin N)), Covers G A ∧ costC p G ≤ 1 / 2

/-- Theorem `thm:main` (convexity.tex), `k = 2^75`. -/
theorem reading_convexity_thm_main (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (D : Set (Finset (Fin N))) :
    1 - 1 / ((2 ^ 75 : ℕ) : ℝ) ≤ muPC N p D → IsPSmallC (exceptional N (2 ^ 75) D) p := sorry

/-- `φ(S) = sup_{t ∈ T} ∑_{i ∈ S} t_i`, valued in `[0, ∞]` (the supremum may be infinite). -/
noncomputable def selectorPhi {N : ℕ} (T : Set (Fin N → ℝ)) (S : Finset (Fin N)) : ENNReal :=
  ⨆ t ∈ T, ENNReal.ofReal (∑ i ∈ S, t i)

/-- `M = E_{μ_p} φ = ∑_S μ_p({S}) φ(S)`, in `[0, ∞]`. -/
noncomputable def selectorMean {N : ℕ} (p : ℝ) (T : Set (Fin N → ℝ)) : ENNReal :=
  ∑ S : Finset (Fin N),
    ENNReal.ofReal (p ^ S.card * (1 - p) ^ (Sᶜ).card) * selectorPhi T S

/-- Positive-selector consequence (convexity.tex): for nonempty `T ⊆ [0,∞)^N` with
`0 < M < ∞`, `{S : φ(S) ≥ k^2 M}` is `p`-small for `k = 2^75`. -/
theorem reading_convexity_positive_selector (N : ℕ) (hN : 1 ≤ N) (p : ℝ)
    (hp : p ∈ Set.Ioo (0 : ℝ) 1) (T : Set (Fin N → ℝ)) (hT : T.Nonempty)
    (hTnn : ∀ t ∈ T, ∀ i, 0 ≤ t i)
    (hM0 : 0 < selectorMean p T) (hMtop : selectorMean p T < ⊤) :
    IsPSmallC {S : Finset (Fin N) |
      ((2 ^ 75 : ℕ) : ENNReal) ^ 2 * selectorMean p T ≤ selectorPhi T S} p := sorry

/-- Corollary `cor:two-union` (convexity.tex). -/
theorem reading_convexity_cor_two_union :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∀ D : Set (Finset (Fin N)), 1 / 2 < muPC N p D →
        IsPSmallC (exceptional N 2 D) (p / C) := sorry

/-- The last line of the proof of `cor:two-union`: `C = 50 * 512^4` suffices. -/
theorem reading_convexity_cor_two_union_explicit :
    ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∀ D : Set (Finset (Fin N)), 1 / 2 < muPC N p D →
        IsPSmallC (exceptional N 2 D) (p / (50 * 512 ^ 4)) := sorry

/-- The abstract's sentence: there is a universal integer `k` such that, whenever an arbitrary
family has Bernoulli product measure at least `1 - 1/k`, the sets not contained in a union of
`k` members admit a cover of total cost at most `1/2` at the same density. -/
theorem reading_convexity_abstract :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ N : ℕ, 1 ≤ N → ∀ p ∈ Set.Ioo (0 : ℝ) 1,
      ∀ D : Set (Finset (Fin N)), 1 - 1 / (k : ℝ) ≤ muPC N p D →
        IsPSmallC (exceptional N k D) p := sorry

end Convexity

end ReaderA

/-
AMBIGUITIES AND CHOICES (reader A)

threshold.tex

1. `2^X`. `X` is a type with `[Fintype X]`; subsets are `Finset X`. Families to be covered
   are `Set (Finset X)` (all finite anyway); covers `G` are `Finset (Finset X)` so that
   `c_p(G)` is a genuine finite sum. "finite nonempty X" is `[Fintype X] [Nonempty X]`.
2. `p^0 = 1` including `p = 0`: Lean's monoid power `p ^ (n : ℕ)` has `0 ^ 0 = 1`; no `rpow`
   is used anywhere.
3. `g : 2^X → [0,1]` is `g : Finset X → ℝ` with the predicate `IsUnitValued g`
   (`∀ S, g S ∈ [0,1]`), included in the fractional feasibility set as printed.
4. `q(F)`, `q_f(F)` as maxima: no `sSup`. `IsIntThreshold F q := IsGreatest (intFeasible F) q`
   (resp. fractional). The main theorem is stated (a) with existence of both maxima included
   (`∃ q qf, IsGreatest .. ∧ IsGreatest .. ∧ qf ≤ C q`) and (b) in the `∀`-form; the
   separate theorem `reading_threshold_maxima_exist` records the paragraph "These maxima are
   well-defined". The feasible sets are taken inside `[0,1]` as printed.
5. "proper": read as `F ≠ 2^X` (`IsProper`). For an increasing family this is equivalent to
   `∅ ∉ F` (the text uses "Since ∅ ∉ F"). "nonempty": `F.Nonempty`. "increasing":
   up-closed under `⊆`.
6. The "sentence after" `thm:main`: read as a statement under the same hypotheses on `X` and
   `F` (finite nonempty `X`, nonempty proper increasing `F`), for every `r ∈ [0,1]` and every
   fractional cover `g` with values in `[0,1]` (the text's notion of fractional cover), giving
   an integral cover with cost `≤ 1/2` at `r/(25·512^4)`. Not restricted to the maximal `r`.
7. `μ_p(A) = P(X_p ∈ A)` is written as the explicit finite sum
   `∑_{S ∈ A} p^|S| (1-p)^|Sᶜ|` (via `Set.indicator`), which is the law of `X_p`; `|X| - |S|`
   is written as `|Sᶜ|` to avoid natural subtraction.
8. Corollary `cor:two-unions`: `A ⊆ 2^X` arbitrary (no monotonicity). `C = 25·512^4` is
   inlined. Both the displayed form (explicit sum with `(p/(2C))^|S|`) and the "in particular"
   `p/(2C)`-small form are stated. The family `G ⊆ 2^X` is a `Finset (Finset X)`.
9. The first paper's abstract is not stated separately; it is the content of `thm:main`.

convexity.tex

10. `[N] = {1,…,N}` is modelled by `Fin N = {0,…,N-1}` (a relabelling; harmless).
11. `μ_p` is the explicit product measure formula, as in item 7, on `Fin N`.
12. `E_k(D)`: tuples are functions `Fin k → Finset (Fin N)` with values in `D`, repeats
    allowed; the union is `Finset.biUnion`. If `D = ∅` then `E_k(D)` is all of `2^[N]`, as the
    printed definition says (vacuous quantifier).
13. `c_ρ` is defined for all real `ρ`; the text defines it for `ρ ∈ (0,1)`. All uses are at
    `ρ ∈ (0,1)` (`p`, and `p/C` with `C ≥ 1`).
14. `k = 2^75` is the natural number `2 ^ 75`; `1/k` is the real `1 / ((2^75 : ℕ) : ℝ)`,
    nonzero, so no `x/0` junk.
15. Positive selectors: `T ⊆ [0,∞)^N` is a nonempty `Set (Fin N → ℝ)` with nonnegative
    coordinates. `φ(S)` is an `ENNReal` supremum (it can be `+∞` if `T` is unbounded), so no
    real `iSup` junk. `M = E_{μ_p} φ` is the `ENNReal` sum `∑_S μ_p({S}) φ(S)`; hypotheses
    `0 < M` and `M < ⊤` as printed. `k^2 M` is computed in `ENNReal` (finite since `M < ⊤`).
    The surrounding context ("for every integer N ≥ 1, every p ∈ (0,1)") is added.
16. Corollary `cor:two-union`: `∃ C : ℝ, 1 ≤ C ∧ ∀ N ≥ 1, ∀ p ∈ (0,1), ∀ D, μ_p(D) > 1/2 →
    E_2(D) is (p/C)-small`. The constant `C = 50·512^4` from the proof is a separate theorem.
17. Abstract: "universal integer k" read as `∃ k : ℕ, 1 ≤ k` (the definition of `E_k` requires
    `k ≥ 1`, and `1/k` would be junk at `k = 0`), uniform in `N ≥ 1`, `p ∈ (0,1)`, `D`.
    "Bernoulli product measure at least 1 - 1/k" is `1 - 1/k ≤ μ_p(D)`; "cover of total cost at
    most 1/2 at the same density" is `p`-smallness of `E_k(D)` at `p`.
18. "p-small" is defined separately in each paper (`IsPSmall` with `F ⊆ ⟨G⟩`, `IsPSmallC` with
    `Covers`); they are the same notion.
-/

end WrapA

section WrapB  -- (wrapper added in the concatenation; reader B's file verbatim below, imports removed)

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

end WrapB

section WrapC  -- (wrapper added in the concatenation; reader C's file verbatim below, imports removed)

/-!
Blind reading C of target O, family `talagrand`: the expectation-threshold paper
(Talagrand's conjecture, fractional versus integral thresholds) and the discrete
convexity paper. All notions are written from the printed text; the claims are
`sorry`-stated readings.
-/

namespace ReaderC

/-! ### Expectation thresholds (threshold.tex) -/

section Thresholds

variable {X : Type} [Fintype X] [DecidableEq X]

/-- `⟨G⟩` for a generator family `G ⊆ 2^X` (a finite family, since `X` is finite):
all `H ⊆ X` containing some `S ∈ G`. -/
def upcl (G : Finset (Finset X)) : Set (Finset X) :=
  {H | ∃ S ∈ G, S ⊆ H}

/-- `c_p(G) = ∑_{S ∈ G} p^{|S|}`; `p ^ 0 = 1` holds for every real `p`, including `p = 0`. -/
def cost (G : Finset (Finset X)) (p : ℝ) : ℝ :=
  ∑ S ∈ G, p ^ S.card

/-- `F` is `p`-small: some generator family `G` with `F ⊆ ⟨G⟩` and `c_p(G) ≤ 1/2`. -/
def PSmall (p : ℝ) (F : Set (Finset X)) : Prop :=
  ∃ G : Finset (Finset X), F ⊆ upcl G ∧ cost G p ≤ 1 / 2

/-- `⟨g⟩ = {H : ∑_{S ⊆ H} g(S) ≥ 1}` for `g : 2^X → ℝ`. -/
def fupcl (g : Finset X → ℝ) : Set (Finset X) :=
  {H | 1 ≤ ∑ S ∈ Finset.univ.filter (fun S => S ⊆ H), g S}

/-- `w(g,p) = ∑_{S ⊆ X} g(S) p^{|S|}`. -/
def wcost (g : Finset X → ℝ) (p : ℝ) : ℝ :=
  ∑ S : Finset X, g S * p ^ S.card

/-- `g : 2^X → [0,1]`. -/
def IsFracFn (g : Finset X → ℝ) : Prop :=
  ∀ S : Finset X, 0 ≤ g S ∧ g S ≤ 1

/-- The fractional feasibility predicate at parameter `p`:
some `g : 2^X → [0,1]` with `F ⊆ ⟨g⟩` and `w(g,p) ≤ 1/2`. -/
def FracFeas (p : ℝ) (F : Set (Finset X)) : Prop :=
  ∃ g : Finset X → ℝ, IsFracFn g ∧ F ⊆ fupcl g ∧ wcost g p ≤ 1 / 2

/-- Nonempty proper increasing family. "Proper" is read as `F ≠ 2^X`. -/
def NonemptyProperIncr (F : Set (Finset X)) : Prop :=
  F.Nonempty ∧ F ≠ Set.univ ∧ ∀ A B : Finset X, A ∈ F → A ⊆ B → B ∈ F

/-- `q(F) = max {p ∈ [0,1] : F is p-small}`, stated as "`q` is the greatest element of the
feasible set", so that no `sSup` of a junk set is used. -/
def IsIntMax (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ PSmall p F} q

/-- `q_f(F) = max {p ∈ [0,1] : ∃ g, F ⊆ ⟨g⟩, w(g,p) ≤ 1/2}`, as a greatest element. -/
def IsFracMax (F : Set (Finset X)) (q : ℝ) : Prop :=
  IsGreatest {p : ℝ | p ∈ Set.Icc (0 : ℝ) 1 ∧ FracFeas p F} q

/-- Theorem thm:main: `q_f(F) ≤ 25 · 512^4 · q(F)`, for every finite nonempty `X` and every
nonempty proper increasing `F ⊆ 2^X`, with the maxima given as hypotheses. -/
theorem reading_thm_main [Nonempty X] (F : Set (Finset X)) (hF : NonemptyProperIncr F)
    (q qf : ℝ) (hq : IsIntMax F q) (hqf : IsFracMax F qf) :
    qf ≤ 25 * 512 ^ 4 * q := by
  sorry

/-- The sentence after thm:main: every fractional cover of cost at most `1/2` at a parameter `r`
gives an integral cover of cost at most `1/2` at `r / (25 · 512^4)`. -/
theorem reading_thm_main_budget [Nonempty X] (F : Set (Finset X)) (hF : NonemptyProperIncr F)
    (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1) (g : Finset X → ℝ) (hg : IsFracFn g)
    (hcov : F ⊆ fupcl g) (hcost : wcost g r ≤ 1 / 2) :
    PSmall (r / (25 * 512 ^ 4)) F := by
  sorry

open Classical in
/-- `μ_p(A) = P(X_p ∈ A)` for `X_p` containing each element independently with probability `p`.
On a finite `X` this is the finite sum over `H ∈ A` of `P(X_p = H) = p^{|H|} (1-p)^{|X \ H|}`.
The complement count `(univ \ H).card` is used so that no natural subtraction occurs. -/
noncomputable def muP (p : ℝ) (A : Set (Finset X)) : ℝ :=
  ∑ H ∈ Finset.univ.filter (fun H => H ∈ A), p ^ H.card * (1 - p) ^ (Finset.univ \ H).card

/-- `Bad_2(A) = {S ⊆ X : S ⊄ A_1 ∪ A_2 for all A_1, A_2 ∈ A}`. -/
def Bad2 (A : Set (Finset X)) : Set (Finset X) :=
  {S | ∀ A1 ∈ A, ∀ A2 ∈ A, ¬ S ⊆ A1 ∪ A2}

/-- Corollary cor:two-unions, with `C = 25 · 512^4` and `0 < p < 1`, `μ_p(A) > 1/2`; the cover
`G` with `Bad_2(A) ⊆ ⟨G⟩` and `∑ (p/(2C))^{|S|} ≤ 1/2` is the content of `PSmall`
at parameter `p / (2C)`. -/
theorem reading_cor_two_unions [Nonempty X] (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (A : Set (Finset X)) (hA : 1 / 2 < muP p A) :
    PSmall (p / (2 * (25 * 512 ^ 4))) (Bad2 A) := by
  sorry

/-- The abstract, read as: there is a universal constant `C` such that, for every finite
nonempty `X` and every nonempty proper increasing `F ⊆ 2^X`, the fractional threshold is at most
`C` times the integral threshold (the same budget `1/2` in both). -/
theorem reading_abstract_thresholds :
    ∃ C : ℝ, ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nonempty Y] (F : Set (Finset Y)),
      NonemptyProperIncr F → ∀ q qf : ℝ, IsIntMax F q → IsFracMax F qf → qf ≤ C * q := by
  sorry

end Thresholds

/-! ### Discrete convexity (convexity.tex); the ground set is `Fin N`, i.e. `[N]` -/

section Convexity

/-- `E_k(D)`: the sets `S ⊆ [N]` with `S ⊄ D_1 ∪ ⋯ ∪ D_k` for all `D_1, …, D_k ∈ D`. A `k`-tuple
is a function `Fin k → Finset`, so repetitions are allowed. -/
def Ek {N : ℕ} (k : ℕ) (D : Set (Finset (Fin N))) : Set (Finset (Fin N)) :=
  {S | ∀ f : Fin k → Finset (Fin N), (∀ i, f i ∈ D) → ¬ S ⊆ Finset.univ.biUnion f}

/-- `G` covers `A`: every `S ∈ A` contains some `I ∈ G`. -/
def Covers {N : ℕ} (G : Finset (Finset (Fin N))) (A : Set (Finset (Fin N))) : Prop :=
  ∀ S ∈ A, ∃ I ∈ G, I ⊆ S

/-- `A` is `p`-small: some cover `G` with `c_p(G) = ∑_{I ∈ G} p^{|I|} ≤ 1/2`. -/
def PSmallC {N : ℕ} (p : ℝ) (A : Set (Finset (Fin N))) : Prop :=
  ∃ G : Finset (Finset (Fin N)), Covers G A ∧ ∑ I ∈ G, p ^ I.card ≤ 1 / 2

/-- Theorem thm:main of the convexity paper, with `k = 2^75`: if `μ_p(D) ≥ 1 - 1/k` then `E_k(D)`
is `p`-small. The family `D` is arbitrary. -/
theorem reading_conv_main (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (D : Set (Finset (Fin N))) (hD : 1 - 1 / ((2 ^ 75 : ℕ) : ℝ) ≤ muP p D) :
    PSmallC p (Ek (2 ^ 75) D) := by
  sorry

/-- The positive-selector consequence (as printed): for nonempty `T ⊆ [0,∞)^N`,
`φ(S) = sup_{t ∈ T} ∑_{i ∈ S} t_i` (in `ℝ≥0∞`), `M = E_{μ_p} φ` (weights
`p^{|D|}(1-p)^{|[N] \ D|}`), and `0 < M < ∞`, the set `{S : φ(S) ≥ k^2 M}` is `p`-small for
`k = 2^75`. -/
theorem reading_conv_selectors (N : ℕ) (hN : 1 ≤ N) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1)
    (T : Set (Fin N → ℝ)) (hTne : T.Nonempty) (hT : ∀ t ∈ T, ∀ i, 0 ≤ t i) :
    let φ : Finset (Fin N) → ENNReal := fun S => ⨆ t ∈ T, ENNReal.ofReal (∑ i ∈ S, t i)
    let M : ENNReal := ∑ D : Finset (Fin N),
      ENNReal.ofReal (p ^ D.card * (1 - p) ^ (Finset.univ \ D).card) * φ D
    0 < M → M < ⊤ → PSmallC p {S | ((2 ^ 75 : ℕ) : ENNReal) ^ 2 * M ≤ φ S} := by
  sorry

/-- The abstract, read as: there is a universal integer `k ≥ 1` such that, for every `N ≥ 1`
and every density `p ∈ (0,1)`, whenever `μ_p(D) ≥ 1 - 1/k`, the sets not contained in a union of
`k` members of `D` form a `p`-small family. -/
theorem reading_conv_abstract :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 - 1 / (k : ℝ) ≤ muP p D → PSmallC p (Ek k D) := by
  sorry

/-- Corollary cor:two-union: there is a universal `C ≥ 1` such that `μ_p(D) > 1/2` implies
`E_2(D)` is `(p/C)`-small. -/
theorem reading_conv_cor_two_union :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ p : ℝ, 0 < p → p < 1 →
      ∀ D : Set (Finset (Fin N)), 1 / 2 < muP p D → PSmallC (p / C) (Ek 2 D) := by
  sorry

end Convexity

end ReaderC

/-
AMBIGUITIES AND CHOICES (reader C, talagrand file)

1. Sets 2^X and 2^[N]: X is a `Fintype` with `DecidableEq`; generator families are
   `Finset (Finset X)` (finite, since 2^X is finite); the families F, A, D are `Set (Finset X)`.
   The convexity part uses `Fin N` for `[N]`, with `N ≥ 1` as printed.

2. Powers: `p ^ S.card` with `p : ℝ` (Monoid power) so `p ^ 0 = 1` for every real `p`, including
   `p = 0`, as printed. Parameters are restricted to `[0,1]` (or `(0,1)`) by the hypotheses.

3. Maxima q(F), q_f(F): read as "greatest element of the feasible set" (`IsGreatest`), not as
   `sSup`. The text proves the maxima exist (feasible sets contain 0 and are closed); our
   theorems take them as hypotheses, so they are vacuous if no maximum existed. That existence is
   not restated as a separate claim.

4. "Nonempty proper increasing family": `F.Nonempty`, `F ≠ Set.univ` (proper = not all of 2^X),
   and upward closed. For nonempty increasing F, properness is equivalent to `∅ ∉ F`, so the
   alternative reading gives the same class.

5. Fractional cover: `g : 2^X → [0,1]` as `Finset X → ℝ` with bounds `IsFracFn`; `⟨g⟩` is
   `{H : ∑_{S ⊆ H} g(S) ≥ 1}` summing over all subsets (including ∅) of H, as printed.
   `w(g,p) = ∑_{S ⊆ X} g(S) p^{|S|}` with the sum over all `S : Finset X`.

6. The "sentence after thm:main" is stated for `r ∈ [0,1]` (the parameter range of the text),
   with conclusion `PSmall (r / (25 · 512^4)) F`, which unfolds to an integral cover `G` with
   `F ⊆ ⟨G⟩` and `c_{r/C}(G) ≤ 1/2`.

7. Corollary cor:two-unions: `μ_p(A) = P(X_p ∈ A)` is the explicit finite sum over H ∈ A of
   `p^{|H|}(1-p)^{|X \ H|}` (product measure on a finite set; the complement count is
   `(univ \ H).card` to avoid natural subtraction). `Bad_2` ranges over all pairs A1, A2 in A
   (not necessarily distinct), as printed. The conclusion `PSmall (p/(2C)) (Bad2 A)` unfolds to
   `Bad_2(A) ⊆ ⟨G⟩` and `∑ (p/(2C))^{|S|} ≤ 1/2`. The text's proof needs `A` nonempty, which
   follows from `μ_p(A) > 1/2`; no monotonicity is assumed (none is in the statement).

8. Abstract (threshold paper): read as an existence of a universal constant `C` with the
   max-form comparison, quantifying over types `Y` with instances inside the `∀`. The printed
   constant is `25 · 512^4`; the abstract does not name it, so the reading is weaker than thm:main
   in form and equal in content.

9. Convexity: `E_k(D)` is defined with `k`-tuples `Fin k → Finset (Fin N)` (repetitions allowed,
   as printed); `D` is a `Set`, arbitrary. The cover notion `Covers` is "every `S ∈ A` contains
   some `I ∈ G`", and `c_ρ(G) = ∑ ρ^{|I|}`. `p`-small for convexity is `PSmallC`, which is
   the same notion as `PSmall` in the threshold part (written separately, as printed).

10. Theorem thm:main (convexity), `k = 2^75`: written with `k` as the natural number `2^75`, and
    `1 - 1/k` as a real with `k` cast from ℕ (k ≥ 1 so no division by zero). The statement
    does not quantify a universal constant: it is the printed one.

11. Positive selectors: `T ⊆ [0,∞)^N` as `Set (Fin N → ℝ)` with nonnegativity. `φ(S) = sup_{t∈T}
    ∑_{i∈S} t_i` is taken in `ENNReal` (`⨆ t ∈ T` over `ENNReal.ofReal` of the sum), so the
    supremum is never a junk real value; coordinates are nonnegative so `ofReal` is exact.
    `M = E_{μ_p} φ` is the finite sum over `D ⊆ [N]` with weight `p^{|D|}(1-p)^{|[N]\D|}`
    (`ofReal` of the product, which is nonnegative for `p ∈ (0,1)`). `0 < M < ∞` is a
    hypothesis, as printed. Product `0 * ⊤ = 0` in ENNReal is used if some weight is zero.
    The conclusion `{S : φ(S) ≥ k^2 M}` is `PSmallC p` on that set (`≥` written as `≤` on the
    left).

12. Corollary cor:two-union (convexity): `C` is existentially quantified with `1 ≤ C` (the
    text's "universal constant C ≥ 1"); the text's proof gives `C = 50 · 512^4` but the printed
    statement only says "there is a universal constant", so the reading keeps the existential.

13. Abstract (convexity): "a universal integer k": read as `∃ k : ℕ, 1 ≤ k`. The density
    quantifier `p ∈ (0,1)` is added (the abstract says "at the same density", which the theorem
    restricts to `(0,1)`); `N ≥ 1` is added as in the theorem. These two restrictions are my
    reading, not printed in the abstract.

14. Module-level junk avoidance: no natural subtraction (complement is a finset count), no
    division by zero (`1/k` with `k ≥ 1`, `p/(2C)` with `C > 0`), no `sSup`/`sInf` (IsGreatest
    and ENNReal `⨆`), no `Real.log`, no `tsum`, no measures or integrals in this file.
-/

end WrapC
