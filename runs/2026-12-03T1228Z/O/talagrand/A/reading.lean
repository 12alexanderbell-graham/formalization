import Mathlib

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
