import Closure.FFBSDRankA
import Closure.FFUnivRankLowerA
import Closure.FFUnivFieldLower

/-!
# Reader A's rank claim for FunctionFieldBSD at every universe, from OpenAI's frozen `TheoremA` (row O176)

Run 2026-12-25T0827Z. For a global function field `K : Type u` over a finite `Fq` (reader A's hypotheses),
`FFUniv.lower Fq K` gives the same package at `Type` with `eK : K0 ≃+* K`; run 0027Z's `FFBSDRankA.rank_order_A` applies
to `FFUniv.lowerAV eK A` with the lowered family of local choices `FFUniv.lowerFamily eK cf`, and `FFUniv.lfun_lower`,
`FFUniv.rankAK_lower` carry its L-function and rank back.

* **`rank_order_A_univ`**: the order part of reader A's rank claim, at every universe, given the integrality of reader
  A's local factors (`hint`);
* **`reading_ffbsd_rank_A_univ_of_conv`**: reader A's rank claim (the statement of `ReaderFFBSDA.reading_ffbsd_rank`)
  at every universe, given the two background facts of run 0027Z (`hint`, `hconv`), which `TheoremA` does not state.
  So the universe restriction is gone; the background facts remain (the claim stays NOT CLOSED at statement level).
-/

universe u

namespace FFBSDRankAUniv

/-- **The order part of reader A's rank claim, at every universe, from OpenAI's frozen `TheoremA`.** -/
theorem rank_order_A_univ (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v)) :
    ∃ (c0 : ℝ) (f : ℂ → ℂ), MeromorphicOn f Set.univ ∧ (∀ s : ℂ, c0 < s.re → f s = ReaderFFBSDA.Lfun ℓ A cf s) ∧
      meromorphicOrderAt f 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) := by
  obtain ⟨c0, f, hm, hE, ho⟩ := FFBSDRankA.rank_order_A (FFUniv.lower Fq K).Fq0 (FFUniv.lower Fq K).K0
    ((FFUniv.lower Fq K).hconst hconst) (FFUniv.lowerAV.{u, 0} (FFUniv.lower Fq K).eK A) ℓ
    (by rw [FFUniv.ringChar_eq.{u, 0} (FFUniv.lower Fq K).eK]; exact hℓ)
    (FFUniv.lowerFamily.{u, 0} (FFUniv.lower Fq K).eK cf)
    (FFUniv.hint_lower.{u, 0} (FFUniv.lower Fq K).eK A ℓ cf hint)
  refine ⟨c0, f, hm, fun s hs => (hE s hs).trans (FFUniv.lfun_lower.{u, 0} _ A ℓ cf s), ?_⟩
  rw [ho, FFUniv.rankAK_lower.{u, 0}]

/-- **Reader A's rank claim at every universe, from OpenAI's frozen `TheoremA`**, given the integrality of reader A's
local factors (`hint`) and reader A's convergence part (`hconv`), the two background facts of the brief. -/
theorem reading_ffbsd_rank_A_univ_of_conv (Fq K : Type u) [Field Fq] [Finite Fq] [Field K]
    [Algebra Fq K] [Algebra (RatFunc Fq) K] [IsScalarTower Fq (RatFunc Fq) K] [FunctionField Fq K]
    (hconst : ∀ x : K, IsAlgebraic Fq x → x ∈ (algebraMap Fq K).range)
    (A : ReaderFFBSDA.AbelianVariety K) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ ringChar K)
    (cf : ∀ v : ReaderFFBSDA.Place K, ReaderFFBSDA.LocalChoice v)
    (hint : ∀ v, ∃ Z : Polynomial ℤ, Z.map (Int.castRingHom ℚ_[ℓ]) = ReaderFFBSDA.localPolyQl ℓ A (cf v))
    (hconv : ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q) :
    ∃ P Q : Polynomial ℂ, ReaderFFBSDA.IsRatContinuation (ReaderFFBSDA.Lfun ℓ A cf) (Nat.card Fq) P Q ∧
      meromorphicOrderAt (ReaderFFBSDA.ratFn (Nat.card Fq) P Q) 1 = ((ReaderFFBSDA.rankAK A : ℕ) : ℤ) :=
  (FFBSDRankSplitA.rank_iff_A _ _ (FFBSDRankSplitA.card_ne_zero Fq) _).mpr
    ⟨rank_order_A_univ Fq K hconst A ℓ hℓ cf hint, hconv⟩

end FFBSDRankAUniv

#print axioms FFBSDRankAUniv.rank_order_A_univ
#print axioms FFBSDRankAUniv.reading_ffbsd_rank_A_univ_of_conv
#print axioms FFUniv.localPoly_congr
#print axioms FFUniv.lfun_lower
#print axioms FFUniv.rankAK_lower
#print axioms FFUniv.frob_iffU
