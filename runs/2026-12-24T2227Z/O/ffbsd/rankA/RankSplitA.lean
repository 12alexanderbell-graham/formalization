import Readings.FFBSDA
import Closure.FFBSDHalf

/-!
# O176 FunctionFieldBSD: reader A's rank claim = an order claim from SOME half-plane + reader A's convergence part

Run 2026-12-24T2227Z, piece (a1) of `RANK_A_ROUTE.md`. Reader A's `reading_ffbsd_rank` asks for polynomials `P Q`
with `IsRatContinuation L q P Q` (`Q ≠ 0`, and on `3/2 < Re s`: `Q(q^{-s}) ≠ 0` and `L s = P(q^{-s})/Q(q^{-s})`) and
`ord_{s=1} P(q^{-s})/Q(q^{-s}) = r`. For ANY `L : ℂ → ℂ`, any `q ≠ 0` and any `r`, `rank_iff_A` shows this is
equivalent to

* (order part) some meromorphic `f` agrees with `L` on SOME half-plane `c < Re s` and has order `r` at `1`, and
* (convergence part) `∃ P Q, IsRatContinuation L q P Q` (Weil's bound for reader A's Euler product, which OpenAI's
  `TheoremA` does not state; the same background conjunct as reader B's, `FFBSDRankSplit.rank_iff`).

Mathlib only, every universe.
-/

open Filter Topology

namespace FFBSDRankSplitA

open ReaderFFBSDA

/-- Reader A's `ratFn q P Q` is meromorphic on `ℂ` for `q ≠ 0`. -/
theorem meromorphicOn_ratFn (q : ℕ) (hq : q ≠ 0) (P Q : Polynomial ℂ) :
    MeromorphicOn (ratFn q P Q) Set.univ := by
  have hq' : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have hc : Differentiable ℂ (fun s : ℂ => (q : ℂ) ^ (-s)) :=
    fun s => (differentiableAt_id.neg).const_cpow (Or.inl hq')
  have hP : Differentiable ℂ (fun s : ℂ => P.eval ((q : ℂ) ^ (-s))) := (Polynomial.differentiable P).comp hc
  have hQ : Differentiable ℂ (fun s : ℂ => Q.eval ((q : ℂ) ^ (-s))) := (Polynomial.differentiable Q).comp hc
  intro s _
  exact (hP.analyticAt s).meromorphicAt.div (hQ.analyticAt s).meromorphicAt

/-- **Reader A's rank conclusion splits** into an order part from some half-plane and reader A's convergence part. -/
theorem rank_iff_A (L : ℂ → ℂ) (q : ℕ) (hq : q ≠ 0) (r : ℕ) :
    (∃ P Q : Polynomial ℂ, IsRatContinuation L q P Q ∧ meromorphicOrderAt (ratFn q P Q) 1 = ((r : ℕ) : ℤ)) ↔
      ((∃ (c : ℝ) (f : ℂ → ℂ), MeromorphicOn f Set.univ ∧ (∀ s : ℂ, c < s.re → f s = L s) ∧
          meromorphicOrderAt f 1 = ((r : ℕ) : ℤ)) ∧
        ∃ P Q : Polynomial ℂ, IsRatContinuation L q P Q) := by
  constructor
  · rintro ⟨P, Q, hc, ho⟩
    exact ⟨⟨3 / 2, ratFn q P Q, meromorphicOn_ratFn q hq P Q, fun s hs => ((hc.2 s hs).2).symm, ho⟩, P, Q, hc⟩
  · rintro ⟨⟨c, f, hf, hfE, ho⟩, P, Q, hc⟩
    refine ⟨P, Q, hc, ?_⟩
    have hEq : Set.EqOn (ratFn q P Q) f {s : ℂ | max c (3 / 2) < s.re} := by
      intro s hs
      have hs' : max c (3 / 2) < s.re := hs
      rw [hfE s (lt_of_le_of_lt (le_max_left _ _) hs'), (hc.2 s (lt_of_le_of_lt (le_max_right _ _) hs')).2]
    have hev := FFBSDHalf.eventuallyEq_of_eqOn_open (meromorphicOn_ratFn q hq P Q) hf
      (FFBSDHalf.halfPlane_open _) (FFBSDHalf.halfPlane_nonempty _) hEq 1
    rw [meromorphicOrderAt_congr hev, ho]

/-- Reader A's `q = #𝔽_q` is not `0`. -/
theorem card_ne_zero (Fq : Type*) [Field Fq] [Finite Fq] : Nat.card Fq ≠ 0 :=
  Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩

end FFBSDRankSplitA
