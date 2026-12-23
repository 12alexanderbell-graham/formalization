import Closure.LpDim
import Closure.LpDimBallReaders

/-!
# O70: reader A's `D = 1` limit closed from the frozen statement and Ball's theorem (run 2026-12-23T1027Z)

Reader A's `readingLimitOne` asserts that `d_p(n,1)` exists (and is positive) for EVERY `n ≥ 2` and that
`log d_p(n,1) / log n → 2`. The frozen `source_main` gives the limit and an admissible `d` at `D = 1` for `n ≥ 9`
only (run 2026-12-02T0028Z: "not closable from the frozen statement"). Existence for `2 ≤ n ≤ 8` now comes from
Ball's theorem (`TargetO.LpDimBall.readerA_admissible`, Mathlib only); positivity from the frozen lower bound
(`TargetO.LpDim.not_good_zero`); the limit from the frozen statement at `D = 1`.
-/

open Filter Topology
open OAI.SubpolynomialLp

namespace TargetO.LpDimOne
open TargetO.LpDim

theorem good_one {p : ℝ} (hp : 1 < p) {n : ℕ} (hn : 2 ≤ n) : Good p n 1 (dim p n 1) := by
  have hne : Good p n 1 (n * n + 1) :=
    (admA_iff p hp n 1 _).1 (TargetO.LpDimBall.readerA_admissible hp hn le_rfl)
  exact Nat.sInf_mem (s := {d' : ℕ | GoodDimension.{0} p n 1 d'}) ⟨_, hne⟩

theorem closure_A_limitOne (hF : Frozen) : type_of% @ReaderA.readingLimitOne := by
  intro p hp hp2
  refine ⟨fun n => dim p n 1, fun n hn => ⟨⟨(admA_iff p hp n 1 _).2 (good_one hp hn),
      fun d hd => dim_le ((admA_iff p hp n 1 d).1 hd)⟩, ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos (dim p n 1) with h0 | h0
    · exact absurd (h0 ▸ good_one hp hn) (not_good_zero hF hp hp2 hn le_rfl)
    · exact h0
  · have := (hF p hp hp2).2.2 1 le_rfl
    rwa [if_neg (lt_irrefl 1)] at this

end TargetO.LpDimOne

#print axioms TargetO.LpDimOne.closure_A_limitOne
