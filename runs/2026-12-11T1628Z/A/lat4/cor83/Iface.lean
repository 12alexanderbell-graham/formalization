import Cor83.Defs
import PaperDefs.Common.Programs

/-!
# A5 paper 4, Corollary 8.3 for reader A: the two statements the writers prove (stubs, run 2026-12-11T1628Z)

Committed before any writer starts. Each writer copies its statement verbatim into its own module (same name,
namespace `Cor83`) and proves it.

* `sim_out` (writer S): a polynomial-time `TM2` machine computes `runOut M P` when `M` halts on every `encNat n`
  within `P(n)` steps on every path.
* `params_fp_of` (writer D): from `FP` of reader A's strings of the three parameters to `FP` of the numbers
  themselves (with `q` made nonzero where it is `0`), by Anthropic's `Poly` combinators (decoders).
-/

namespace Cor83

open ReaderLat4A

/-- Writer S. -/
theorem sim_out (M : POTM) (P : Polynomial ℕ) (hP : ∀ n : ℕ, haltsWithin M (encNat n) (P.eval n) (initCfg M)) :
    Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
      (runOut M P)) := by
  sorry

/-- Writer D. -/
theorem params_fp_of (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ)
    (hq : QL.FP QL.unary fun n => encNat (q' n))
    (hm : QL.FP QL.unary fun n => encNat (m' n))
    (hb : QL.FP QL.unary fun n => encRat (β2 n)) :
    QL.FP QL.unary fun n => (if q' n = 0 then 1 else q' n, m' n, β2 n) := by
  sorry

end Cor83
