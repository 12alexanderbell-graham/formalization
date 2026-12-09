import Closure.MU2AGlue
import Closure.VCHBGlue
import Closure.UGamesBridgeCLA

/-!
# O155 reader A's `reading_minuncut_2cnf` from the frozen Min-UnCut reduction (run 2026-12-09T0028Z)

`MU2A.inP_of_approx` (`Glue.lean`) puts OpenAI's frozen binary 3SAT in reader A's P under a `C`-approximation for
Min-2CNF-Deletion. First conjunct: reader A's own 3SAT is then in reader A's P (`VCHB.inP_threeSAT`, run
2026-12-05T0228Z: total gate onto reader A's formula words, `UGA.inA`). Second conjunct: Cook–Levin in reader A's
model (`UGamesBridgeCLA.bridgeA_cookLevin`).
-/

open OAI OAI.MinUncut

namespace MU2A

/-- **Reader A's `reading_minuncut_2cnf`**, from the frozen Min-UnCut reduction and Cook–Levin in reader A's model. -/
theorem closure_A_minuncut_2cnf (hmain : Nonempty Reduction) : type_of% @ReaderA.reading_minuncut_2cnf := by
  intro C hC
  obtain ⟨R⟩ := hmain
  exact ⟨fun hA => VCHB.inP_threeSAT (inP_of_approx R hC hA),
    fun hA => UGamesBridgeCLA.bridgeA_cookLevin (inP_of_approx R hC hA)⟩

end MU2A

#print axioms MU2A.closure_A_minuncut_2cnf
