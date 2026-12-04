import Closure.IndepSetsNPB
import Closure.ColorB

/-!
# O105 reader B's colouring reading closed (binding form, against OpenAI's library)

`ColorB.coloringB_of_distinguish` derives reader B's `reading_abstract_coloring` from reader B's
`reading_abstract_distinguish`; the latter is `IndepSetsNPB.closure_B_reading_abstract_distinguish` (OpenAI's own
Cook–Levin, `PairCodeBin.lsbF`, the frozen `mainTheoremReal`, run 0228Z's `outB_proved`; replayed in line
O-cooklevin-bin, external.yml 47328241373). The only `sorry` below is the frozen `mainTheoremReal`'s, replaced by
OpenAI's proof in the replay.
-/

namespace IndepSetsColorB

/-- **Closure of reader B's `reading_abstract_coloring`, no named bridge.** -/
theorem closure_B_reading_abstract_coloring : type_of% @ReaderB.reading_abstract_coloring :=
  ColorB.coloringB_of_distinguish IndepSetsNPB.closure_B_reading_abstract_distinguish

end IndepSetsColorB

#print axioms IndepSetsColorB.closure_B_reading_abstract_coloring
