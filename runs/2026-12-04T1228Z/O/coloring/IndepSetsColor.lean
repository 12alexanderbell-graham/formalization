import Closure.IndepSetsNP
import Closure.ColorA

/-!
# O105 reader A's colouring reading closed (binding form, against OpenAI's library)

`ColorA.coloring_of_distinguish` derives reader A's `reading_abstract_coloring_np_hard` from reader A's
`reading_abstract_distinguish_np_hard`; the latter is `IndepSetsNP.closure_A_reading_abstract_distinguish_np_hard`
(OpenAI's own Cook–Levin, the frozen `mainTheoremReal`, run 0228Z's `stripA_proved`; replayed in line O-cooklevin,
external.yml 47313713347). The only `sorry` below is the frozen `mainTheoremReal`'s, replaced by OpenAI's proof in
the replay.
-/

namespace IndepSetsColor

/-- **Closure of reader A's `reading_abstract_coloring_np_hard`, no named bridge.** -/
theorem closure_A_reading_abstract_coloring_np_hard :
    type_of% @ReaderA.reading_abstract_coloring_np_hard :=
  ColorA.coloring_of_distinguish IndepSetsNP.closure_A_reading_abstract_distinguish_np_hard

end IndepSetsColor

#print axioms IndepSetsColor.closure_A_reading_abstract_coloring_np_hard
