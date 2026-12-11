import QA.Iface

/-! # Reader A's given circuit and its frozen image: the same unitary (writer W4, run 2026-12-11T2228Z)

`unitaryOf D` (reader A: the gates of `D` in order, measurements skipped) is the frozen `circuitOperator` of the gates
of `toFrozen D`, bit `i` of an index being qubit `i`; and a well-formed `D` (input qubits used only as controls)
never changes its input qubits. Statements fixed by the orchestrator; do not change them. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

theorem unitary_eq (D : Circuit) (hreg : D.nIn + D.nOut ≤ D.nQubits) (x y : Fin D.nQubits → Bool) :
    unitaryOf D x y = circuitOperator (toFrozen D).gates (toBV (toFrozen_width D hreg) x) (toBV (toFrozen_width D hreg) y) := by
  sorry

theorem unitary_input (D : Circuit) (hD : WellFormed D) (x y : Fin D.nQubits → Bool)
    (hxy : unitaryOf D x y ≠ 0) (i : Fin D.nQubits) (hi : i.val < D.nIn) : x i = y i := by
  sorry

end QA

end
