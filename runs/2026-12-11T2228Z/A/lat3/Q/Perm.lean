import QA.Iface

/-! # Elementary gates of reader A as permutations of basis strings (writer W2, run 2026-12-11T2228Z)

On qubits that are distinct qubits of the register, reader A's NOT, CNOT and Toffoli act on a state by permuting
basis strings (`applyMat` of a permutation matrix of an involution). Statements fixed by the orchestrator; do not change
them. -/

open Matrix QL QL.Common ReaderLat3A

noncomputable section

namespace QA

variable {O : Option Circuit} {m : ℕ}

theorem xop_apply (q : ℕ) (hq : q < m) (ψ : QState m) :
    runOps O m [xop q] ψ = fun x => ψ (flipAt x q) := by
  sorry

theorem cnot_apply (c t : ℕ) (hc : c < m) (ht : t < m) (hne : c ≠ t) (ψ : QState m) :
    runOps O m [cnot c t] ψ = fun x => ψ (if getBit x c then flipAt x t else x) := by
  sorry

theorem tof_apply (c₁ c₂ t : ℕ) (h₁ : c₁ < m) (h₂ : c₂ < m) (ht : t < m) (h12 : c₁ ≠ c₂) (h1t : c₁ ≠ t)
    (h2t : c₂ ≠ t) (ψ : QState m) :
    runOps O m [tof c₁ c₂ t] ψ = fun x => ψ (if getBit x c₁ && getBit x c₂ then flipAt x t else x) := by
  sorry

theorem swapOps_apply (i j : ℕ) (hi : i < m) (hj : j < m) (hne : i ≠ j) (ψ : QState m) :
    runOps O m (swapOps i j) ψ = fun x => ψ (swapBits x i j) := by
  sorry

theorem fredkin_apply (c i j : ℕ) (hc : c < m) (hi : i < m) (hj : j < m) (hci : c ≠ i) (hcj : c ≠ j)
    (hij : i ≠ j) (ψ : QState m) :
    runOps O m (fredkin c i j) ψ = fun x => ψ (if getBit x c then swapBits x i j else x) := by
  sorry

end QA

end
