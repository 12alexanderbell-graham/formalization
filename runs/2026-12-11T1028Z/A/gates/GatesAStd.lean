import Closure.GatesA
import QL.Quantum.GateSets.Words.Machine
import QL.Data.Real.Closure

/-! # Reader A's gate set is `Standard` (A5 closure gap G6, run 2026-12-11T1028Z)

`GatesA.readerAGates` (H, X, CNOT, Toffoli, T, T†, with reader A's matrices) satisfies Anthropic's `GateSet.Standard`:
`basic` and `inverse` from `Closure.GatesA`, `universal` from Anthropic's kernel-checked `QL.GateSet.universalOn_of_has`
(H, T, CNOT), `computed` from `QL.GateSet.computed_of_polyC` with each entry `PolyC` (the entries are 0, ±1, ±1/√2 and
(1 ± i)/√2; the argument is Anthropic's for its own machine set, whose lemma is private to its module). This module
imports Anthropic's proof modules, so the replay builds it. -/

open QL Matrix

namespace GatesA

open scoped PolyR in
theorem polyC_gate (γ : Crypto.Gate) (x y) (Γ : Ctx) : PolyC Γ fun _ => γ.mat x y := by
  have root : PolyC Γ fun _ => (√2 : ℂ)⁻¹ := by
    simpa using PolyC.ofReal (x := fun _ => (√2)⁻¹) (PolyP.val (by poly))
  have omega : PolyC Γ fun _ => ⟨√2 / 2, √2 / 2⟩ := .of_re_im (PolyP.val (by poly)) (PolyP.val (by poly))
  cases γ <;> simp only [Crypto.Gate.mat, Crypto.classicalU, of_apply] <;> split_ifs <;> poly

theorem polyC_entry (g : Fin readerAGates.card) (x y) (Γ : Ctx) : PolyC Γ fun _ => readerAGates.mat g x y := by
  show PolyC Γ fun _ => (if (toCrypto (idx.symm g)).2 then ((toCrypto (idx.symm g)).1.mat)ᴴ
    else (toCrypto (idx.symm g)).1.mat) x y
  split
  · exact (polyC_gate _ y x Γ).conj
  · exact polyC_gate _ x y Γ

theorem readerAGates_standard : readerAGates.Standard where
  basic := basic
  inverse := inverse
  universal := ⟨2, le_rfl, GateSet.universalOn_of_has has_htc 2⟩
  computed := GateSet.computed_of_polyC polyC_entry

end GatesA

#print axioms GatesA.readerAGates_standard
