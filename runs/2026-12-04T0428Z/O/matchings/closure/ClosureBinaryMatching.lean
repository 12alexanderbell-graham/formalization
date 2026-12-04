import Readings.matchings
import ComparatorChallenges.BinaryMatching

/-!
# Closure (family matchings): deterministic counting readings against
`OAI.BinaryMatching.deterministic_approximate_counting`

Links:
* `ReaderC.reading_count_deterministic`: gap proved, the reading is false (`gap_C_count`). Its input encoding
  `encI` is a universally quantified parameter; with `encI` constant the machine sees the same input for `n = 0`
  (count `1`) and `n = 1` (count `0`), and a `FinTM2` run is deterministic (`outputs_unique`), so with an
  injective output encoding the same `A` would satisfy `1 ≤ A ≤ 0`.
* `ReaderA.reading_count_table`, `ReaderA.reading_count_compact`, `ReaderB.reading_det_count_table`,
  `ReaderB.reading_det_count_compact`: open. At the level of the claim they match the frozen statement (one
  uniform deterministic machine with all alphabets finite, `count / 512^n ≤ A ≤ count` (frozen:
  `count ≤ 2^(9n) A`, `A ≤ count`), `A = 0 ↔ count = 0`, time and output length polynomial in the input
  length). The frozen input is the compact one (binary `n`, records in any order, zero multiplicities allowed),
  so the readers' compact forms are instances and the table forms are weaker claims (`n` at most the input
  length). Named bridges:
  - (B1, count) `ReaderA.pairCount n k = OAI.BinaryMatching.count G` (same for `ReaderB.Ncount`) for the
    frozen `Input` `G` whose records are the pairs `i < j` with `k s(i, j)` (any order): pairings as `Sym2`
    edge sets versus perfect matchings of the frozen complete graph on increasing pairs.
  - (B2, encodings) polynomial-time translators from the readers' input words to the frozen `encodeInput`
    (self-delimiting binary of reader A, `Sym` words of reader B, the table to records conversion) and from
    `Nat.bits` on the frozen output stack to the readers' `encNat` / `encN`, composed with
    `TM2Compose.Poly'.compPoly`.
Findings on the frozen statement: `encodeNat` is self-delimiting and `encodeInput` injective (the proofs `valid`,
`unique` are irrelevant); `Nat.bits` output is injective; `2^(9n) = 512^n`; `A = 0 ↔ count = 0` already follows
from the two bounds; no junk, no vacuity.
-/

namespace ClosureMatchingsBM

theorem iter_none {σ : Type} (f : σ → Option σ) (d : ℕ) : (flip bind f)^[d] none = none := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply]; exact ih

/-- A `FinTM2` run has at most one halting output. -/
theorem outputs_unique (tm : Turing.FinTM2) (l : List (tm.Γ tm.k₀)) (o1 o2 : List (tm.Γ tm.k₁))
    (t1 t2 : ℕ) (h1 : Turing.TM2OutputsInTime tm l (some o1) t1)
    (h2 : Turing.TM2OutputsInTime tm l (some o2) t2) : o1 = o2 := by
  have aux : ∀ (o o' : List (tm.Γ tm.k₁)) (s s' : ℕ),
      (flip bind tm.step)^[s] (some (Turing.initList tm l)) = some (Turing.haltList tm o) →
      (flip bind tm.step)^[s'] (some (Turing.initList tm l)) = some (Turing.haltList tm o') →
      s ≤ s' → o = o' := by
    intro o o' s s' hs hs' hle
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [add_comm, Function.iterate_add_apply, hs] at hs'
    cases d with
    | zero =>
      have hc := congrArg (fun c => c.stk tm.k₁) (Option.some.inj hs')
      simpa [Turing.haltList] using hc
    | succ d =>
      rw [Function.iterate_succ_apply] at hs'
      have hn : flip bind tm.step (some (Turing.haltList tm o)) = none := rfl
      rw [hn, iter_none] at hs'
      exact absurd hs' (by simp)
  rcases le_total h1.steps h2.steps with h | h
  · exact aux _ _ _ _ h1.evals_in_steps h2.evals_in_steps h
  · exact (aux _ _ _ _ h2.evals_in_steps h1.evals_in_steps h).symm

theorem NTab_zero (k : Sym2 (Fin 0) → ℕ) : 1 ≤ ReaderC.NTab 0 k := by
  classical
  unfold ReaderC.NTab
  have hmem : (∅ : Finset (Sym2 (Fin 0))) ∈ ReaderC.PairsOn 0 Finset.univ := by
    unfold ReaderC.PairsOn
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp, fun v => v.elim0⟩
  have := Finset.single_le_sum (f := fun M => ∏ e ∈ M, k e) (fun _ _ => Nat.zero_le _) hmem
  simpa using this

theorem NTab_one (k : Sym2 (Fin 1) → ℕ) : ReaderC.NTab 1 k = 0 := by
  classical
  unfold ReaderC.NTab
  apply Finset.sum_eq_zero
  intro M hM
  exfalso
  unfold ReaderC.PairsOn at hM
  rw [Finset.mem_filter] at hM
  obtain ⟨e, ⟨he, -⟩, -⟩ := hM.2.2 0 (Finset.mem_univ _)
  apply (hM.2.1 e he).1
  induction e using Sym2.ind with
  | h a b => rw [Sym2.mk_isDiag_iff]; exact Subsingleton.elim a b

theorem gap_C_count : ¬ (type_of% @ReaderC.reading_count_deterministic) := by
  intro h
  obtain ⟨A, p, hA⟩ := h (fun _ _ => []) (fun a => List.replicate a true)
  obtain ⟨a0, h0, -, -, -, r0⟩ := hA 0 (fun _ => 0)
  obtain ⟨a1, -, h1, -, -, r1⟩ := hA 1 (fun _ => 0)
  obtain ⟨r0⟩ := r0
  obtain ⟨r1⟩ := r1
  have heq := outputs_unique A.tm _ _ _ _ _ r0 r1
  have hlen := congrArg List.length heq
  simp only [List.length_map, List.length_replicate] at hlen
  have hz0 := NTab_zero (fun _ => 0)
  have hz1 := NTab_one (fun _ => 0)
  rw [hz1] at h1
  simp only [pow_zero, div_one] at h0
  have : (1 : ℝ) ≤ a0 := le_trans (by exact_mod_cast hz0) h0
  rw [hlen] at this
  push_cast at h1
  linarith

end ClosureMatchingsBM

#print axioms ClosureMatchingsBM.gap_C_count
