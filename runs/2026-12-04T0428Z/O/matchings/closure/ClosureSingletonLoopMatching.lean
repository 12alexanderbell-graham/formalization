import Readings.matchings
import ComparatorChallenges.SingletonLoopMatching

/-!
# Closure (family matchings): singleton-loop readings against `OAI.LoopMatching.fullEndpoint`

Links:
* `ReaderC.reading_loops`: gap proved, the reading is false (`gap_C_loops`): its input encoding is a universally
  quantified parameter; with a constant input encoding the deterministic machine (`outputs_unique`) gives the same
  rational for `n = 0` (`N_loop = 1`) and for `n = 1` without loops (`N_loop = 0`).
* `ReaderA.reading_loops_table`, `ReaderA.reading_loops_compact`, `ReaderB.reading_loops_table`,
  `ReaderB.reading_loops_compact`: open. At the level of the claim they match the frozen `FullEndpoint` (a
  rational `A₁/A₂` with `A₂ > 0`, `A₁ ≤ A₂·N_loop ≤ 2^(18n)·A₁`, zero exactly when `N_loop = 0`, polynomial
  time and output length, all alphabets finite; `n` odd allowed; frozen input compact with records in any order).
  Named bridges:
  - (L1, count) `ReaderA.loopCount n k ℓ = OAI.LoopMatching.count G` (same for `ReaderB.Nloop`): partial
    matchings with loop factors on uncovered vertices, `Sym2` versus increasing pairs.
  - (L2, output) from the frozen pair `(A₁, A₂)` to the readers' reduced fraction (`encRat` / `encQ` take
    `num`, `den` of the rational, so the translator must divide by `gcd A₁ A₂`, a polynomial-time binary
    computation), and the input translators of the counting closure (B2).
Findings on the frozen statement: the output is an unreduced pair, harmless because only `A₁/A₂` matters
and `0 < A₂` is required; `loopVertices` and `weight` have no junk; no vacuity (`n = 0` gives count `1`).
-/

namespace ClosureMatchingsSL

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

theorem NLoop_zero (l : Fin 0 → ℕ) (k : Sym2 (Fin 0) → ℕ) : 1 ≤ ReaderC.NLoop 0 l k := by
  classical
  unfold ReaderC.NLoop
  have hmem : (∅ : Finset (Sym2 (Fin 0))) ∈ ReaderC.PairsOn 0 (Finset.univ \ ∅) := by
    unfold ReaderC.PairsOn
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp, fun v => v.elim0⟩
  have hin := Finset.single_le_sum (f := fun M => ∏ e ∈ M, k e) (fun _ _ => Nat.zero_le _) hmem
  have hout := Finset.single_le_sum
    (f := fun L : Finset (Fin 0) => (∏ i ∈ L, l i) *
      (∑ M ∈ ReaderC.PairsOn 0 (Finset.univ \ L), ∏ e ∈ M, k e))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (∅ : Finset (Fin 0)))
  simp only [Finset.prod_empty, one_mul] at hin hout
  exact le_trans hin hout

theorem NLoop_one (k : Sym2 (Fin 1) → ℕ) : ReaderC.NLoop 1 (fun _ => 0) k = 0 := by
  classical
  unfold ReaderC.NLoop
  apply Finset.sum_eq_zero
  intro L _
  by_cases h0 : (0 : Fin 1) ∈ L
  · rw [Finset.prod_eq_zero h0 rfl, zero_mul]
  · rw [Finset.sum_eq_zero, mul_zero]
    intro M hM
    exfalso
    unfold ReaderC.PairsOn at hM
    rw [Finset.mem_filter] at hM
    obtain ⟨e, ⟨he, -⟩, -⟩ := hM.2.2 0 (by simpa using h0)
    apply (hM.2.1 e he).1
    induction e using Sym2.ind with
    | h a b => rw [Sym2.mk_isDiag_iff]; exact Subsingleton.elim a b

theorem gap_C_loops : ¬ (type_of% @ReaderC.reading_loops) := by
  intro h
  obtain ⟨A, p, hA⟩ := h (fun _ _ _ => []) (fun q => List.replicate (Encodable.encode q) true)
  obtain ⟨a0, h0, -, -, -, -, r0⟩ := hA 0 (fun _ => 0) (fun _ => 0)
  obtain ⟨a1, -, h1, -, -, -, r1⟩ := hA 1 (fun _ => 0) (fun _ => 0)
  obtain ⟨r0⟩ := r0
  obtain ⟨r1⟩ := r1
  have heq := outputs_unique A.tm _ _ _ _ _ r0 r1
  have hlen := congrArg List.length heq
  simp only [List.length_map, List.length_replicate] at hlen
  have ha : a0 = a1 := Encodable.encode_injective hlen
  have hz0 := NLoop_zero (fun _ => 0) (fun _ => 0)
  have hz1 := NLoop_one (fun _ => 0)
  rw [hz1] at h1
  simp only [mul_zero, pow_zero, div_one] at h0
  have : (1 : ℚ) ≤ a0 := le_trans (by exact_mod_cast hz0) h0
  rw [ha] at this
  push_cast at h1
  linarith

end ClosureMatchingsSL

#print axioms ClosureMatchingsSL.gap_C_loops
