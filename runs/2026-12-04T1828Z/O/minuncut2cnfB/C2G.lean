import Closure.MinUncut2CNFConv
import Closure.MinUncutB2AIface

/-!
# O155 reader B, `reading_minuncut_2cnf_approx`: the bare graph-to-2CNF converter `MinUncutB2A.conv2G`
(run 2026-12-04T1828Z)

The SAME machine as run 1628Z's `MinUncut2CNF.conv2` (`runs/2026-12-04T1628Z/O/minuncutB/C2Machine.lean`; halting
within `263 (|w| + 1)²` steps on every word, `C2Halt.lean`). After the last row its `ck` phase copies the rest of the
input verbatim, so on `encGraph G ++ r` it writes `encCNF2 (cnfOf G) ++ r` for EVERY `r` (`run_rest`, run 1628Z's
`run_valid` with `encNat k` generalized); with `r = []` the bare graph word gives the bare 2CNF word.
-/

open StackMachine

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace MinUncut2CNF

/-- **The converter on a graph word followed by ANY rest** (copied verbatim by the `ck` phase). Run 1628Z's
`run_valid` with `r` replaced by an arbitrary `r`; the proof is unchanged. -/
theorem run_rest (G : ReaderB.Graph) (r : List Bool) : ∃ t, Runs spec (init (ReaderB.encGraph G ++ r))
    (.done (Function.update (fun _ => []) 11 (ReaderB.encCNF2 (cnfOf G) ++ r))) t := by
  have e0 : ∀ w, init w = .run .h ![w, [], [], rep 0, [], [], [], [], [], [], [], []] := by
    intro w; simp only [init]; congr 1; funext k; fin_cases k <;> rfl
  rw [e0]
  have hw : ReaderB.encGraph G ++ r = (G.n.bits.flatMap fun b => [b, b]) ++ true :: false ::
      ((List.range' 0 G.n).flatMap (rowTok G) ++ r) := by
    simp [ReaderB.encGraph, encNat_eq, table_eq]
  rw [hw, out_eq]
  obtain ⟨f1, hf1, h1⟩ := header_run [] [] [] [] [] [] [] G.n.bits
    ((List.range' 0 G.n).flatMap (rowTok G) ++ r) [] [] 0
  have h2 := rv_run ((List.range' 0 G.n).flatMap (rowTok G) ++ r) (G.n.bits.reverse ++ [])
    [] (rep f1) [] [] [] [] [] [] (G.n.bits.reverse ++ []) []
  simp only [List.append_nil, List.reverse_reverse] at h1 h2
  by_cases hm : G.n = 0
  · have hb : G.n.bits = [] := by rw [hm]; rfl
    have hr : List.range' 0 G.n = [] := by simp [hm]
    rw [hb] at h1 h2 ⊢
    rw [hr] at h1 h2 ⊢
    simp only [List.flatMap_nil, List.nil_append, List.reverse_nil] at h1 h2 ⊢
    have h3 : Reach (.run .z0 ![r, [], [], rep f1, [], [], [], [], [], [], [], []])
        (.run .ck ![r, [], [], rep f1, [], [], [], [], [], [], [], []]) := by cq
    have h4 := ck_run [] [] (rep f1) [] [] [] [] [] [] [] (r) []
    have h5 := drain_all ![[], [], [], rep f1, [], [], [], [], [], [], (r).reverse ++ [], []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans (h3.trans (h4.trans h5)))
    exact ⟨t, by simpa using ht⟩
  · have hpos : 0 < G.n := by omega
    obtain ⟨c, cs, hc⟩ : ∃ c cs, G.n.bits = c :: cs := by
      rcases h : G.n.bits with _ | ⟨c, cs⟩
      · have := Nat.size_pos.2 hpos; rw [← Nat.size_eq_bits_len, h] at this; simp at this
      · exact ⟨c, cs, rfl⟩
    have hB : (G.n.bits.reverse).length = G.n.bits.length := by simp
    have h3 : Reach (.run .z0 ![(List.range' 0 G.n).flatMap (rowTok G) ++ r, G.n.bits.reverse, [],
        rep f1, [], [], [], G.n.bits, [], [], [], []])
        (.run (.jF true) ![(List.range' 0 G.n).flatMap (rowTok G) ++ r, G.n.bits.reverse, [],
        rep f1, (0 : ℕ).bits, (0 : ℕ).bits, [], G.n.bits, [], [], [], []]) := by
      rw [hc]; cq
    obtain ⟨f2, I, J, h4⟩ := rows_run G G.n.bits.reverse hB (r) G.n 0 f1 [] (by omega) hpos
      (by simp at hf1 ⊢; omega)
    have h5 := ck_run G.n.bits.reverse [] (rep f2) I J [] G.n.bits [] [] [] (r)
      (((List.range' 0 G.n).flatMap (rowOut G)).reverse ++ [])
    have h6 := drain_all ![[], G.n.bits.reverse, [], rep f2, I, J, [], G.n.bits, [], [],
      (r).reverse ++ (((List.range' 0 G.n).flatMap (rowOut G)).reverse ++ []), []] rfl
    obtain ⟨t, ht⟩ := h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
    exact ⟨t, by simpa using ht⟩

end MinUncut2CNF

namespace MinUncutB2A

/-- **The bare converter**: reader B's graph word to the word of its two-clauses-per-edge formula (run 1628Z's
machine, polynomial on every word). -/
noncomputable def conv2G : Conv2G where
  F := MinUncut2CNF.outF
  spec G := by
    have h := (MinUncut2CNF.run_rest G []).choose_spec
    simp only [List.append_nil] at h
    exact MinUncut2CNF.outF_eq _ _ _ h
  comp := MinUncut2CNF.computable
  fin := MinUncut2CNF.computable_finite

end MinUncutB2A

#print axioms MinUncut2CNF.run_rest
#print axioms MinUncutB2A.conv2G
