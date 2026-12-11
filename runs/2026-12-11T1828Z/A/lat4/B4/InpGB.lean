import B4.InpGA

/-!
# Writer W4, part B: the run of `R3` on reader B's Corollary 1.4 word, and its length (run 2026-12-11T1828Z)

The pieces are writer IB's run lemmas for `R` (`decode_run`, `nat_run`, `rat_run`, `unary_run`, `rows_run`,
`fin_run`), transferred to `R3` by `R_to_R3`, and the one new step `nb nK → ri rd`.
-/

noncomputable section

namespace B4
namespace InpG

open Machine4 Machine4.Spec Machine4.InpB

theorem encGap_eq1 (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    ReaderLat4B.encGap [n] [d0] B = ReaderLat4B.encNatS n ++ (ReaderLat4B.encRat d0 ++ matIn B) := by
  have hm : (List.finRange n).flatMap (fun i => (List.finRange n).flatMap (fun j => ReaderLat4B.encRat (B i j))) =
      (List.ofFn fun i => List.ofFn fun j => B i j).flatMap (fun r => r.flatMap ReaderLat4B.encRat) := by
    rw [List.ofFn_eq_map, List.flatMap_map]
    refine congrArg (fun f => List.flatMap f (List.finRange n)) ?_
    funext i
    rw [List.ofFn_eq_map, List.flatMap_map]
  unfold matIn rowsQ
  rw [← hm]
  simp [ReaderLat4B.encGap]

/-- What `R3` writes: Anthropic's string of `(B, d0)`. -/
def outG {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) : List Bool :=
  true :: (rowsOut 0 (rowsQ B) ++ [false]) ++ InXd.ratC d0

theorem R3_run (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (bEnc (ReaderLat4B.encGap [n] [d0] B)))
    (h0 : ∀ j ∈ [Stk.W, .O, .Hn, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .out], S j = []) :
    ∃ t ≤ cc * (bEnc (ReaderLat4B.encGap [n] [d0] B)).length ^ 2, ∃ S',
      R3.Runs (.run .dA S) (.done S') t ∧ S' .out = bs (outG B d0) := by
  set w := ReaderLat4B.encGap [n] [d0] B with hw
  have hwe := encGap_eq1 n B d0
  rw [← hw] at hwe
  -- 1. decoding
  obtain ⟨S1, h1, a1, -, a3⟩ := decode_run w S hS (h0 _ (by simp))
  -- 2. `n`
  obtain ⟨S2, h2, b1, -, b3, b4⟩ := nat_run .nN n S1 ((ReaderLat4B.encRat d0 ++ matIn B).map sOf)
    (by rw [a1, hwe, List.map_append])
  have hA : R3.Runs (.run .dA S) (.run (.nb .nK) S2) (4 * w.length + 2 + ((ReaderLat4B.encNat n).length + 2)) :=
    R_to_R3 _ _ _ _ (h1.trans h2) (Or.inr ⟨_, _, rfl, by decide⟩)
  have z2 : ∀ j ∈ [Stk.O, .F, .G, .Dn, .Dd, .NB2, .U, .U2, .T, .CI, .CJ, .out], S2 j = [] := by
    intro j hj
    rw [b4 j (nmem_of hj (by decide)), a3 j (nmem_of hj (by decide))]
    exact h0 j (mem_of_sub hj (by decide))
  have nb2 : S2 .NB = bs n.bits := by
    rw [b3, a3 _ (by simp), h0 .NB (by simp), flatMap_nbP]; simp
  -- 3. the jump
  have hJ : R3.Runs (.run (.nb .nK) S2) (.run (.ri .rd) S2) 1 :=
    step_nord (M := R3) (q := .nb .nK) (q' := .ri .rd) (L := []) rfl (by simp [R3, δ3])
  -- 4. `d0`
  obtain ⟨t5, ht5, S5, h5, f1, f2, f3, f4⟩ := rat_run .rd d0 S2 ((matIn B).map sOf)
    (by rw [b1, List.map_append])
  simp only [tF_rd, tG_rd] at f2 f3 f4
  have y5 : ∀ j ∈ [Stk.O, .F, .G, .NB2, .U, .U2, .T, .CI, .CJ, .out], S5 j = [] := by
    intro j hj
    rw [f4 j (nmem_of hj (by decide))]
    exact z2 j (mem_of_sub hj (by decide))
  have nb5 : S5 .NB = bs n.bits := by rw [f4 _ (by simp), nb2]
  have dn5 : S5 .Dn = bs (ratF d0) := by rw [f2, z2 _ (by simp)]; simp
  have dd5 : S5 .Dd = bs (ratG d0) := by rw [f3, z2 _ (by simp)]; simp
  -- 5. `n` in unary
  obtain ⟨t6, ht6, S6, h6, g1, g2, g3, g4⟩ := unary_run n S5 nb5 (y5 _ (by simp)) (y5 _ (by simp))
    (y5 _ (by simp))
  -- 6. the matrix
  obtain ⟨t7, ht7, S7, h7, i1, i2⟩ := rows_run n (rowsQ B) 0 S6 (rowsQ_mem B)
    (by rw [g4 _ (by simp), f1]; rfl) g1 g2
    (by rw [g4 _ (by simp), y5 _ (by simp)]; simp [Nat.zero_bits])
    (by rw [g4 _ (by simp), y5 _ (by simp)]) (by rw [g4 _ (by simp), y5 _ (by simp)])
    (by rw [g4 _ (by simp), y5 _ (by simp)]) (by rw [g4 _ (by simp), y5 _ (by simp)])
  -- 7. the output
  obtain ⟨S8, h8, j1⟩ := fin_run (true :: (rowsOut 0 (rowsQ B) ++ [false])) d0 S7
    (by rw [i2 _ (by simp), g4 _ (by simp), dn5]) (by rw [i2 _ (by simp), g4 _ (by simp), dd5])
    (by rw [i1, g3, y5 _ (by simp)]; simp)
    (by rw [i2 _ (by simp), g4 _ (by simp), y5 _ (by simp)])
  have hB := R_to_R3 _ (.ri .rd) S2 (.done S8) (h5.trans (h6.trans (h7.trans h8))) (Or.inl (by decide))
  refine ⟨_, ?_, S8, hA.trans (hJ.trans hB), j1⟩
  -- the time bound
  have eM : ((rowsQ B).flatMap (fun r => r.flatMap ReaderLat4B.encRat)).length = (matIn B).length := rfl
  rw [eM, rowsQ_length] at ht7
  have hN : (bEnc w).length = 3 * w.length := bEnc_length w
  have hwl : w.length = (ReaderLat4B.encNat n).length + 1 + (ReaderLat4B.encRat d0).length + (matIn B).length := by
    rw [hwe]; simp [ReaderLat4B.encNatS]; ring
  rw [hN]
  set L := w.length
  set Lm := (matIn B).length
  have hd1 := ratC_le d0
  have hR := rowsOut_len n (rowsQ B) 0 (fun r hr => (rowsQ_mem B r hr).1)
  rw [eM, rowsQ_length] at hR
  have hge := mat_ge n (rowsQ B) (fun r hr => (rowsQ_mem B r hr).1)
  rw [eM, rowsQ_length] at hge
  have hbn : n.bits.length * (3 * n + 5) ≤ n * (3 * n + 5) := Nat.mul_le_mul_right _ (InXd.bits_length_le n)
  have e6 : n * (3 * n + 5) = 3 * (n * n) + 5 * n := by ring
  have e7 : n * (n * (4 * n + 12) + 4 * (0 + n) + 2 * n + 10) = 4 * (n * n * n) + 18 * (n * n) + 10 * n := by
    ring
  have eR : n * (4 * (0 + n) + 4 + n * (4 * n + 3)) = 4 * (n * n * n) + 7 * (n * n) + 4 * n := by ring
  have eG : n * (4 * n) = 4 * (n * n) := by ring
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hBL : n * n ≤ L := by omega
  have hnL : n ≤ L := by omega
  have hA3 : n * n * n ≤ L * L := Nat.mul_le_mul hBL hnL
  have hL1 : 1 ≤ L := by have := encRat_pos d0; omega
  have hLL : L ≤ L * L := Nat.le_mul_self L
  have hcc : cc * (3 * L) ^ 2 = 2304 * (L * L) := by simp [cc]; ring
  rw [hcc]
  simp only [List.length_append, List.length_cons, List.length_nil] at ht5 ⊢
  omega

end InpG
end B4
