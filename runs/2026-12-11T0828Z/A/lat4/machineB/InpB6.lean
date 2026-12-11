import Machine4.InpB5

/-!
# Writer IB, part 6: the whole run of `R` on reader B's input, and its length (run 2026-12-11T0828Z)
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-- The clock factor. -/
def cc : ℕ := 256

theorem nmem_of {j : Stk} {l l' : List Stk} (hj : j ∈ l) (h : ∀ x ∈ l', x ∉ l) : j ∉ l' :=
  fun h' => h j h' hj

theorem mem_of_sub {j : Stk} {l l' : List Stk} (hj : j ∈ l) (h : ∀ x ∈ l, x ∈ l') : j ∈ l' := h j hj

@[simp] theorem tF_ra : tF .ra = .F := rfl
@[simp] theorem tG_ra : tG .ra = .G := rfl
@[simp] theorem tF_rd : tF .rd = .Dn := rfl
@[simp] theorem tG_rd : tG .rd = .Dd := rfl

theorem R_run (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)))
    (h0 : ∀ j ∈ [Stk.W, .O, .Hn, .Hk, .Hm, .Hp, .Hq, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .out],
      S j = []) :
    ∃ t ≤ cc * (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)).length ^ 2, ∃ S',
      R.Runs (.run .dA S) (.done S') t ∧ S' .out = bs (outB n q k m p a2 B d0) := by
  set w := ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B with hw
  have hwe := encGap_eq n q k m p a2 B d0
  rw [← hw] at hwe
  -- 1. decoding
  obtain ⟨S1, h1, a1, -, a3⟩ := decode_run w S hS (h0 _ (by simp))
  have z1 : ∀ j ∈ [Stk.O, .Hn, .Hk, .Hm, .Hp, .Hq, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .out],
      S1 j = [] := by
    intro j hj
    rw [a3 j (nmem_of hj (by decide))]
    exact h0 j (mem_of_sub hj (by decide))
  -- 2. the header
  obtain ⟨S2, h2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := hdr_parse n k m p q S1
    ((ReaderLat4B.encRat a2 ++ (ReaderLat4B.encRat d0 ++ matIn B)).map sOf)
    (by rw [a1, hwe, List.map_append]) (z1 _ (by simp)) (z1 _ (by simp)) (z1 _ (by simp)) (z1 _ (by simp))
    (z1 _ (by simp)) (z1 _ (by simp))
  have z2 : ∀ j ∈ [Stk.O, .F, .G, .Dn, .Dd, .NB2, .U, .U2, .T, .CI, .CJ, .out], S2 j = [] := by
    intro j hj
    rw [b8 j (nmem_of hj (by decide))]
    exact z1 j (mem_of_sub hj (by decide))
  obtain ⟨S3, h3, c1, c2, c3, c4, c5, c6, c7⟩ := hdr_flush S2
  rw [b3, b4, b5, b6, b7, z2 .O (by simp)] at c1
  rw [b3, b4, b5, b6, b7] at h3
  -- 3. `a2`
  obtain ⟨t4, ht4, S4, h4, d1, d2, d3, d4, d5⟩ := rat_out .ra .aF .aG rfl rfl rfl rfl a2 S3
    ((ReaderLat4B.encRat d0 ++ matIn B).map sOf)
    (by rw [c7 _ (by simp), b1, List.map_append])
    (by rw [tF_ra, c7 _ (by simp)]; exact z2 _ (by simp))
    (by rw [tG_ra, c7 _ (by simp)]; exact z2 _ (by simp))
  simp only [tF_ra, tG_ra] at d2 d3 d5
  -- 4. `d0`
  obtain ⟨t5, ht5, S5, h5, f1, f2, f3, f4⟩ := rat_run .rd d0 S4 ((matIn B).map sOf)
    (by rw [d1, List.map_append])
  simp only [tF_rd, tG_rd] at f2 f3 f4
  have y5 : ∀ j ∈ [Stk.NB2, .U, .U2, .T, .CI, .CJ, .out], S5 j = [] := by
    intro j hj
    rw [f4 j (nmem_of hj (by decide)), d5 j (nmem_of hj (by decide)), c7 j (nmem_of hj (by decide))]
    exact z2 j (mem_of_sub hj (by decide))
  have nb5 : S5 .NB = bs n.bits := by rw [f4 _ (by simp), d5 _ (by simp), c7 _ (by simp), b2]
  have dn5 : S5 .Dn = bs (ratF d0) := by
    rw [f2, d5 _ (by simp), c7 _ (by simp), z2 _ (by simp)]; simp
  have dd5 : S5 .Dd = bs (ratG d0) := by
    rw [f3, d5 _ (by simp), c7 _ (by simp), z2 _ (by simp)]; simp
  have F5 : S5 .F = [] := by rw [f4 _ (by simp), d2]
  have G5 : S5 .G = [] := by rw [f4 _ (by simp), d3]
  -- 5. `n` in unary
  obtain ⟨t6, ht6, S6, h6, g1, g2, g3, g4⟩ := unary_run n S5 nb5 (y5 _ (by simp)) (y5 _ (by simp))
    (y5 _ (by simp))
  -- 6. the matrix
  obtain ⟨t7, ht7, S7, h7, i1, i2⟩ := rows_run n (rowsQ B) 0 S6 (rowsQ_mem B)
    (by rw [g4 _ (by simp), f1]; rfl) g1 g2
    (by rw [g4 _ (by simp), y5 _ (by simp)]; simp [Nat.zero_bits])
    (by rw [g4 _ (by simp), y5 _ (by simp)]) (by rw [g4 _ (by simp), y5 _ (by simp)])
    (by rw [g4 _ (by simp), F5]) (by rw [g4 _ (by simp), G5])
  -- 7. the output
  obtain ⟨S8, h8, j1⟩ := fin_run (hdrB n q k m p ++ ratC a2 ++ true :: (rowsOut 0 (rowsQ B) ++ [false])) d0 S7
    (by rw [i2 _ (by simp), g4 _ (by simp), dn5]) (by rw [i2 _ (by simp), g4 _ (by simp), dd5])
    (by rw [i1, g3, f4 _ (by simp), d4, c1]; simp [hdrB])
    (by rw [i2 _ (by simp), g4 _ (by simp), y5 _ (by simp)])
  refine ⟨_, ?_, S8, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))), j1⟩
  -- the time bound
  have eM : ((rowsQ B).flatMap (fun r => r.flatMap ReaderLat4B.encRat)).length = (matIn B).length := rfl
  rw [eM, rowsQ_length] at ht7
  have hN : (bEnc w).length = 3 * w.length := bEnc_length w
  have hwl : w.length = (ReaderLat4B.encNat n).length + (ReaderLat4B.encNat k).length +
      (ReaderLat4B.encNat m).length + (ReaderLat4B.encNat p).length + (ReaderLat4B.encNat q).length + 5 +
      (ReaderLat4B.encRat a2).length + (ReaderLat4B.encRat d0).length + (matIn B).length := by
    rw [hwe]; simp [ReaderLat4B.encNatS]; ring
  rw [hN]
  set L := w.length
  set Lm := (matIn B).length
  have hn1 := natC_len_le n
  have hq1 := natC_len_le q
  have hk1 := natC_len_le k
  have hm1 := natC_len_le m
  have hp1 := natC_len_le p
  have ha1 := ratC_le a2
  have hd1 := ratC_le d0
  have hR := rowsOut_len n (rowsQ B) 0 (fun r hr => (rowsQ_mem B r hr).1)
  rw [eM, rowsQ_length] at hR
  have hge := mat_ge n (rowsQ B) (fun r hr => (rowsQ_mem B r hr).1)
  rw [eM, rowsQ_length] at hge
  have hbn : n.bits.length * (3 * n + 5) ≤ n * (3 * n + 5) := Nat.mul_le_mul_right _ (bits_length_le n)
  have e6 : n * (3 * n + 5) = 3 * (n * n) + 5 * n := by ring
  have e7 : n * (n * (4 * n + 12) + 4 * (0 + n) + 2 * n + 10) = 4 * (n * n * n) + 18 * (n * n) + 10 * n := by
    ring
  have eR : n * (4 * (0 + n) + 4 + n * (4 * n + 3)) = 4 * (n * n * n) + 7 * (n * n) + 4 * n := by ring
  have eG : n * (4 * n) = 4 * (n * n) := by ring
  have hnn : n ≤ n * n := Nat.le_mul_self n
  have hBL : n * n ≤ L := by omega
  have hnL : n ≤ L := by omega
  have hA : n * n * n ≤ L * L := Nat.mul_le_mul hBL hnL
  have hL1 : 1 ≤ L := by have := encRat_pos d0; omega
  have hLL : L ≤ L * L := Nat.le_mul_self L
  have hcc : cc * (3 * L) ^ 2 = 2304 * (L * L) := by simp [cc]; ring
  rw [hcc]
  simp only [hdrB, List.length_append, List.length_cons, List.length_nil, List.length_map] at h3 ⊢
  omega

end InpB
end Machine4
