import Machine4.InpB3

/-!
# Writer IB, part 4: the matrix (row by row) and the output (run 2026-12-11T0828Z)
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-- The entries `es` of a row, from column `j`, as Anthropic writes them. -/
def entsOut : ℕ → List ℚ → List Bool
  | _, [] => []
  | j, e :: es => true :: true :: (natC j.bits ++ ratC e) ++ entsOut (j + 1) es

/-- The rows from row `i`, as Anthropic writes them. -/
def rowsOut : ℕ → List (List ℚ) → List Bool
  | _, [] => []
  | i, r :: rows => true :: true :: (natC i.bits ++ entsOut 0 r ++ [false]) ++ rowsOut (i + 1) rows

theorem natC_len_le (v : ℕ) : (natC v.bits).length ≤ 4 * (ReaderLat4B.encNat v).length + 1 := by
  have h1 := natC_length v.bits
  have h2 : v.bits.length ≤ (ReaderLat4B.encNat v).length := by
    rw [encNat_length]; split_ifs with h
    · subst h; simp [Nat.zero_bits]
    · exact le_rfl
  omega

theorem encNat_pos (v : ℕ) : 1 ≤ (ReaderLat4B.encNat v).length := by
  rw [encNat_length]; split_ifs with h
  · exact le_rfl
  · have : v.bits ≠ [] := by
      obtain ⟨l, hl⟩ := bits_snoc v h; rw [hl]; simp
    exact List.length_pos_iff.2 this

theorem ratC_le (x : ℚ) : (ratC x).length ≤ 4 * (ReaderLat4B.encRat x).length := by
  have h1 := natC_len_le x.num.natAbs
  have h2 := natC_len_le x.den
  rw [ratC_FG, encRat_length]
  simp only [ratF, ratG, List.length_append, List.length_cons]
  by_cases hs : x.num < 0
  · simp [hs, bitC]; omega
  · simp [hs, bitC]; omega

theorem encRat_pos (x : ℚ) : 4 ≤ (ReaderLat4B.encRat x).length := by
  have := encNat_pos x.num.natAbs
  have := encNat_pos x.den
  rw [encRat_length]; split_ifs <;> omega

/-! ## Entries -/

@[simp] theorem tF_re : tF .re = .F := rfl
@[simp] theorem tG_re : tG .re = .G := rfl

theorem ent_loop : ∀ (es : List ℚ) (j0 c : ℕ) (S : Stk → List Sym) (rest : List Sym),
    S .U = rep es.length → S .U2 = rep c → S .CJ = bs j0.bits → S .T = [] → S .F = [] → S .G = [] →
    S .inp = (es.flatMap ReaderLat4B.encRat).map sOf ++ rest →
    ∃ t ≤ es.length * (4 * (j0 + es.length) + 12) + 5 * (es.flatMap ReaderLat4B.encRat).length + 1, ∃ S',
      R.Runs (.run .ent S) (.run .rst S') t ∧ S' .inp = rest ∧ S' .U = [] ∧ S' .U2 = rep (es.length + c) ∧
      S' .CJ = bs (j0 + es.length).bits ∧ S' .T = [] ∧ S' .F = [] ∧ S' .G = [] ∧
      S' .O = (bs (entsOut j0 es ++ [false])).reverse ++ S .O ∧
      Fr [.inp, .U, .U2, .CJ, .T, .F, .G, .O] S S'
  | [], j0, c, S, rest, hU, hU2, hC, hT, hF, hG, hinp => by
    obtain ⟨S1, h1, e1⟩ := se (q := .ent) (S := S) rfl (by simpa using hU) rfl
    refine ⟨1, by simp, S1, h1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simpa using hinp
    · rw [e1]; simpa using hU
    · rw [e1]; simpa using hU2
    · rw [e1]; simpa using hC
    · rw [e1]; simpa using hT
    · rw [e1]; simpa using hF
    · rw [e1]; simpa using hG
    · rw [e1]; simp [entsOut]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1]; simp [Function.update_apply, hk.2.2.2.2.2.2.2]
  | e :: es, j0, c, S, rest, hU, hU2, hC, hT, hF, hG, hinp => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .ent) (S := S) (x := .t) (rest := rep es.length) rfl
      (by rw [hU]; simp [List.replicate_succ]) rfl
    obtain ⟨S2, h2, a1, a2, a3, a4⟩ := wr_run true j0 S1 (by rw [e1]; simpa [cnt] using hC)
      (by rw [e1]; simpa using hT)
    obtain ⟨t3, ht3, S3, h3, b1, b2, b3, b4, b5⟩ := rat_out .re .eF .eG rfl rfl rfl rfl e S2
      ((es.flatMap ReaderLat4B.encRat).map sOf ++ rest)
      (by rw [a4 _ (by simp [cnt]), e1]; simp [hinp])
      (by rw [tF_re, a4 _ (by simp [cnt]), e1]; simpa using hF)
      (by rw [tG_re, a4 _ (by simp [cnt]), e1]; simpa using hG)
    simp only [tF_re, tG_re] at b2 b3 b5
    obtain ⟨t4, ht4, S4, h4, c1, c2, c3⟩ := inc_run' true j0 S3
      (by rw [b5 _ (by simp [cnt])]; exact a1) (by rw [b5 _ (by simp)]; exact a2)
    obtain ⟨t5, ht5, S5, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ := ent_loop es (j0 + 1) (c + 1) S4 rest
      (by rw [c3 _ (by simp [cnt]), b5 _ (by simp), a4 _ (by simp [cnt]), e1]; simp)
      (by rw [c3 _ (by simp [cnt]), b5 _ (by simp), a4 _ (by simp [cnt]), e1]; simp [hU2, List.replicate_succ])
      (by simpa [cnt] using c1) c2
      (by rw [c3 _ (by simp [cnt])]; exact b2) (by rw [c3 _ (by simp [cnt])]; exact b3)
      (by rw [c3 _ (by simp [cnt])]; exact b1)
    refine ⟨_, ?_, S5, (h1.trans (h2.trans (h3.trans (h4.trans f1)))), f2, f3, ?_, ?_, f6, f7, f8, ?_, ?_⟩
    · have hb := bits_length_le j0
      have hr := ratC_le e
      simp only [List.flatMap_cons, List.length_append, List.length_cons] at ht5 ht3 ⊢
      have key : (es.length + 1) * (4 * (j0 + (es.length + 1)) + 12) =
          es.length * (4 * (j0 + 1 + es.length) + 12) + 4 * j0 + 4 * es.length + 16 := by ring
      rw [key]
      omega
    · rw [f4]; simp; ring
    · rw [f5]; simp; ring_nf
    · rw [f9, c3 _ (by simp [cnt]), b4, a3, e1]
      simp [entsOut]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8⟩ := hk
      rw [f10 k (by simp [k1, k2, k3, k4, k5, k6, k7, k8]), c3 k (by simp [cnt, k4, k5]),
        b5 k (by simp [k1, k6, k7, k8]), a4 k (by simp [cnt, k4, k5, k8]), e1]
      simp [Function.update_apply, k2, k3, k8]

/-! ## Rows -/

theorem row_one (n i : ℕ) (r : List ℚ) (hr : r.length = n) (hne : r ≠ []) (S : Stk → List Sym)
    (rest : List Sym) (hinp : S .inp = (r.flatMap ReaderLat4B.encRat).map sOf ++ rest) (hU : S .U = rep n)
    (hU2 : S .U2 = []) (hI : S .CI = bs i.bits) (hJ : S .CJ = []) (hT : S .T = []) (hF : S .F = [])
    (hG : S .G = []) :
    ∃ t ≤ n * (4 * n + 12) + 5 * (r.flatMap ReaderLat4B.encRat).length + 4 * i + 2 * n + 10, ∃ S',
      R.Runs (.run .row S) (.run .row S') t ∧ S' .inp = rest ∧ S' .U = rep n ∧ S' .U2 = [] ∧
      S' .CI = bs (i + 1).bits ∧ S' .CJ = [] ∧ S' .T = [] ∧ S' .F = [] ∧ S' .G = [] ∧
      S' .O = (bs (true :: true :: (natC i.bits ++ entsOut 0 r ++ [false]))).reverse ++ S .O ∧
      Fr [.inp, .U, .U2, .CI, .CJ, .T, .F, .G, .O] S S' := by
  obtain ⟨x, l, hxl⟩ : ∃ x l, (r.flatMap ReaderLat4B.encRat).map sOf ++ rest = x :: l := by
    obtain ⟨e, r', rfl⟩ := List.exists_cons_of_ne_nil hne
    have := encRat_pos e
    obtain ⟨y, l', hy⟩ := List.exists_cons_of_length_pos (l := ReaderLat4B.encRat e) (by omega)
    exact ⟨sOf y, l'.map sOf ++ ((r'.flatMap ReaderLat4B.encRat).map sOf ++ rest), by simp [hy]⟩
  obtain ⟨S1, h1, e1⟩ := sp (q := .row) (S := S) (x := x) (rest := l) rfl (by rw [hinp, hxl]) rfl
  obtain ⟨S2, h2, a1, a2, a3, a4⟩ := wr_run false i S1 (by rw [e1]; simpa [cnt] using hI)
    (by rw [e1]; simpa using hT)
  simp only [cnt] at a1 a4
  obtain ⟨t3, ht3, S3, h3, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := ent_loop r 0 0 S2 rest
    (by rw [a4 _ (by simp [cnt]), e1]; simp [hU, hr])
    (by rw [a4 _ (by simp [cnt]), e1]; simp [hU2])
    (by rw [a4 _ (by simp [cnt]), e1]; simp [hJ])
    a2 (by rw [a4 _ (by simp [cnt]), e1]; simpa using hF) (by rw [a4 _ (by simp [cnt]), e1]; simpa using hG)
    (by rw [a4 _ (by simp [cnt]), e1]; simp [hinp, hxl])
  obtain ⟨S4, h4, e4⟩ := Runs.ex (loop1 (M := R) (q := .rst) (k := .U2) (k2 := .U) rfl (by decide)
    (fun y => [y]) (rep n) (fun y _ => rfl) S3 [] (by rw [b3, hr]; simp))
  obtain ⟨S5, h5, e5⟩ := se (q := .rst) (S := S4) rfl (by rw [e4]; simp) rfl
  obtain ⟨S6, h6, e6⟩ := Runs.ex (loop0 (M := R) (q := .clrJ) (k := .CJ) rfl (bs (0 + r.length).bits)
    (fun _ _ => rfl) S5 [] (by rw [e5, e4]; simp [b4]))
  obtain ⟨S7, h7, e7⟩ := se (q := .clrJ) (S := S6) rfl (by rw [e6]; simp) rfl
  obtain ⟨t8, ht8, S8, h8, c1, c2, c3⟩ := inc_run' false i S7
    (by rw [e7, e6, e5, e4]; simp [cnt]; rw [b9 _ (by simp), a1])
    (by rw [e7, e6, e5, e4]; simp; exact b5)
  refine ⟨_, ?_, S8, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))),
    ?_, ?_, ?_, by simpa [cnt] using c1, ?_, c2, ?_, ?_, ?_, ?_⟩
  · have hbi := bits_length_le i
    have hbn := bits_length_le (0 + r.length)
    simp only [List.length_map, List.length_replicate, hr, Nat.zero_add] at ht3 ht8 hbn ⊢
    omega
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp; exact b1
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp [flatMap_single, b2]
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp
  · rw [c3 _ (by simp [cnt]), e7, e6]; simp
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp; exact b6
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp; exact b7
  · rw [c3 _ (by simp [cnt]), e7, e6, e5, e4]; simp; rw [b8, a3, e1]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := hk
    rw [c3 k (by simp [cnt, k4, k6]), e7, e6, e5, e4]
    simp only [pushAll_nil, Function.update_apply, k2, k3, k5, ite_false]
    rw [b9 k (by simp [k1, k2, k3, k5, k6, k7, k8, k9]), a4 k (by simp [cnt, k4, k6, k9]), e1]
    simp [Function.update_apply, k1, k9]

theorem rows_run (n : ℕ) : ∀ (rows : List (List ℚ)) (i : ℕ) (S : Stk → List Sym),
    (∀ r ∈ rows, r.length = n ∧ r ≠ []) →
    S .inp = (rows.flatMap (fun r => r.flatMap ReaderLat4B.encRat)).map sOf → S .U = rep n → S .U2 = [] →
    S .CI = bs i.bits → S .CJ = [] → S .T = [] → S .F = [] → S .G = [] →
    ∃ t ≤ rows.length * (n * (4 * n + 12) + 4 * (i + rows.length) + 2 * n + 10) +
        5 * (rows.flatMap (fun r => r.flatMap ReaderLat4B.encRat)).length + 1, ∃ S',
      R.Runs (.run .row S) (.run (.fl .dF) S') t ∧ S' .O = (bs (rowsOut i rows ++ [false])).reverse ++ S .O ∧
      Fr [.inp, .U, .U2, .CI, .CJ, .T, .F, .G, .O] S S'
  | [], i, S, _, hinp, _, _, _, _, _, _, _ => by
    obtain ⟨S1, h1, e1⟩ := se (q := .row) (S := S) rfl (by simpa using hinp) rfl
    refine ⟨1, by simp, S1, h1, by rw [e1]; simp [rowsOut], ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e1]; simp [Function.update_apply, hk.2.2.2.2.2.2.2.2]
  | r :: rows, i, S, hrows, hinp, hU, hU2, hI, hJ, hT, hF, hG => by
    obtain ⟨hr, hne⟩ := hrows r (by simp)
    obtain ⟨t1, ht1, S1, h1, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := row_one n i r hr hne S
      ((rows.flatMap (fun r => r.flatMap ReaderLat4B.encRat)).map sOf) (by rw [hinp]; simp) hU hU2 hI hJ hT hF hG
    obtain ⟨t2, ht2, S2, h2, b1, b2⟩ := rows_run n rows (i + 1) S1 (fun r' h => hrows r' (by simp [h]))
      a1 a2 a3 a4 a5 a6 a7 a8
    refine ⟨_, ?_, S2, h1.trans h2, ?_, a10.trans b2⟩
    · simp only [List.flatMap_cons, List.length_append, List.length_cons] at ht1 ht2 ⊢
      set X := n * (4 * n + 12) + 2 * n + 10
      have key : (rows.length + 1) * (n * (4 * n + 12) + 4 * (i + (rows.length + 1)) + 2 * n + 10) =
          rows.length * (n * (4 * n + 12) + 4 * (i + 1 + rows.length) + 2 * n + 10) +
            (n * (4 * n + 12) + 2 * n + 10) + 4 * i + 4 * rows.length + 4 := by ring
      rw [key]
      omega
    · rw [b1, a9]; simp [rowsOut]

/-! ## The output -/

theorem fin_run (Wd : List Bool) (x : ℚ) (S : Stk → List Sym) (hDn : S .Dn = bs (ratF x))
    (hDd : S .Dd = bs (ratG x)) (hO : S .O = (bs Wd).reverse) (hout : S .out = []) :
    ∃ S', R.Runs (.run (.fl .dF) S) (.done S') ((ratC x).length + (Wd ++ ratC x).length + 3) ∧
      S' .out = bs (Wd ++ ratC x) := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := fl_run .dF S
  obtain ⟨S2, h2, b1, b2, b3⟩ := fl_run .dG S1
  simp only [src, flNext] at a1 a2 a3 b1 b2 b3 h1 h2
  have hO2 : S2 .O = (bs (Wd ++ ratC x)).reverse := by
    rw [b2, a3 _ (by simp), a2, hDd, hDn, hO, ratC_FG]; simp
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .oOut) (k := .O) (k2 := .out) rfl (by decide)
    (fun y => [y]) (bs (Wd ++ ratC x)).reverse
    (fun y hy => by obtain ⟨z, _, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hy); rfl) S2 []
    (by rw [hO2]; simp))
  have h4 := step_empty_halt (M := R) (q := .oOut) (k := .O) (S := S3) rfl (by rw [e3]; simp) rfl
  refine ⟨S3, (h1.trans (h2.trans (h3.trans h4))).cast ?_, ?_⟩
  · rw [a3 _ (by simp), hDd, hDn, ratC_FG]; simp; ring
  · rw [e3]; simp [flatMap_single, b3 .out (by simp), a3 .out (by simp), hout]

end InpB
end Machine4
