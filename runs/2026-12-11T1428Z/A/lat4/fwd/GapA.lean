import Machine4.InputXd

/-!
# Writer W2, part A: the translator `R2` for reader A's GapSVP input (run 2026-12-11T1428Z)

`R2` = a short prefix (states `PS`) that parses `encNat n` (bits of `n` onto `NB`, one `true` onto `O`),
then run 0428Z's translator `R` from its state `cv` (after its header), which converts `n` to unary,
reads the basis rows, `d`, transposes, and writes the output. Runs of `R` lift to runs of `R2`.
-/

noncomputable section

namespace Fwd4
namespace GapM

open ReaderLat4A (selfDelim encNat encBasis encRat gapInput)
open Machine4 Machine4.Spec Machine4.InXd

inductive PS
  | pa | p1 | pz
  deriving DecidableEq

instance : Fintype PS := ⟨{.pa, .p1, .pz}, by intro x; cases x <;> simp⟩

def rd2 : PS ⊕ St → Option Stk
  | .inl _ => some .inp
  | .inr q => rdR q

def δ2 : PS ⊕ St → Option Sym → Option ((PS ⊕ St) × (Stk → List Sym))
  | .inl .pa, some (.b true) => some (.inl .p1, pp [])
  | .inl .pa, some (.b false) => some (.inl .pz, pp [])
  | .inl .p1, some (.b x) => some (.inl .pa, pp [(.NB, [.b x])])
  | .inl .pz, some (.b false) => some (.inr .cv, pp [(.O, [.b true])])
  | .inl _, _ => none
  | .inr q, o => (δR q o).map fun p => (.inr p.1, p.2)

/-- The translator (without clock). -/
def R2 : Spec Stk (PS ⊕ St) Sym := ⟨rd2, δ2⟩

/-! ## Lifting runs of `R` -/

def liftR : Cfg Stk St Sym → Cfg Stk (PS ⊕ St) Sym
  | .run q S => .run (.inr q) S
  | .done S => .done S

theorem step_lift (q : St) (S : Stk → List Sym) (c : Cfg Stk St Sym) (h : R.step (.run q S) = some c) :
    R2.step (.run (.inr q) S) = some (liftR c) := by
  have hp : R2.popS (.inr q) S = R.popS q S := rfl
  simp only [step] at h ⊢
  rw [hp]
  cases h
  have hd2 : R2.δ (.inr q) (R.popS q S).1 = (R.δ q (R.popS q S).1).map fun p => (.inr p.1, p.2) := rfl
  rw [hd2]
  rcases hd : R.δ q (R.popS q S).1 with _ | ⟨q', pu⟩
  · simp [liftR]
  · simp [liftR]

theorem runs_lift : ∀ (t : ℕ) (q : St) (S : Stk → List Sym) (c : Cfg Stk St Sym),
    R.Runs (.run q S) c t → R2.Runs (.run (.inr q) S) (liftR c) t
  | 0, q, S, c, h => by
    unfold Runs at h; simp only [Function.iterate_zero, id, Option.some.injEq] at h
    subst h; exact Runs.refl _ _
  | t + 1, q, S, c, h => by
    obtain ⟨c1, e1, h1⟩ := h.succ
    have s1 := Runs.single (step_lift q S c1 e1)
    cases c1 with
    | done S1 =>
      obtain ⟨rfl, rfl⟩ := h1.from_done
      exact s1
    | run q1 S1 => exact (s1.trans (runs_lift t q1 S1 c h1)).cast (by ring)

/-! ## The prefix: `encNat n` -/

theorem pre_run : ∀ (l : List Bool) (S : Stk → List Sym) (rest : List Sym),
    S .inp = bs (selfDelim l) ++ rest →
    ∃ S', R2.Runs (.run (.inl .pa) S) (.run (.inr .cv) S') (2 * l.length + 2) ∧ S' .inp = rest ∧
      S' .O = Sym.b true :: S .O ∧ S' .NB = (bs l).reverse ++ S .NB ∧ Fr [.inp, .O, .NB] S S'
  | [], S, rest, hS => by
    rw [selfDelim_nil] at hS
    have h1 := step_pop (M := R2) (q := .inl .pa) (q' := .inl .pz) (k := .inp) (L := []) rfl
      (by simpa using hS : S .inp = Sym.b false :: (Sym.b false :: rest)) rfl
    have h2 := step_pop (M := R2) (q := .inl .pz) (q' := .inr .cv) (k := .inp)
      (L := [(.O, [.b true])]) (S := pushAll [] (Function.update S .inp (Sym.b false :: rest)))
      (x := .b false) (rest := rest)
      rfl (by simp) rfl
    refine ⟨_, h1.trans h2, by simp, by simp, by simp, ?_⟩
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    simp [hk.1, hk.2.1]
  | x :: l, S, rest, hS => by
    rw [selfDelim_cons] at hS
    have h1 := step_pop (M := R2) (q := .inl .pa) (q' := .inl .p1) (k := .inp) (L := []) rfl
      (by simpa using hS : S .inp = Sym.b true :: (Sym.b x :: (bs (selfDelim l) ++ rest))) rfl
    have h2 := step_pop (M := R2) (q := .inl .p1) (q' := .inl .pa) (k := .inp)
      (L := [(.NB, [.b x])]) (S := pushAll [] (Function.update S .inp (Sym.b x :: (bs (selfDelim l) ++ rest))))
      (x := .b x) (rest := bs (selfDelim l) ++ rest)
      rfl (by simp) rfl
    obtain ⟨S', h3, f1, f2, f3, f4⟩ := pre_run l (pushAll [(.NB, [.b x])] (Function.update
      (pushAll [] (Function.update S .inp (Sym.b x :: (bs (selfDelim l) ++ rest)))) .inp
      (bs (selfDelim l) ++ rest))) rest (by simp)
    refine ⟨S', (h1.trans (h2.trans h3)).cast (by simp; ring), f1, ?_, ?_, ?_⟩
    · rw [f2]; simp
    · rw [f3]; simp
    · intro k hk
      rw [f4 k hk]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update_apply, hk.1, hk.2.2]

/-! ## The rest: `R` from `cv` -/

theorem tail_run {n : ℕ} (B : Fin n → Fin n → ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (encBasis B ++ encRat d0)) (hO : S .O = [Sym.b true])
    (hNB : S .NB = (bs n.bits).reverse)
    (h0 : ∀ k ∈ [Stk.U, .U2, .V, .X, .Y, .D, .Z, .T, .CI, .CJ, .out], S k = []) :
    ∃ t ≤ n.bits.length * (3 * n + 4) + 1 + (2 * n + 2) + ((encBasis B).length + n * (2 * n + 3) + 1) +
        (encRat d0).length + ((encY (rowsC B)).length + 1) +
        (n * (2 * (encY (rowsC B)).length + 4 * (0 + n + n + 3) ^ 2) + 1) +
        ((ratC d0).length + ((colsOut (Gm B) n 0 n).length + 2) + 2),
      ∃ S', R.Runs (.run .cv S) (.done S') t ∧ S' .out = bs (true :: (matC B ++ ratC d0)) := by
  have hU := h0 .U (by simp)
  have hU2 := h0 .U2 (by simp)
  have hV := h0 .V (by simp)
  have hX := h0 .X (by simp)
  have hY := h0 .Y (by simp)
  have hD := h0 .D (by simp)
  have hZ := h0 .Z (by simp)
  have hT := h0 .T (by simp)
  have hCI := h0 .CI (by simp)
  have hCJ := h0 .CJ (by simp)
  have hout := h0 .out (by simp)
  obtain ⟨t2, ht2, S2, h2, b1, b2, b3⟩ := conv_all n S hNB hU hU2
  obtain ⟨S3, h3, c1, c2, c3, c4⟩ := cp_run n S2 b1 b2 (by rw [b3 _ (by simp), hV])
  obtain ⟨S4, h4, d1, d2, d3, d4, d5⟩ := row_loop n (rowsQ B) (rowsQ_len B) S3 (bs (encRat d0))
    (by rw [c3, rowsQ_length]) c1 c2
    (by rw [c4 _ (by simp), b3 _ (by simp), hS, encBasis_eq]; simp)
  obtain ⟨S5, h5, f1, f2, f3⟩ := rat_run .rd d0 S4 [] (by rw [d1]; simp)
  obtain ⟨S6, h6, g1, g2⟩ := rev_run S5
  have hX4 : S4 .X = (encY (rowsC B)).reverse := by
    rw [d4, c4 _ (by simp), b3 _ (by simp), hX, encY_rowsC]; simp
  have hX5 : S5 .X = (encY (rowsC B)).reverse := by rw [f3 _ (by simp [rtgt]), hX4]
  have hY6 : S6 .Y = encY (rowsC B) := by
    rw [g1, hX5, f3 _ (by simp [rtgt]), d5 _ (by simp), c4 _ (by simp), b3 _ (by simp), hY]; simp
  have hO6 : S6 .O = [Sym.b true] := by
    rw [g2 _ (by simp), f3 _ (by simp [rtgt]), d5 _ (by simp), c4 _ (by simp), b3 _ (by simp), hO]
  have hD6 : S6 .D = (bs (ratC d0)).reverse := by
    rw [g2 _ (by simp)]
    simp only [rtgt] at f2
    rw [f2, d5 _ (by simp), c4 _ (by simp), b3 _ (by simp), hD]
    simp [endL, den]
  have hfr6 : ∀ k ∈ [Stk.Z, .T, .CI, .CJ, .out], S6 k = S k := by
    intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      rw [g2 _ (by simp), f3 _ (by simp [rtgt]), d5 _ (by simp), c4 _ (by simp), b3 _ (by simp)]
  obtain ⟨t7, ht7, S7, h7, k1, k2⟩ := cols_run (Gm B) n n 0 S6 (fun h => h) (by rw [hY6, rowsC_eq])
    (by rw [hfr6 .Z (by simp)]; exact hZ) (by rw [hfr6 .T (by simp)]; exact hT)
    (by rw [hfr6 .CI (by simp)]; simpa using hCI) (by rw [hfr6 .CJ (by simp)]; exact hCJ)
  obtain ⟨S8, h8, m1⟩ := fin_run ([true] ++ (colsOut (Gm B) n 0 n ++ [false])) (ratC d0) S7
    (by rw [k2 .D (by simp)]; exact hD6) (by rw [k1, hO6]; simp)
    (by rw [k2 .out (by simp), hfr6 .out (by simp)]; exact hout)
  refine ⟨_, ?_, S8, h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))), ?_⟩
  · rw [hX5, List.length_reverse, rowsQ_length, ← encBasis_eq]
    rw [← rowsC_eq] at ht7
    simp only [List.length_append, List.length_cons, List.length_nil] at ht7 ⊢
    omega
  · rw [m1, matC_eq]; simp

end GapM
end Fwd4
