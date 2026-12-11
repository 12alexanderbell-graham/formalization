import Machine4.QueryXdBRun

/-!
# Writer QB, part 4: the run of the machine on the string of the samples (run 2026-12-11T0828Z)

Adapted from run 2026-12-11T0428Z's `QueryXdRun.lean` / `QueryXdRuns.lean` (writer F).
-/

namespace Machine4
namespace QXdB

/-! ## Copy mode -/

/-- The code of one entry of a row (with its list marker). -/
def cellc (q j v : ℕ) : List Bool := true :: true :: (natcode j ++ zcode q v)

theorem readG_zcode_copy (s : Bool) (q v : ℕ) :
    readG true 0 (.Z s) (zcode q v) = some (after (.v s), zcode q v) := by
  have h1 : readG true 0 (.Z s) [true] = some (.NS (.q s), [true]) := by simp [readG, gram, rdk]
  have h2 := readG_natcode true 0 (.q s) rfl rfl q
  have h3 : readG true 0 (.Z1 s) [true, false] = some (.NS (.v s), [true, false]) := by simp [readG, gram, rdk]
  have h4 := readG_natcode true 0 (.v s) rfl (by simp [nsEnd]) v
  have := readG_seq h1 (readG_seq h2 (readG_seq h3 h4))
  have e : zcode q v = [true] ++ (natcode q ++ ([true, false] ++ natcode v)) := by simp [zcode]
  rw [e, this]
  simp

theorem readG_cell_copy (q j v : ℕ) : readG true 0 .CL (cellc q j v) = some (.CL, cellc q j v) := by
  have h1 : readG true 0 .CL [true, true] = some (.NS .ci, [true, true]) := by simp [readG, gram, rdk]
  have h2 := readG_natcode true 0 .ci rfl rfl j
  have h3 := readG_zcode_copy false q v
  have := readG_seq h1 (readG_seq h2 h3)
  rw [show cellc q j v = [true, true] ++ (natcode j ++ zcode q v) from rfl, this]
  simp [after]

theorem readG_row_copy {α : Type} (q i : ℕ) (jx vx : α → ℕ) (r : List α) :
    readG true 0 .RL (true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]))) =
      some (.RL, true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]))) := by
  have h1 : readG true 0 .RL [true, true] = some (.NS .ri, [true, true]) := by simp [readG, gram, rdk]
  have h2 := readG_natcode true 0 .ri rfl rfl i
  have h3 := readG_loop (cp := true) (k := 0) (p := .CL) (fun x : α => cellc q (jx x) (vx x))
    (fun x => cellc q (jx x) (vx x)) r (fun x _ => readG_cell_copy q (jx x) (vx x))
  have h4 : readG true 0 .CL [false] = some (.RL, [false]) := by simp [readG, gram, rdk]
  have := readG_seq h1 (readG_seq h2 (readG_seq h3 h4))
  rw [show true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false])) =
    [true, true] ++ (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false])) from rfl, this]
  simp

/-! ## Emit mode -/

theorem eseg_zcode (s : Bool) (q v : ℕ) :
    ESeg (if s then 0 else 2) (.Z s) (zcode q v) (after (.v s)) (flushOut true v.bits.reverse) := by
  have hk : rdk false (.Z s) = if s then 0 else 2 := by cases s <;> rfl
  have h1 : readG false (if s then 0 else 2) (.Z s) [true] = some (.NS (.q s), []) := by
    simp [readG, gram, hk]
  have h2 := readG_natcode false (if s then 0 else 2) (.q s) (by cases s <;> rfl) rfl q
  have h3 : readG false (if s then 0 else 2) (.Z1 s) [true, false] = some (.NS (.v s), []) := by
    have hk' : rdk false (.Z1 s) = if s then 0 else 2 := by cases s <;> rfl
    have hk'' : rdk false (.Z2 s) = if s then 0 else 2 := by cases s <;> rfl
    simp [readG, gram, hk', hk'']
  have h123 := readG_seq h1 (readG_seq h2 h3)
  simp only [emitIf, Ctx.isVal, Bool.false_eq_true, if_false, List.nil_append] at h123
  have hk3 : (if s then (0 : Fin 6) else 2) ≠ 3 := by cases s <;> decide
  have hk5 : (if s then (0 : Fin 6) else 2) ≠ 5 := by cases s <;> decide
  have e1 := eseg_readG hk3 hk5 h123
  have e2 := eseg_val hk3 hk5 s (by cases s <;> rfl) v
  have := eseg_seq hk3 hk5 e1 e2
  have e : zcode q v = ([true] ++ (natcode q ++ [true, false])) ++ natcode v := by simp [zcode]
  rw [e]
  simpa using this

theorem eseg_cell (q j v : ℕ) : ESeg 2 .CL (cellc q j v) .CL (flushOut true v.bits.reverse) := by
  have h1 : readG false 2 .CL [true, true] = some (.NS .ci, []) := by simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode false 2 .ci rfl rfl j
  have h12 := readG_seq h1 h2
  simp only [emitIf, Ctx.isVal, Bool.false_eq_true, if_false, List.nil_append] at h12
  have e1 := eseg_readG (by decide) (by decide) h12
  have e2 := eseg_zcode false q v
  have := eseg_seq (by decide) (by decide) e1 e2
  rw [show cellc q j v = ([true, true] ++ natcode j) ++ zcode q v by simp [cellc]]
  simpa [after] using this

theorem eseg_row {α : Type} (q i : ℕ) (jx vx : α → ℕ) (r : List α) :
    ESeg 2 .RL (true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]))) .BL
      (r.flatMap fun x => flushOut true (vx x).bits.reverse) := by
  have h1 : readG false 2 .RL [true, true] = some (.NS .ri, []) := by simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode false 2 .ri rfl rfl i
  have h12 := readG_seq h1 h2
  simp only [emitIf, Ctx.isVal, Bool.false_eq_true, if_false, List.nil_append] at h12
  have e1 := eseg_readG (by decide) (by decide) h12
  have e2 := eseg_loop (k := 2) (p := .CL) (by decide) (by decide) (fun x : α => cellc q (jx x) (vx x))
    (fun x => flushOut true (vx x).bits.reverse) r (fun x _ => eseg_cell q (jx x) (vx x))
  have h4 : readG false 2 .CL [false] = some (.BL, []) := by simp [readG, gram, rdk, Pos.onB]
  have e4 := eseg_readG (by decide) (by decide) h4
  have := eseg_seq (by decide) (by decide) e1 (eseg_seq (by decide) (by decide) e2 e4)
  rw [show true :: true :: (natcode i ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false])) =
    ([true, true] ++ natcode i) ++ ((r.flatMap fun x => cellc q (jx x) (vx x)) ++ [false]) by simp]
  simpa [after] using this

theorem eseg_b (q i v : ℕ) :
    ESeg 0 .BL (true :: true :: (natcode i ++ zcode q v)) .RL (flushOut true v.bits.reverse) := by
  have h1 : readG false 0 .BL [true, true] = some (.NS .bi, []) := by simp [readG, gram, rdk, Pos.onB]
  have h2 := readG_natcode false 0 .bi rfl rfl i
  have h12 := readG_seq h1 h2
  simp only [emitIf, Ctx.isVal, Bool.false_eq_true, if_false, List.nil_append] at h12
  have e1 := eseg_readG (by decide) (by decide) h12
  have e2 := eseg_zcode true q v
  have := eseg_seq (by decide) (by decide) e1 e2
  rw [show true :: true :: (natcode i ++ zcode q v) = ([true, true] ++ natcode i) ++ zcode q v by simp]
  simpa [after] using this

/-! ## The loops -/

/-- `mv` moves stack 1 onto stack 2. -/
theorem mv_loop : ∀ (l In Y R O F : List Bool),
    T.Runs (.run .mv ![In, l, Y, R, O, F]) (.run .mv ![In, [], l.reverse ++ Y, R, O, F]) l.length
  | [], In, Y, R, O, F => by simpa using runs_refl (M := T) _
  | b :: l, In, Y, R, O, F => by
    have h1 : T.step (.run .mv ![In, b :: l, Y, R, O, F]) = some (.run .mv ![In, l, b :: Y, R, O, F]) := by
      rw [step_some .mv 1 b l _ .mv (push 2 [b]) rfl rfl rfl]
      congr 2; funext j; fin_cases j <;> rfl
    have h2 := mv_loop l In (b :: Y) R O F
    refine runs_cast (runs_trans (runs_single h1) (runs_of_eq h2 ?_)) ?_
    · simp
    · simp; omega

/-- `fl` moves stack 3 onto stack 4. -/
theorem fl_loop : ∀ (l In X Y O F : List Bool),
    T.Runs (.run .fl ![In, X, Y, l, O, F]) (.run .fl ![In, X, Y, [], l.reverse ++ O, F]) l.length
  | [], In, X, Y, O, F => by simpa using runs_refl (M := T) _
  | b :: l, In, X, Y, O, F => by
    have h1 : T.step (.run .fl ![In, X, Y, b :: l, O, F]) = some (.run .fl ![In, X, Y, l, b :: O, F]) := by
      rw [step_some .fl 3 b l _ .fl (push 4 [b]) rfl rfl rfl]
      congr 2; funext j; fin_cases j <;> rfl
    have h2 := fl_loop l In X Y (b :: O) F
    refine runs_cast (runs_trans (runs_single h1) (runs_of_eq h2 ?_)) ?_
    · simp
    · simp; omega

/-- The main loop: a row from stack 2, then an entry of `b` from stack 0. -/
theorem rows_loop {ι : Type} (rc bc ro bo : ι → List Bool)
    (hr : ∀ i, ESeg 2 .RL (rc i) .BL (ro i)) (hb : ∀ i, ESeg 0 .BL (bc i) .RL (bo i)) :
    ∀ (L : List ι) (In X Y R O : List Bool), ∃ t,
      T.Runs (.run (.par false .RL) ![L.flatMap bc ++ In, X, L.flatMap rc ++ Y, R, O, []])
        (.run (.par false .RL) ![In, X, Y, (L.flatMap fun i => ro i ++ bo i).reverse ++ R, O, []]) t
  | [], In, X, Y, R, O => ⟨0, by simpa using runs_refl (M := T) _⟩
  | i :: L, In, X, Y, R, O => by
    obtain ⟨t1, h1⟩ := hr i ![(i :: L).flatMap bc ++ In, X, (i :: L).flatMap rc ++ Y, R, O, []] (L.flatMap rc ++ Y)
      (by simp) rfl
    obtain ⟨t2, h2⟩ := hb i ![(i :: L).flatMap bc ++ In, X, L.flatMap rc ++ Y, (ro i).reverse ++ R, O, []]
      (L.flatMap bc ++ In) (by simp) rfl
    obtain ⟨t, h3⟩ := rows_loop rc bc ro bo hr hb L In X Y ((bo i).reverse ++ (ro i).reverse ++ R) O
    refine ⟨_, runs_trans (runs_of_eq h1 ?_) (runs_trans (runs_of_eq h2 ?_) (runs_of_eq h3 ?_))⟩
    · congr 1; funext j; fin_cases j <;> simp
    · congr 1; funext j; fin_cases j <;> simp
    · simp

/-! ## The whole run -/

/-- The rows and the entries of `b`. -/
def rcode {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (i : Fin m) : List Bool :=
  true :: true :: (natcode i.1 ++ (((List.finRange n').flatMap fun j => cellc q j.1 (A i j)) ++ [false]))

def bcode {m : ℕ} (q : ℕ) (b : Fin m → ℕ) (i : Fin m) : List Bool :=
  true :: true :: (natcode i.1 ++ zcode q (b i))

theorem scode_eq {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) :
    scode q A b = true :: ((((List.finRange m).flatMap (rcode q A)) ++ [false]) ++
      (((List.finRange m).flatMap (bcode q b)) ++ [false])) := rfl

theorem run_gen {ι : Type} (rc bc ro bo : ι → List Bool) (L : List ι)
    (hc : ∀ i, readG true 0 .RL (rc i) = some (.RL, rc i))
    (hr : ∀ i, ESeg 2 .RL (rc i) .BL (ro i)) (hb : ∀ i, ESeg 0 .BL (bc i) .RL (bo i)) :
    ∃ t S, T.Runs (init (true :: ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])))) (.done S) t ∧
      S 4 = L.flatMap fun i => ro i ++ bo i := by
  have h0 : T.step (init (true :: ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])))) =
      some (.run (.par true .RL) ![(L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false]), [], [], [], [], []]) := by
    unfold init
    rw [step_some .start 0 true ((L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false])) _ (.par true .RL)
      (fun _ => []) rfl (by simp) rfl]
    congr 2; funext j; fin_cases j <;> simp
  have hcopy : readG true 0 .RL (L.flatMap rc) = some (.RL, L.flatMap rc) :=
    readG_loop (cp := true) (k := 0) (p := .RL) rc rc _ fun i _ => hc i
  have h1 := seg true 0 (by decide) (L.flatMap rc) .RL .RL (L.flatMap rc) hcopy
    ![(L.flatMap rc ++ [false]) ++ (L.flatMap bc ++ [false]), [], [], [], [], []]
    (false :: (L.flatMap bc ++ [false])) (by simp)
  have h2 : T.step (.run (.par true .RL)
      ![false :: (L.flatMap bc ++ [false]), (L.flatMap rc).reverse, [], [], [], []]) =
      some (.run .mv ![L.flatMap bc ++ [false], false :: (L.flatMap rc).reverse, [], [], [], []]) := by
    rw [step_some (.par true .RL) 0 false _ _ .mv (push 1 [false]) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> rfl
  have h3 := mv_loop (false :: (L.flatMap rc).reverse) (L.flatMap bc ++ [false]) [] [] [] []
  have h4 : T.step (.run .mv
      ![L.flatMap bc ++ [false], [], (false :: (L.flatMap rc).reverse).reverse ++ [], [], [], []]) =
      some (.run (.par false .RL) ![L.flatMap bc ++ [false], [], L.flatMap rc ++ [false], [], [], []]) := by
    rw [step_none_run .mv 1 _ (.par false .RL) (fun _ => []) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> simp
  obtain ⟨t5, h5⟩ := rows_loop rc bc ro bo hr hb L [false] [] [false] [] []
  have h6 : T.step (.run (.par false .RL)
      ![[false], [], [false], (L.flatMap fun i => ro i ++ bo i).reverse ++ [], [], []]) =
      some (.run .fl ![[false], [], [], (L.flatMap fun i => ro i ++ bo i).reverse, [], []]) := by
    rw [step_some (.par false .RL) 2 false [] _ .fl (push 5 []) rfl rfl rfl]
    congr 2; funext j; fin_cases j <;> simp [push]
  have h7 := fl_loop (L.flatMap fun i => ro i ++ bo i).reverse [false] [] [] [] []
  have h8 : T.step (.run .fl ![[false], [], [], [], (L.flatMap fun i => ro i ++ bo i).reverse.reverse ++ [], []]) =
      some (.done ![[false], [], [], [], (L.flatMap fun i => ro i ++ bo i).reverse.reverse ++ [], []]) :=
    step_none_done .fl 3 _ rfl rfl rfl
  refine ⟨_, _, runs_trans (runs_single h0) (runs_trans (runs_of_eq h1 ?_) (runs_trans (runs_single h2)
    (runs_trans h3 (runs_trans (runs_single h4) (runs_trans h5 (runs_trans (runs_single h6)
      (runs_trans h7 (runs_single h8)))))))), ?_⟩
  · congr 1; funext j; fin_cases j <;> simp [dst]
  · simp

theorem bEnc_append (a b : List ReaderLat4B.Sym) : bEnc (a ++ b) = bEnc a ++ bEnc b := by
  simp [bEnc]

theorem bEnc_flatMap {α : Type} (L : List α) (f : α → List ReaderLat4B.Sym) :
    bEnc (L.flatMap f) = L.flatMap fun x => bEnc (f x) := by
  induction L with
  | nil => rfl
  | cons x L ih => rw [List.flatMap_cons, List.flatMap_cons, bEnc_append, ih]

theorem run_scode {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) :
    ∃ t S, T.Runs (init (scode q A b)) (.done S) t ∧
      S 4 = bEnc (ReaderLat4B.encSamples m n' A b) := by
  obtain ⟨t, S, h, h4⟩ := run_gen (rcode q A) (bcode q b)
    (fun i => (List.finRange n').flatMap fun j => flushOut true (A i j).bits.reverse)
    (fun i => flushOut true (b i).bits.reverse) (List.finRange m)
    (fun i => readG_row_copy q i.1 Fin.val (A i) (List.finRange n'))
    (fun i => eseg_row q i.1 Fin.val (A i) (List.finRange n'))
    (fun i => eseg_b q i.1 (b i))
  refine ⟨t, S, h, ?_⟩
  rw [h4]
  simp only [ReaderLat4B.encSamples, bEnc_flatMap, bEnc_append, flushOut_bits]

end QXdB
end Machine4
