import Machine4.InputXdD

/-!
# Writer G, part E: the transposition (column by column) and the output (run 2026-12-11T0428Z)

The entries are given by `G j i` (row `j`, column `i`); `rowsAt G m i c` = rows `0..m-1`, columns `i..i+c-1`.
-/

noncomputable section

namespace Machine4
namespace InXd

open ReaderLat4A Spec

/-- Evaluate a tower of stack updates at a named stack. -/
macro "ev" : tactic => `(tactic| (try simp only [Spec.pushAll_cons, Spec.pushAll_nil, Function.update_apply,
  reduceCtorEq, ↓reduceIte, cnt, List.nil_append]))

@[simp] theorem cnt_ne_O (w : Bool) : cnt w ≠ .O := by cases w <;> decide
@[simp] theorem O_ne_cnt (w : Bool) : Stk.O ≠ cnt w := by cases w <;> decide
@[simp] theorem cnt_ne_T (w : Bool) : cnt w ≠ .T := by cases w <;> decide
@[simp] theorem T_ne_cnt (w : Bool) : Stk.T ≠ cnt w := by cases w <;> decide
@[simp] theorem cnt_ne_Y (w : Bool) : cnt w ≠ .Y := by cases w <;> decide
@[simp] theorem Y_ne_cnt (w : Bool) : Stk.Y ≠ cnt w := by cases w <;> decide
@[simp] theorem cnt_ne_Z (w : Bool) : cnt w ≠ .Z := by cases w <;> decide
@[simp] theorem Z_ne_cnt (w : Bool) : Stk.Z ≠ cnt w := by cases w <;> decide

def afterRs : Bool → St
  | true => .copyE
  | false => .rowS

def afterInc : Bool → St
  | true => .skip
  | false => .clrJ

theorem fW_flat (l : List Bool) :
    (bs l).reverse.flatMap fW = (bs (l.flatMap (fun x => true :: bitC x))).reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, List.reverse_cons, List.flatMap_append, ih, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.map_append, List.reverse_append]
    simp [fW]

/-- Write the code of the counter `cnt w` on `O` (the counter is restored). -/
theorem wr_run (w : Bool) (j : ℕ) (S : Stk → List Sym) (hC : S (cnt w) = bs j.bits) (hT : S .T = []) :
    ∃ S', R.Runs (.run (.wr w) S) (.run (afterRs w) S') (2 * j.bits.length + 2) ∧
      S' (cnt w) = bs j.bits ∧ S' .T = [] ∧ S' .O = (bs (natC j.bits)).reverse ++ S .O ∧
      Fr [cnt w, .T, .O] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop2 (M := R) (q := .wr w) (k := cnt w) (k2 := .O) (k3 := .T) rfl
    (by simp) (by simp) (by decide) fW (fun y => [y]) (bs j.bits) (fun y _ => rfl) S [] (by simp [hC]))
  obtain ⟨S2, h2, e2⟩ := se (q := .wr w) (S := S1) rfl (by rw [e1]; simp) rfl
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .rs w) (k := .T) (k2 := cnt w) rfl (by simp)
    (fun y => [y]) (bs j.bits).reverse (fun y _ => rfl) S2 [] (by rw [e2, e1]; simp [hT, flatMap_single]))
  obtain ⟨S4, h4, e4⟩ := se (q := .rs w) (q' := afterRs w) (S := S3) (L := []) rfl (by rw [e3]; simp)
    (by cases w <;> rfl)
  refine ⟨S4, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), ?_, ?_, ?_, ?_⟩
  · rw [e4, e3, e2, e1]; simp [flatMap_single]
  · rw [e4, e3]; simp
  · rw [e4, e3, e2, e1]; simp [fW_flat, natC]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e4, e3, e2, e1]
    simp [Function.update_apply, hk.1, hk.2.1, hk.2.2]

theorem inc2_run (w : Bool) (a : ℕ) (S : Stk → List Sym) (hT : S .T = bs (List.replicate a false)) :
    ∃ S', R.Runs (.run (.inc2 w) S) (.run (afterInc w) S') (a + 1) ∧
      S' (cnt w) = bs (List.replicate a false) ++ S (cnt w) ∧ S' .T = [] ∧ Fr [cnt w, .T] S S' := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .inc2 w) (k := .T) (k2 := cnt w) rfl (by simp)
    (fun y => [y]) (bs (List.replicate a false)) (fun y _ => rfl) S [] (by simp [hT]))
  obtain ⟨S2, h2, e2⟩ := se (q := .inc2 w) (q' := afterInc w) (S := S1) (L := []) rfl (by rw [e1]; simp)
    (by cases w <;> rfl)
  refine ⟨S2, (h1.trans h2).cast (by simp), ?_, ?_, ?_⟩
  · rw [e2, e1]; simp [flatMap_single, List.reverse_replicate]
  · rw [e2, e1]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    rw [e2, e1]
    simp [Function.update_apply, hk.1, hk.2]

/-- Increment the counter `cnt w`. -/
theorem inc_run (w : Bool) : ∀ (l : List Bool) (a : ℕ) (S : Stk → List Sym),
    S (cnt w) = bs l → S .T = bs (List.replicate a false) →
    ∃ t ≤ 2 * l.length + a + 2, ∃ S', R.Runs (.run (.inc w) S) (.run (afterInc w) S') t ∧
      S' (cnt w) = bs (List.replicate a false ++ incL l) ∧ S' .T = [] ∧ Fr [cnt w, .T] S S'
  | [], a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := se (q := .inc w) (S := S) rfl hC rfl
    obtain ⟨S2, h2, f1, f2, f3⟩ := inc2_run w a S1 (by rw [e1]; simp [hT])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1, e1]; simp [hC, incL]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [f3 k (by simp [hk.1, hk.2]), e1]
      simp [Function.update_apply, hk.1]
  | false :: l, a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .inc w) (S := S) rfl (by simpa using hC) rfl
    obtain ⟨S2, h2, f1, f2, f3⟩ := inc2_run w a S1 (by rw [e1]; simp [hT])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1, e1]; simp [incL]
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [f3 k (by simp [hk.1, hk.2]), e1]
      simp [Function.update_apply, hk.1]
  | true :: l, a, S, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := sp (q := .inc w) (S := S) rfl (by simpa using hC) rfl
    obtain ⟨t, ht, S2, h2, f1, f2, f3⟩ := inc_run w l (a + 1) S1 (by rw [e1]; simp)
      (by rw [e1]; simp [hT, List.replicate_succ])
    refine ⟨_, by simp; omega, S2, h1.trans h2, ?_, f2, ?_⟩
    · rw [f1]; simp [incL, List.replicate_succ']
    · intro k hk
      rw [f3 k hk, e1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update_apply, hk.1, hk.2]

/-! ## Peeking at the next entry -/

theorem peek (q q' : St) (hq : R.rd q = some .Y)
    (hb : ∀ x, R.δ q (some (.b x)) = some (q', pp [(.Y, [.b x]), (.O, [.b true, .b true])]))
    (he : R.δ q (some .eE) = some (q', pp [(.Y, [.eE]), (.O, [.b true, .b true])]))
    (e : List Bool) (rest : List Sym) (S : Stk → List Sym) (hS : S .Y = (bs e ++ [Sym.eE]) ++ rest) :
    ∃ S', R.Runs (.run q S) (.run q' S') 1 ∧ S' .Y = S .Y ∧ S' .O = [.b true, .b true] ++ S .O ∧
      Fr [.Y, .O] S S' := by
  cases e with
  | nil =>
    obtain ⟨S1, h1, e1⟩ := sp (S := S) hq (by simpa using hS) he
    refine ⟨S1, h1, ?_, ?_, ?_⟩
    · rw [e1, hS]; simp
    · rw [e1]; simp
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1]; simp [Function.update_apply, hk.1, hk.2]
  | cons x e =>
    obtain ⟨S1, h1, e1⟩ := sp (S := S) hq (by simpa using hS) (hb x)
    refine ⟨S1, h1, ?_, ?_, ?_⟩
    · rw [e1, hS]; simp
    · rw [e1]; simp
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1]; simp [Function.update_apply, hk.1, hk.2]

/-! ## Rows -/

/-- Rows `0..m-1`, columns `i..i+c-1`. -/
def rowsAt (G : ℕ → ℕ → List Bool) (m i c : ℕ) : List (List (List Bool)) :=
  (List.range' 0 m).map (fun j => (List.range' i c).map (G j))

/-- The output for column `i`, without its frame. -/
def rowsOut (G : ℕ → ℕ → List Bool) (m i : ℕ) : List Bool :=
  (List.range' 0 m).flatMap (fun j => true :: true :: (natC j.bits ++ G j i))

/-- The output for columns `i..i+c-1`. -/
def colsOut (G : ℕ → ℕ → List Bool) (m i c : ℕ) : List Bool :=
  (List.range' i c).flatMap (fun i' => true :: true :: (natC i'.bits ++ rowsOut G m i' ++ [false]))

theorem mem_ent {y : Sym} {l : List (List Bool)} (h : y ∈ l.flatMap (fun e => bs e ++ [Sym.eE])) :
    (∃ x, y = .b x) ∨ y = .eE := by
  simp only [List.mem_flatMap, List.mem_append, List.mem_map, List.mem_singleton] at h
  obtain ⟨_, _, ⟨x, _, rfl⟩ | rfl⟩ := h
  · exact Or.inl ⟨x, rfl⟩
  · exact Or.inr rfl

theorem encY_cons (r : List (List Bool)) (rows : List (List (List Bool))) :
    encY (r :: rows) = (r.flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR]) ++ encY rows := by
  simp [encY]

theorem row_one (G : ℕ → ℕ → List Bool) (i c j : ℕ) (S : Stk → List Sym) (Yrest : List Sym)
    (hY : S .Y = encY [(List.range' i (c + 1)).map (G j)] ++ Yrest) (hC : S .CJ = bs j.bits)
    (hT : S .T = []) :
    ∃ t ≤ (encY [(List.range' i (c + 1)).map (G j)]).length + 4 * j + 7, ∃ S',
      R.Runs (.run .rowS S) (.run .rowS S') t ∧ S' .Y = Yrest ∧ S' .CJ = bs (j + 1).bits ∧ S' .T = [] ∧
      S' .Z = (encY [(List.range' (i + 1) c).map (G j)]).reverse ++ S .Z ∧
      S' .O = (bs (true :: true :: (natC j.bits ++ G j i))).reverse ++ S .O ∧
      Fr [.Y, .CJ, .T, .Z, .O] S S' := by
  set r := (List.range' (i + 1) c).map (G j) with hr
  have hY' : S .Y = (bs (G j i) ++ [Sym.eE]) ++ (r.flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR] ++ Yrest) := by
    rw [hY, List.range'_succ]; simp [encY, hr]
  obtain ⟨S1, h1, a1, a2, a3⟩ := peek .rowS (.wr true) rfl (fun _ => rfl) rfl (G j i) _ S hY'
  obtain ⟨S2, h2, b1, b2, b3, b4⟩ := wr_run true j S1 (by rw [a3 (cnt true) (by simp [cnt])]; exact hC)
    (by rw [a3 .T (by simp)]; exact hT)
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .copyE) (k := .Y) (k2 := .O) rfl (by decide)
    (fun y => [y]) (bs (G j i)) (fun y hy => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; rfl) S2
    (Sym.eE :: (r.flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR] ++ Yrest))
    (by rw [b4 .Y (by simp [cnt]), a1, hY']; simp))
  obtain ⟨S4, h4, e4⟩ := sp (q := .copyE) (S := S3) (x := .eE)
    (rest := r.flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR] ++ Yrest) rfl (by rw [e3]; simp) rfl
  obtain ⟨t5, ht5, S5, h5, c1, c2, c3⟩ := inc_run true j.bits 0 S4
    (by rw [e4, e3]; simpa [cnt] using b1) (by rw [e4, e3]; simpa using b2)
  obtain ⟨S6, h6, e6⟩ := Runs.ex (loop1 (M := R) (q := .skip) (k := .Y) (k2 := .Z) rfl (by decide)
    (fun y => [y]) (r.flatMap (fun e => bs e ++ [Sym.eE])) (fun y hy => by
      rcases mem_ent hy with ⟨x, rfl⟩ | rfl <;> rfl) S5 (Sym.eR :: Yrest)
    (by rw [c3 .Y (by simp [cnt]), e4, e3]; simp))
  obtain ⟨S7, h7, e7⟩ := sp (q := .skip) (S := S6) (x := .eR) (rest := Yrest) rfl (by rw [e6]; simp) rfl
  have z5 : S5 .Z = S .Z := by
    rw [c3 .Z (by simp [cnt]), e4, e3]; ev; rw [b4 .Z (by simp [cnt]), a3 .Z (by simp)]
  have o5 : S5 .O = (bs (G j i)).reverse ++ ((bs (natC j.bits)).reverse ++ ([Sym.b true, Sym.b true] ++ S .O)) := by
    rw [c3 .O (by simp [cnt]), e4, e3]; ev; rw [b3, a2]; simp [flatMap_single]
  refine ⟨_, ?_, S7, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7))))), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hb := bits_length_le j
    have hlen : (encY [(List.range' i (c + 1)).map (G j)]).length =
        (G j i).length + 1 + (r.flatMap (fun e => bs e ++ [Sym.eE])).length + 1 := by
      rw [List.range'_succ]; simp [encY, hr]; ring
    rw [hlen]; simp; omega
  · rw [e7, e6]; simp
  · rw [e7, e6]; ev; simp only [cnt] at c1; simp [c1, incL_bits]
  · rw [e7, e6]; ev; exact c2
  · rw [e7, e6]; ev; rw [z5]; simp [encY, hr, flatMap_single]
  · rw [e7, e6]; ev; rw [o5]; simp
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨k1, k2, k3, k4, k5⟩ := hk
    rw [e7, e6]
    simp only [pushAll_cons, pushAll_nil, Function.update_apply, k1, k4, ite_false]
    rw [c3 k (by simp [cnt, k2, k3]), e4, e3]
    simp only [pushAll_nil, Function.update_apply, k1, k5, ite_false]
    rw [b4 k (by simp [cnt, k2, k3, k5]), a3 k (by simp [k1, k5])]

theorem rows_run (G : ℕ → ℕ → List Bool) (i c : ℕ) : ∀ (k j0 : ℕ) (S : Stk → List Sym),
    S .Y = encY ((List.range' j0 k).map (fun j => (List.range' i (c + 1)).map (G j))) →
    S .CJ = bs j0.bits → S .T = [] →
    ∃ t ≤ (encY ((List.range' j0 k).map (fun j => (List.range' i (c + 1)).map (G j)))).length +
        k * (4 * (j0 + k) + 7) + 1, ∃ S',
      R.Runs (.run .rowS S) (.run (.inc false) S') t ∧ S' .Y = [] ∧ S' .CJ = bs (j0 + k).bits ∧
      S' .T = [] ∧
      S' .Z = (encY ((List.range' j0 k).map (fun j => (List.range' (i + 1) c).map (G j)))).reverse ++ S .Z ∧
      S' .O = (bs ((List.range' j0 k).flatMap (fun j => true :: true :: (natC j.bits ++ G j i)) ++
        [false])).reverse ++ S .O ∧
      Fr [.Y, .CJ, .T, .Z, .O] S S'
  | 0, j0, S, hY, hC, hT => by
    obtain ⟨S1, h1, e1⟩ := se (q := .rowS) (S := S) rfl (by simpa [encY] using hY) rfl
    refine ⟨1, by simp, S1, h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e1]; simpa [encY] using hY
    · rw [e1]; simpa using hC
    · rw [e1]; simpa using hT
    · rw [e1]; simp [encY]
    · rw [e1]; simp
    · intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      rw [e1]; simp [Function.update_apply, hk.2.2.2.2]
  | k + 1, j0, S, hY, hC, hT => by
    have hsplit : (List.range' j0 (k + 1)).map (fun j => (List.range' i (c + 1)).map (G j)) =
        (List.range' i (c + 1)).map (G j0) ::
          (List.range' (j0 + 1) k).map (fun j => (List.range' i (c + 1)).map (G j)) := by
      rw [List.range'_succ (s := j0)]; rfl
    have hsplit' : (List.range' j0 (k + 1)).map (fun j => (List.range' (i + 1) c).map (G j)) =
        (List.range' (i + 1) c).map (G j0) ::
          (List.range' (j0 + 1) k).map (fun j => (List.range' (i + 1) c).map (G j)) := by
      rw [List.range'_succ (s := j0)]; rfl
    rw [hsplit, encY_cons] at hY
    obtain ⟨t1, ht1, S1, h1, a1, a2, a3, a4, a5, a6⟩ := row_one G i c j0 S
      (encY ((List.range' (j0 + 1) k).map (fun j => (List.range' i (c + 1)).map (G j))))
      (by rw [hY]; simp [encY]) hC hT
    obtain ⟨t2, ht2, S2, h2, b1, b2, b3, b4, b5, b6⟩ := rows_run G i c k (j0 + 1) S1 a1 a2 a3
    refine ⟨t1 + t2, ?_, S2, h1.trans h2, b1, by rw [b2]; ring_nf, b3, ?_, ?_, ?_⟩
    · rw [hsplit, encY_cons]
      simp only [encY, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append] at ht1 ht2 ⊢
      have e : k * (4 * (j0 + 1 + k) + 7) + 4 * j0 + 7 ≤ (k + 1) * (4 * (j0 + (k + 1)) + 7) := by
        ring_nf; omega
      omega
    · rw [b4, a4, hsplit', encY_cons]; simp [encY]
    · rw [b5, a5, List.range'_succ (s := j0)]; simp
    · intro k' hk
      rw [b6 k' hk, a6 k' hk]

/-! ## One column, all columns -/

theorem encY_rowsAt_succ (G : ℕ → ℕ → List Bool) (i c : ℕ) : ∀ (k j0 : ℕ),
    (encY ((List.range' j0 k).map (fun j => (List.range' (i + 1) c).map (G j)))).length ≤
      (encY ((List.range' j0 k).map (fun j => (List.range' i (c + 1)).map (G j)))).length
  | 0, j0 => by simp [encY]
  | k + 1, j0 => by
    have ih := encY_rowsAt_succ G i c k (j0 + 1)
    have e1 : (List.range' j0 (k + 1)).map (fun j => (List.range' (i + 1) c).map (G j)) =
        (List.range' (i + 1) c).map (G j0) ::
          (List.range' (j0 + 1) k).map (fun j => (List.range' (i + 1) c).map (G j)) := by
      rw [List.range'_succ (s := j0)]; rfl
    have e2 : (List.range' j0 (k + 1)).map (fun j => (List.range' i (c + 1)).map (G j)) =
        (List.range' i (c + 1)).map (G j0) ::
          (List.range' (j0 + 1) k).map (fun j => (List.range' i (c + 1)).map (G j)) := by
      rw [List.range'_succ (s := j0)]; rfl
    have e3 : (List.range' i (c + 1)).map (G j0) = G j0 i :: (List.range' (i + 1) c).map (G j0) := by
      rw [List.range'_succ (s := i)]; rfl
    rw [e1, e2, encY_cons, encY_cons, e3, List.flatMap_cons]
    simp only [List.length_append] at ih ⊢
    omega

theorem col_run (G : ℕ → ℕ → List Bool) (m i c : ℕ) (hm : m ≠ 0) (S : Stk → List Sym)
    (hY : S .Y = encY (rowsAt G m i (c + 1))) (hZ : S .Z = []) (hT : S .T = []) (hI : S .CI = bs i.bits)
    (hJ : S .CJ = []) :
    ∃ t ≤ 2 * (encY (rowsAt G m i (c + 1))).length + 4 * (i + m + 3) ^ 2, ∃ S',
      R.Runs (.run .colS S) (.run .colS S') t ∧ S' .Y = encY (rowsAt G m (i + 1) c) ∧ S' .Z = [] ∧
      S' .T = [] ∧ S' .CI = bs (i + 1).bits ∧ S' .CJ = [] ∧
      S' .O = (bs (true :: true :: (natC i.bits ++ rowsOut G m i ++ [false]))).reverse ++ S .O ∧
      Fr [.Y, .Z, .T, .CI, .CJ, .O] S S' := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hY' : S .Y = (bs (G 0 i) ++ [Sym.eE]) ++
      (((List.range' (i + 1) c).map (G 0)).flatMap (fun e => bs e ++ [Sym.eE]) ++ [Sym.eR] ++
        encY ((List.range' 1 m').map (fun j => (List.range' i (c + 1)).map (G j)))) := by
    rw [hY, rowsAt, List.range'_succ (s := 0), List.map_cons, encY_cons, List.range'_succ (s := i)]; simp
  obtain ⟨S1, h1, a1, a2, a3⟩ := peek .colS (.wr false) rfl (fun _ => rfl) rfl (G 0 i) _ S hY'
  obtain ⟨S2, h2, b1, b2, b3, b4⟩ := wr_run false i S1 (by rw [a3 (cnt false) (by simp [cnt])]; exact hI)
    (by rw [a3 .T (by simp)]; exact hT)
  obtain ⟨t3, ht3, S3, h3, c1, c2, c3, c4, c5, c6⟩ := rows_run G i c (m' + 1) 0 S2
    (by rw [b4 .Y (by simp [cnt]), a1, hY]; rfl)
    (by rw [b4 .CJ (by simp [cnt]), a3 .CJ (by simp), hJ]; simp) b2
  obtain ⟨t4, ht4, S4, h4, d1, d2, d3⟩ := inc_run false i.bits 0 S3
    (by rw [c6 (cnt false) (by simp [cnt])]; exact b1) (by rw [c3]; simp)
  have y4 : S4 .Y = [] := by rw [d3 .Y (by simp [cnt]), c1]
  have z4 : S4 .Z = (encY (rowsAt G (m' + 1) (i + 1) c)).reverse := by
    rw [d3 .Z (by simp [cnt]), c4, b4 .Z (by simp [cnt]), a3 .Z (by simp), hZ]; simp [rowsAt]
  have o4 : S4 .O = (bs ((List.range' 0 (m' + 1)).flatMap (fun j => true :: true :: (natC j.bits ++ G j i)) ++
      [false])).reverse ++ ((bs (natC i.bits)).reverse ++ ([Sym.b true, Sym.b true] ++ S .O)) := by
    rw [d3 .O (by simp [cnt]), c5, b3, a2]
  have i4 : S4 .CI = bs (i + 1).bits := by
    have := d1; simp only [cnt] at this; rw [this]; simp [incL_bits]
  have cj4 : S4 .CJ = bs (0 + (m' + 1)).bits := by rw [d3 .CJ (by simp [cnt]), c2]
  obtain ⟨S5, h5, e5⟩ := Runs.ex (loop0 (M := R) (q := .clrJ) (k := .CJ) rfl (bs (0 + (m' + 1)).bits)
    (fun _ _ => rfl) S4 [] (by rw [cj4]; simp))
  obtain ⟨S6, h6, e6⟩ := se (q := .clrJ) (S := S5) rfl (by rw [e5]; simp) rfl
  obtain ⟨S7, h7, e7⟩ := Runs.ex (loop1 (M := R) (q := .back) (k := .Z) (k2 := .Y) rfl (by decide)
    (fun y => [y]) (encY (rowsAt G (m' + 1) (i + 1) c)).reverse (fun _ _ => rfl) S6 []
    (by rw [e6, e5]; ev; rw [z4]; simp))
  obtain ⟨S8, h8, e8⟩ := se (q := .back) (S := S7) rfl (by rw [e7]; simp) rfl
  refine ⟨_, ?_, S8, h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8)))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hbi := bits_length_le i
    have hbm := bits_length_le (0 + (m' + 1))
    have hE := encY_rowsAt_succ G i c (m' + 1) 0
    simp only [rowsAt] at ht3 hE ⊢
    simp only [List.length_reverse, List.length_map, List.length_append, List.length_cons,
      List.length_nil] at *
    have hsq : 4 * (m' + 1) ^ 2 + 24 * (m' + 1) + 24 * i + 36 ≤ 4 * (i + (m' + 1) + 3) ^ 2 := by nlinarith
    have hm2 : (m' + 1) * (4 * (0 + (m' + 1)) + 7) = 4 * (m' + 1) ^ 2 + 7 * (m' + 1) := by ring
    omega
  · rw [e8, e7]; ev; rw [e6, e5]; ev; rw [y4]; simp [flatMap_single, rowsAt]
  · rw [e8, e7]; ev
  · rw [e8, e7]; ev; rw [e6, e5]; ev; exact d2
  · rw [e8, e7]; ev; rw [e6, e5]; ev; exact i4
  · rw [e8, e7]; ev; rw [e6, e5]; ev
  · rw [e8, e7]; ev; rw [e6, e5]; ev; rw [o4]; simp [rowsOut]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hk
    rw [e8, e7]
    simp only [pushAll_nil, Function.update_apply, k1, k2, ite_false]
    rw [e6, e5]
    simp only [pushAll_nil, Function.update_apply, k5, ite_false]
    rw [d3 k (by simp [cnt, k3, k4]), c6 k (by simp [k1, k5, k3, k2, k6]),
      b4 k (by simp [cnt, k3, k4, k6]), a3 k (by simp [k1, k6])]

/-- All remaining columns, then the end of the matrix. -/
theorem cols_run (G : ℕ → ℕ → List Bool) (m : ℕ) : ∀ (c i : ℕ) (S : Stk → List Sym), (m = 0 → c = 0) →
    S .Y = encY (rowsAt G m i c) → S .Z = [] → S .T = [] → S .CI = bs i.bits → S .CJ = [] →
    ∃ t ≤ c * (2 * (encY (rowsAt G m i c)).length + 4 * (i + c + m + 3) ^ 2) + 1, ∃ S',
      R.Runs (.run .colS S) (.run .dOut S') t ∧
      S' .O = (bs (colsOut G m i c ++ [false])).reverse ++ S .O ∧ Fr [.Y, .Z, .T, .CI, .CJ, .O] S S'
  | 0, i, S, _, hY, _, _, _, _ => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · obtain ⟨S1, h1, e1⟩ := se (q := .colS) (S := S) (L := [(.O, [.b false])]) rfl
        (by simpa [rowsAt, encY] using hY) rfl
      refine ⟨1, by simp, S1, h1, ?_, ?_⟩
      · rw [e1]; simp [colsOut]
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        rw [e1]; simp [Function.update_apply, hk.2.2.2.2.2]
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨S1, h1, e1⟩ := sp (q := .colS) (S := S) (x := .eR)
        (rest := encY ((List.range' 1 m').map (fun j => (List.range' i 0).map (G j))))
        (L := [(.O, [.b false])]) rfl (by rw [hY, rowsAt, List.range'_succ (s := 0)]; simp [encY]) rfl
      refine ⟨1, by simp, S1, h1, ?_, ?_⟩
      · rw [e1]; simp [colsOut]
      · intro k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
        rw [e1]; simp [Function.update_apply, hk.1, hk.2.2.2.2.2]
  | c + 1, i, S, hmc, hY, hZ, hT, hI, hJ => by
    have hm : m ≠ 0 := fun h => by simpa using hmc h
    obtain ⟨t1, ht1, S1, h1, a1, a2, a3, a4, a5, a6, a7⟩ := col_run G m i c hm S hY hZ hT hI hJ
    obtain ⟨t2, ht2, S2, h2, b1, b2⟩ := cols_run G m c (i + 1) S1 (fun h => absurd h hm) a1 a2 a3 a4 a5
    refine ⟨t1 + t2, ?_, S2, h1.trans h2, ?_, ?_⟩
    · have hE : (encY (rowsAt G m (i + 1) c)).length ≤ (encY (rowsAt G m i (c + 1))).length :=
        encY_rowsAt_succ G i c m 0
      have h3 : (i + 1 + c + m + 3) ^ 2 = (i + (c + 1) + m + 3) ^ 2 := by ring
      have h4 : (i + m + 3) ^ 2 ≤ (i + (c + 1) + m + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      rw [h3] at ht2
      have h5 : c * (2 * (encY (rowsAt G m (i + 1) c)).length + 4 * (i + (c + 1) + m + 3) ^ 2) ≤
          c * (2 * (encY (rowsAt G m i (c + 1))).length + 4 * (i + (c + 1) + m + 3) ^ 2) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    · rw [b1, a6]; simp [colsOut, List.range'_succ]
    · intro k hk
      rw [b2 k hk, a7 k hk]

/-! ## The output -/

theorem fin_run (W Dl : List Bool) (S : Stk → List Sym) (hD : S .D = (bs Dl).reverse)
    (hO : S .O = (bs W).reverse) (hout : S .out = []) :
    ∃ S', R.Runs (.run .dOut S) (.done S') (Dl.length + W.length + 2) ∧ S' .out = bs (W ++ Dl) := by
  obtain ⟨S1, h1, e1⟩ := Runs.ex (loop1 (M := R) (q := .dOut) (k := .D) (k2 := .out) rfl (by decide)
    (fun y => [y]) (bs Dl.reverse) (fun y hy => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; rfl) S []
    (by rw [hD]; simp))
  obtain ⟨S2, h2, e2⟩ := se (q := .dOut) (S := S1) rfl (by rw [e1]; simp) rfl
  obtain ⟨S3, h3, e3⟩ := Runs.ex (loop1 (M := R) (q := .oOut) (k := .O) (k2 := .out) rfl (by decide)
    (fun y => [y]) (bs W.reverse) (fun y hy => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hy; rfl) S2 []
    (by rw [e2, e1]; ev; rw [hO]; simp))
  have h4 := step_empty_halt (M := R) (q := .oOut) (k := .O) (S := S3) rfl (by rw [e3]; simp) rfl
  refine ⟨S3, (h1.trans (h2.trans (h3.trans h4))).cast (by simp; ring), ?_⟩
  rw [e3, e2, e1]
  simp [flatMap_single, hout]

end InXd
end Machine4
