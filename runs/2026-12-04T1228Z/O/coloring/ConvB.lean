import Closure.StackMachine
import Closure.StackMachines
import Closure.TM2Keep
import Readings.indepsets

/-!
# Reader B's colouring and graph codes to the checker's format (O105 reader B's colouring reading)

After `TM2Keep.keep A` the word is `enc a ++ [false, false] ++ y`, where `y = G.encode` (reader B: `encNat n` then
the adjacency matrix row by row) and `a` is the solver's answer (for a correct solver, reader B's
`encodeColoring col`, the concatenated `encNat (col v)`). `convB c` rewrites it into
`enc (matrix) ++ [false, false] ++ onehot`, the input format of `ColorModel.chk c`:

* the answer's bits are decoded, code by code, by a finite-state decoder (`dstep`): `encNat k` with `k < c`
  becomes the one-hot block of `k`; anything else stops the decoding (only the graph part matters for
  soundness, `convB_graph`, for every answer);
* the header `encNat n` is skipped with a counter stack;
* the matrix is copied, then everything is written out in the swapped order.

One stack machine (`Fin 5` stacks: input, decoded blocks, counter, matrix, output), linear time.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace ColorConvB

/-- One-hot block of a colour (reader A's per-vertex code). -/
def onehot {c : ℕ} (k : Fin c) : List Bool := (List.finRange c).map fun j => decide (k = j)

/-- Decoder states: `ones s` (leading ones read), `bits r i v` (`r` bits left, `i` read, value so far `v`), `bad`. -/
inductive D (c : ℕ)
  | ones (s : Fin (Nat.size c + 1))
  | bits (r i : Fin (Nat.size c + 1)) (v : Fin c)
  | bad
  deriving DecidableEq, Fintype

variable {c : ℕ} [NeZero c]

/-- One decoder step: next state and the (reversed) block to push. -/
def dstep : D c → Bool → D c × List Bool
  | .ones s, true =>
    if h : s.val + 1 ≤ Nat.size c then (.ones ⟨s.val + 1, by omega⟩, []) else (.bad, [])
  | .ones s, false =>
    if s.val = 0 then (.ones 0, (onehot (0 : Fin c)).reverse) else (.bits s 0 0, [])
  | .bits r i v, b =>
    if h : v.val + (if b then 2 ^ i.val else 0) < c then
      if r.val ≤ 1 then (.ones 0, (onehot (⟨_, h⟩ : Fin c)).reverse)
      else if h2 : i.val + 1 ≤ Nat.size c then
        (.bits ⟨r.val - 1, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨_, h⟩, [])
      else (.bad, [])
    else (.bad, [])
  | .bad, _ => (.bad, [])

/-- Phase 1 as a function: the decoded blocks (as pushed, latest first) and the rest after the marker. -/
def ph1 : D c → List Bool → List Bool × List Bool
  | d, true :: b :: r => ((ph1 (dstep d b).1 r).1 ++ (dstep d b).2, (ph1 (dstep d b).1 r).2)
  | _, false :: _ :: r => ([], r)
  | _, _ => ([], [])

/-- Header skipping: count leading ones, then drop that many bits after the zero. -/
def hdrF : ℕ → List Bool → List Bool
  | n, true :: r => hdrF (n + 1) r
  | n, false :: r => r.drop n
  | _, [] => []

/-- **The conversion.** -/
def convB (c : ℕ) [NeZero c] (u : List Bool) : List Bool :=
  TM2Keep.enc (hdrF 0 (ph1 (c := c) (.ones 0) u).2) ++ [false, false] ++ (ph1 (c := c) (.ones 0) u).1.reverse

/-! ## The machine -/

inductive Q (c : ℕ)
  | rP (d : D c) | rB (d : D c) | rM | hd | sC | sI | cp | pS | pT
  deriving DecidableEq, Fintype

abbrev E : Fin 5 → List Bool := ![[], [], [], [], []]

variable (c) in
@[simp] def spec : Spec (Fin 5) (Q c) where
  rd q := match q with
    | .rP _ | .rB _ | .rM | .hd | .sI | .cp => some 0
    | .sC => some 2
    | .pS => some 1
    | .pT => some 3
  δ q o := match q, o with
    | .rP d, some true => some (.rB d, E)
    | .rP _, some false => some (.rM, E)
    | .rP _, none => some (.hd, E)
    | .rB d, some b => some (.rP (dstep d b).1, ![[], (dstep d b).2, [], [], []])
    | .rB _, none => some (.hd, E)
    | .rM, _ => some (.hd, E)
    | .hd, some true => some (.hd, ![[], [], [true], [], []])
    | .hd, some false => some (.sC, E)
    | .hd, none => some (.sC, E)
    | .sC, some _ => some (.sI, E)
    | .sC, none => some (.cp, E)
    | .sI, _ => some (.sC, E)
    | .cp, some b => some (.cp, ![[], [], [], [b], []])
    | .cp, none => some (.pS, E)
    | .pS, some b => some (.pS, ![[], [], [], [], [b]])
    | .pS, none => some (.pT, ![[], [], [], [], [false, false]])
    | .pT, some b => some (.pT, ![[], [], [], [], [true, b]])
    | .pT, none => none

theorem ph1_run : ∀ (d : D c) (u S : List Bool), ∃ t ≤ u.length + 2,
    Runs (spec c) (.run (.rP d) ![u, S, [], [], []]) (.run .hd ![(ph1 d u).2, (ph1 d u).1 ++ S, [], [], []]) t
  | d, true :: b :: r, S => by
    have h1 : Runs (spec c) (.run (.rP d) ![true :: b :: r, S, [], [], []])
        (.run (.rP (dstep d b).1) ![r, (dstep d b).2 ++ S, [], [], []]) 2 := by
      have a1 : Runs (spec c) (.run (.rP d) ![true :: b :: r, S, [], [], []])
          (.run (.rB d) ![b :: r, S, [], [], []]) 1 := by sm_step
      have a2 : Runs (spec c) (.run (.rB d) ![b :: r, S, [], [], []])
          (.run (.rP (dstep d b).1) ![r, (dstep d b).2 ++ S, [], [], []]) 1 := by sm_step
      exact a1.trans a2
    obtain ⟨t, ht, h2⟩ := ph1_run (dstep d b).1 r ((dstep d b).2 ++ S)
    refine ⟨2 + t, by simp at ht ⊢; omega, ?_⟩
    simpa [ph1, List.append_assoc] using h1.trans h2
  | d, [true], S => by
    have a1 : Runs (spec c) (.run (.rP d) ![[true], S, [], [], []])
        (.run (.rB d) ![[], S, [], [], []]) 1 := by sm_step
    have a2 : Runs (spec c) (.run (.rB d) ![[], S, [], [], []])
        (.run .hd ![[], S, [], [], []]) 1 := by sm_step
    exact ⟨2, by simp, by simpa [ph1] using a1.trans a2⟩
  | d, false :: b :: r, S => by
    have a1 : Runs (spec c) (.run (.rP d) ![false :: b :: r, S, [], [], []])
        (.run .rM ![b :: r, S, [], [], []]) 1 := by sm_step
    have a2 : Runs (spec c) (.run .rM ![b :: r, S, [], [], []])
        (.run .hd ![r, S, [], [], []]) 1 := by sm_step
    exact ⟨2, by simp, by simpa [ph1] using a1.trans a2⟩
  | d, [false], S => by
    have a1 : Runs (spec c) (.run (.rP d) ![[false], S, [], [], []])
        (.run .rM ![[], S, [], [], []]) 1 := by sm_step
    have a2 : Runs (spec c) (.run .rM ![[], S, [], [], []])
        (.run .hd ![[], S, [], [], []]) 1 := by sm_step
    exact ⟨2, by simp, by simpa [ph1] using a1.trans a2⟩
  | d, [], S => by
    have a1 : Runs (spec c) (.run (.rP d) ![[], S, [], [], []])
        (.run .hd ![[], S, [], [], []]) 1 := by sm_step
    exact ⟨1, by simp, by simpa [ph1] using a1⟩

theorem ph1_snd_le : ∀ (d : D c) (u : List Bool), (ph1 d u).2.length ≤ u.length
  | d, true :: b :: r => by have := ph1_snd_le (dstep d b).1 r; simp [ph1]; omega
  | d, false :: b :: r => by simp [ph1] <;> omega
  | d, [true] => by simp [ph1]
  | d, [false] => by simp [ph1]
  | d, [] => by simp [ph1]

theorem dstep_len (d : D c) (b : Bool) : (dstep d b).2.length ≤ c := by
  cases d <;> cases b <;> simp only [dstep] <;> (try split_ifs) <;> simp [onehot]

theorem ph1_fst_le : ∀ (d : D c) (u : List Bool), (ph1 d u).1.length ≤ c * u.length
  | d, true :: b :: r => by
    have := ph1_snd_le (dstep d b).1 r
    have h1 := ph1_fst_le (dstep d b).1 r
    have h2 := dstep_len d b
    simp only [ph1, List.length_append, List.length_cons]
    nlinarith
  | d, false :: b :: r => by simp [ph1]
  | d, [true] => by simp [ph1]
  | d, [false] => by simp [ph1]
  | d, [] => by simp [ph1]

/-- Skip phase: pop the counter, pop one input bit, repeat. -/
theorem skip_run (S : List Bool) : ∀ (n : ℕ) (r : List Bool),
    Runs (spec c) (.run .sC ![r, S, List.replicate n true, [], []]) (.run .cp ![r.drop n, S, [], [], []])
      (2 * n + 1)
  | 0, r => by sm_step
  | n + 1, [] => by
    have a1 : Runs (spec c) (.run .sC ![[], S, List.replicate (n + 1) true, [], []])
        (.run .sI ![[], S, List.replicate n true, [], []]) 1 := by sm_step
    have a2 : Runs (spec c) (.run .sI ![[], S, List.replicate n true, [], []])
        (.run .sC ![[], S, List.replicate n true, [], []]) 1 := by sm_step
    have := (a1.trans a2).trans (skip_run S n [])
    have e : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by ring
    simpa using this.cast e
  | n + 1, b :: r => by
    have a1 : Runs (spec c) (.run .sC ![b :: r, S, List.replicate (n + 1) true, [], []])
        (.run .sI ![b :: r, S, List.replicate n true, [], []]) 1 := by sm_step
    have a2 : Runs (spec c) (.run .sI ![b :: r, S, List.replicate n true, [], []])
        (.run .sC ![r, S, List.replicate n true, [], []]) 1 := by sm_step
    have := (a1.trans a2).trans (skip_run S n r)
    have e : 1 + 1 + (2 * n + 1) = 2 * (n + 1) + 1 := by ring
    simpa using this.cast e

/-- Header phase. -/
theorem hd_run (S : List Bool) : ∀ (n : ℕ) (r : List Bool), ∃ t ≤ 3 * r.length + 2 * n + 2,
    Runs (spec c) (.run .hd ![r, S, List.replicate n true, [], []])
      (.run .cp ![hdrF n r, S, [], [], []]) t
  | n, true :: r => by
    have a1 : Runs (spec c) (.run .hd ![true :: r, S, List.replicate n true, [], []])
        (.run .hd ![r, S, List.replicate (n + 1) true, [], []]) 1 := by
      sm_step
    obtain ⟨t, ht, h2⟩ := hd_run S (n + 1) r
    refine ⟨1 + t, by simp at ht ⊢; omega, by simpa [hdrF] using a1.trans h2⟩
  | n, false :: r => by
    have a1 : Runs (spec c) (.run .hd ![false :: r, S, List.replicate n true, [], []])
        (.run .sC ![r, S, List.replicate n true, [], []]) 1 := by sm_step
    refine ⟨1 + (2 * n + 1), by simp; omega, by simpa [hdrF] using a1.trans (skip_run S n r)⟩
  | n, [] => by
    have a1 : Runs (spec c) (.run .hd ![[], S, List.replicate n true, [], []])
        (.run .sC ![[], S, List.replicate n true, [], []]) 1 := by sm_step
    refine ⟨1 + (2 * n + 1), by simp; omega, by simpa [hdrF] using a1.trans (skip_run S n [])⟩

theorem cp_run (S : List Bool) : ∀ (r T : List Bool),
    Runs (spec c) (.run .cp ![r, S, [], T, []]) (.run .pS ![[], S, [], r.reverse ++ T, []]) (r.length + 1)
  | [], T => by sm_step
  | b :: r, T => by
    have a1 : Runs (spec c) (.run .cp ![b :: r, S, [], T, []]) (.run .cp ![r, S, [], b :: T, []]) 1 := by
      sm_step
    simpa [Nat.add_comm] using a1.trans (cp_run S r (b :: T))

theorem pS_run (T : List Bool) : ∀ (S O : List Bool),
    Runs (spec c) (.run .pS ![[], S, [], T, O]) (.run .pT ![[], [], [], T, false :: false :: (S.reverse ++ O)])
      (S.length + 1)
  | [], O => by sm_step
  | b :: S, O => by
    have a1 : Runs (spec c) (.run .pS ![[], b :: S, [], T, O]) (.run .pS ![[], S, [], T, b :: O]) 1 := by
      sm_step
    simpa [Nat.add_comm] using a1.trans (pS_run T S (b :: O))

theorem pT_run : ∀ (T O : List Bool),
    Runs (spec c) (.run .pT ![[], [], [], T, O]) (.done ![[], [], [], [], TM2Keep.enc T.reverse ++ O])
      (T.length + 1)
  | [], O => by sm_step; simp [TM2Keep.enc]
  | b :: T, O => by
    have a1 : Runs (spec c) (.run .pT ![[], [], [], b :: T, O]) (.run .pT ![[], [], [], T, true :: b :: O]) 1 := by
      sm_step
    have := a1.trans (pT_run T (true :: b :: O))
    simpa [Nat.add_comm, TM2Keep.enc, List.flatMap_append] using this

theorem hdrF_le : ∀ (n : ℕ) (r : List Bool), (hdrF n r).length ≤ r.length
  | n, true :: r => by have := hdrF_le (n + 1) r; simp [hdrF]; omega
  | n, false :: r => by simp [hdrF]; omega
  | n, [] => by simp [hdrF]

variable (c) in
/-- **The conversion is a polynomial-time TM2 computation** (linear time). -/
noncomputable def computable : Turing.TM2ComputableInPolyTime (id : List Bool → List Bool)
    (id : List Bool → List Bool) (convB c) :=
  StackMachine.computable (spec c) (.rP (.ones 0)) 0 4 (convB c)
    (Polynomial.C (c + 6) * Polynomial.X + 7) fun u => by
    obtain ⟨t1, ht1, h1⟩ := ph1_run (c := c) (.ones 0) u []
    obtain ⟨t2, ht2, h2⟩ := hd_run (c := c) ((ph1 (c := c) (.ones 0) u).1 ++ []) 0 (ph1 (c := c) (.ones 0) u).2
    have h3 := cp_run (c := c) ((ph1 (c := c) (.ones 0) u).1 ++ []) (hdrF 0 (ph1 (c := c) (.ones 0) u).2) []
    have h4 := pS_run (c := c) ((hdrF 0 (ph1 (c := c) (.ones 0) u).2).reverse ++ [])
      ((ph1 (c := c) (.ones 0) u).1 ++ []) []
    have h5 := pT_run (c := c) ((hdrF 0 (ph1 (c := c) (.ones 0) u).2).reverse ++ [])
      (false :: false :: (((ph1 (c := c) (.ones 0) u).1 ++ []).reverse ++ []))
    have l1 := ph1_snd_le (c := c) (.ones 0) u
    have l2 := ph1_fst_le (c := c) (.ones 0) u
    have l3 := hdrF_le 0 (ph1 (c := c) (.ones 0) u).2
    have hall := (((h1.trans (by simpa using h2)).trans h3).trans h4).trans h5
    refine ⟨t1 + t2 + ((hdrF 0 (ph1 (c := c) (.ones 0) u).2).length + 1) +
      (((ph1 (c := c) (.ones 0) u).1 ++ []).length + 1) +
      (((hdrF 0 (ph1 (c := c) (.ones 0) u).2).reverse ++ []).length + 1), ?_, ?_⟩
    rotate_left
    · rw [upd5, upd5']
      simpa [convB, List.append_assoc] using hall
    · simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_ofNat, List.length_reverse, List.length_append, List.length_nil, add_zero]
      simp at ht2
      push_cast
      nlinarith

/-! ## What the conversion does on reader B's codes -/

/-- The decoder over a whole bit list: blocks pushed (latest first) and the final state. -/
def dacc : D c → List Bool → List Bool
  | _, [] => []
  | d, b :: x => dacc (dstep d b).1 x ++ (dstep d b).2

def dfin : D c → List Bool → D c
  | d, [] => d
  | d, b :: x => dfin (dstep d b).1 x

theorem ph1_enc (y : List Bool) : ∀ (d : D c) (x : List Bool),
    ph1 d (TM2Keep.enc x ++ [false, false] ++ y) = (dacc d x, y)
  | d, [] => by simp [TM2Keep.enc, ph1, dacc]
  | d, b :: x => by
    have := ph1_enc y (dstep d b).1 x
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at this ⊢
    rw [ph1, this]; rfl

theorem dacc_append : ∀ (d : D c) (x z : List Bool), dacc d (x ++ z) = dacc (dfin d x) z ++ dacc d x
  | d, [], z => by simp [dacc, dfin]
  | d, b :: x, z => by simp [dacc, dfin, dacc_append _ x z]

theorem dfin_append : ∀ (d : D c) (x z : List Bool), dfin d (x ++ z) = dfin (dfin d x) z
  | d, [], z => rfl
  | d, b :: x, z => dfin_append _ x z

theorem hdrF_rep : ∀ (s k : ℕ) (r : List Bool), hdrF k (List.replicate s true ++ false :: r) = r.drop (k + s)
  | 0, k, r => by simp [hdrF]
  | s + 1, k, r => by
    rw [List.replicate_succ, List.cons_append, hdrF, hdrF_rep s (k + 1) r]; congr 1; omega

theorem matrix_eq (G : ReaderB.NGraph) :
    (List.ofFn fun i : Fin G.n => List.ofFn fun j : Fin G.n => G.adj i j).flatten =
      ReaderA.encodeGraph G.toSimpleGraph := by
  classical
  simp only [ReaderA.encodeGraph, List.ofFn_eq_map, List.flatMap, ReaderB.NGraph.toSimpleGraph]
  congr 1
  apply List.map_congr_left; intro i _; apply List.map_congr_left; intro j _
  have key : ∀ inst : Decidable (G.adj i j = true), G.adj i j = @decide _ inst := by
    intro inst; cases inst with
    | isFalse h => simpa using h
    | isTrue h => simpa using h
  exact key _

theorem hdrF_encode (G : ReaderB.NGraph) : hdrF 0 G.encode = ReaderA.encodeGraph G.toSimpleGraph := by
  rw [ReaderB.NGraph.encode, ReaderB.encNat, List.append_assoc, List.cons_append, hdrF_rep,
    ← Nat.size_eq_bits_len, zero_add, List.drop_left, matrix_eq]

/-- **Soundness side: whatever the answer `a`, the graph part comes out as reader A's matrix of `G`.** -/
theorem convB_graph (c : ℕ) [NeZero c] (a : List Bool) (G : ReaderB.NGraph) :
    ∃ w', convB c (TM2Keep.enc a ++ [false, false] ++ G.encode) =
      TM2Keep.enc (ReaderA.encodeGraph G.toSimpleGraph) ++ [false, false] ++ w' :=
  ⟨_, by rw [convB, ph1_enc, hdrF_encode]⟩

/-- Binary value, least significant bit first. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * val l

theorem val_bits (k : ℕ) : val k.bits = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp [val]
      · rw [Nat.bit0_bits m (by omega)]; simp [val, ih m (by omega)]
    · rw [Nat.bit1_bits]; simp [val, ih m (by omega)]; ring

theorem ones_run : ∀ (m : ℕ) (j : Fin (Nat.size c + 1)) (h : j.val + m ≤ Nat.size c),
    dfin (.ones j) (List.replicate m true) = .ones ⟨j.val + m, by omega⟩ ∧
      dacc (D.ones j) (List.replicate m true) = []
  | 0, j, h => by simp [dfin, dacc]
  | m + 1, j, h => by
    have h1 : j.val + 1 ≤ Nat.size c := by omega
    have := ones_run m ⟨j.val + 1, by omega⟩ (by simp; omega)
    simp only [List.replicate_succ, dfin, dacc, dstep, h1, dite_true] at this ⊢
    refine ⟨this.1.trans (by congr 1; ext; simp; omega), by simp [this.2]⟩

theorem bits_run : ∀ (l : List Bool) (r i : Fin (Nat.size c + 1)) (v : Fin c), l ≠ [] → r.val = l.length →
    i.val + r.val ≤ Nat.size c → (h : v.val + 2 ^ i.val * val l < c) →
    dfin (.bits r i v) l = .ones 0 ∧ dacc (.bits r i v) l = (onehot (⟨_, h⟩ : Fin c)).reverse
  | [], r, i, v, hl, _, _, _ => absurd rfl hl
  | [b], r, i, v, _, hr, hi, h => by
    have hlt : v.val + (if b then 2 ^ i.val else 0) < c := by cases b <;> simp [val] at h ⊢ <;> omega
    have hr1 : r.val ≤ 1 := by simp at hr; omega
    simp only [dfin, dacc, dstep, hlt, hr1, dite_true, if_true, List.nil_append]
    refine ⟨by trivial, ?_⟩
    congr 3; cases b <;> simp [val]
  | b :: b' :: l, r, i, v, _, hr, hi, h => by
    have hlt : v.val + (if b then 2 ^ i.val else 0) < c := by
      have : v.val + (if b then 2 ^ i.val else 0) ≤ v.val + 2 ^ i.val * val (b :: b' :: l) := by
        cases b <;> simp [val] <;> nlinarith [Nat.one_le_two_pow (n := i.val)]
      omega
    have hr1 : ¬ r.val ≤ 1 := by simp at hr; omega
    have hi1 : i.val + 1 ≤ Nat.size c := by simp at hr; omega
    have h' : (v.val + (if b then 2 ^ i.val else 0)) + 2 ^ (i.val + 1) * val (b' :: l) < c := by
      have : (v.val + (if b then 2 ^ i.val else 0)) + 2 ^ (i.val + 1) * val (b' :: l) =
          v.val + 2 ^ i.val * val (b :: b' :: l) := by cases b <;> simp [val, pow_succ] <;> ring
      omega
    have := bits_run (b' :: l) ⟨r.val - 1, by omega⟩ ⟨i.val + 1, by omega⟩ ⟨_, hlt⟩ (by simp)
      (by simp at hr ⊢; omega) (by simp at hr ⊢; omega) h'
    simp only [dfin, dacc, dstep, hlt, hr1, hi1, dite_true, if_false, List.append_nil] at this ⊢
    refine ⟨this.1, this.2.trans ?_⟩
    congr 3
    cases b <;> simp [val, pow_succ] <;> ring

theorem code_run (k : Fin c) :
    dfin (c := c) (.ones 0) (ReaderB.encNat k.val) = .ones 0 ∧
      dacc (c := c) (D.ones 0) (ReaderB.encNat k.val) = (onehot k).reverse := by
  have hs : Nat.size k.val ≤ Nat.size c := Nat.size_le_size k.isLt.le
  obtain ⟨o1, o2⟩ := ones_run (c := c) (Nat.size k.val) 0 (by simpa using hs)
  rw [ReaderB.encNat, dfin_append, dacc_append, o1, o2, List.append_nil]
  rcases Nat.eq_zero_or_pos k.val with hk | hk
  · have : k = 0 := Fin.ext (by simpa using hk)
    subst this
    simp [dfin, dacc, dstep]
  · have hsz : Nat.size k.val ≠ 0 := by rw [Ne, Nat.size_eq_zero]; omega
    have hb : k.val.bits ≠ [] := by
      rw [Ne, ← List.length_eq_zero_iff, Nat.size_eq_bits_len]; exact hsz
    have hz : ((0 : Fin c).val) + 2 ^ (0 : Fin (Nat.size c + 1)).val * val k.val.bits < c := by
      simp [val_bits]
    have := bits_run (c := c) k.val.bits ⟨Nat.size k.val, by omega⟩ 0 0 hb
      (by simp [Nat.size_eq_bits_len]) (by simpa using hs) hz
    simp only [dfin, dacc, dstep, Fin.val_zero, zero_add, hsz, if_false] at this ⊢
    refine ⟨this.1, ?_⟩
    rw [List.append_nil, this.2]
    simp [val_bits]

theorem dacc_colors : ∀ ks : List (Fin c),
    dfin (c := c) (.ones 0) (ks.map fun k => ReaderB.encNat k.val).flatten = .ones 0 ∧
      dacc (c := c) (D.ones 0) (ks.map fun k => ReaderB.encNat k.val).flatten = (ks.flatMap onehot).reverse
  | [] => by simp [dfin, dacc]
  | k :: ks => by
    obtain ⟨h1, h2⟩ := dacc_colors ks
    obtain ⟨c1, c2⟩ := code_run k
    simp only [List.map_cons, List.flatten_cons, List.flatMap_cons, List.reverse_append]
    rw [dfin_append, dacc_append, c1, h1, h2, c2]
    exact ⟨rfl, rfl⟩

/-- **Completeness side: a correct reader-B answer becomes reader A's one-hot colouring.** -/
theorem convB_coloring (c : ℕ) [NeZero c] (G : ReaderB.NGraph) (col : Fin G.n → Fin c) :
    convB c (TM2Keep.enc (ReaderB.encodeColoring col) ++ [false, false] ++ G.encode) =
      TM2Keep.enc (ReaderA.encodeGraph G.toSimpleGraph) ++ [false, false] ++ ReaderA.encodeColoring col := by
  have e : ReaderB.encodeColoring col = ((List.ofFn col).map fun k => ReaderB.encNat k.val).flatten := by
    simp [ReaderB.encodeColoring, List.map_ofFn, Function.comp_def]
  rw [convB, ph1_enc, hdrF_encode, e, (dacc_colors (c := c) (List.ofFn col)).2, List.reverse_reverse]
  simp [ReaderA.encodeColoring, onehot, List.ofFn_eq_map, List.flatMap_map]

end ColorConvB

#print axioms ColorConvB.computable
#print axioms ColorConvB.convB_graph
#print axioms ColorConvB.convB_coloring
