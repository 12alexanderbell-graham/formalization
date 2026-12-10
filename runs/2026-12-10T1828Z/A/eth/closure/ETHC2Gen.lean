import Closure.StackMachines

/-!
# Generated clauses for reader C's Theorem 2 closure (run 2026-12-10T1828Z)

`genTM` maps `1110 1^(n+4) 0 rest` to `1110 1^(n+4) 0 rest genBits n` within
`1000 (n+1)² + 4 |rest| + 1000` steps, where `genBits n` is the frozen encoding (width
`Nat.size (n+4) + 1` per position) of four unit clauses (slots `n+1 … n+4`, two empty positions each)
followed by the `n` clauses `(slot i+1, slot n+1, empty)`, `i < n`.

Stacks (`Fin 8`): 0 In, 1 R (output reversed), 2 B (binary counter `Nat.bits (n+4)`, then consumed),
3 U (unary `n+4`), 4 V (running fixed-width counter), 5 N (fixed-width counter, `n+1`), 6 W
(scratch), 7 Out. The fixed-width counters are walked LSB first by one generic state family `Wk`
(emit the bit / a zero / nothing to R, push the streamed increment to W) and restored from W by `Rs`.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC2Gen

/-- The `w` low bits of `v`, least significant first. -/
def bf (w v : ℕ) : List Bool := (List.range w).map v.testBit

/-- The generated clauses: four unit clauses (slot values for n+1 … n+4) with two empty positions each, then for
each i < n the clause (slot i+1, slot n+1, empty). Every position is `Nat.size (n+4) + 1` bits, lowest first; a
literal position is `false :: bf S v`. -/
def genBits (n : ℕ) : List Bool :=
  (List.range 4).flatMap (fun j => (false :: bf (Nat.size (n + 4)) (n + j + 1)) ++
      List.replicate (Nat.size (n + 4) + 1) false ++ List.replicate (Nat.size (n + 4) + 1) false) ++
  (List.range n).flatMap (fun i => (false :: bf (Nat.size (n + 4)) (i + 1)) ++
      (false :: bf (Nat.size (n + 4)) (n + 1)) ++ List.replicate (Nat.size (n + 4) + 1) false)

/-! ## Bit facts -/

/-- Streaming increment by `cy` (LSB first, fixed width, carry out dropped). -/
def incStream : Bool → List Bool → List Bool
  | _, [] => []
  | cy, b :: bs => xor cy b :: incStream (cy && b) bs

theorem incStream_length : ∀ (cy : Bool) (x : List Bool), (incStream cy x).length = x.length
  | _, [] => rfl
  | cy, b :: bs => by simp [incStream, incStream_length _ bs]

theorem incStream_false : ∀ x : List Bool, incStream false x = x
  | [] => rfl
  | b :: bs => by simp [incStream, incStream_false bs]

theorem bf_succ (s v : ℕ) : bf (s + 1) v = v.testBit 0 :: bf s (v / 2) := by
  simp only [bf, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  simp [Nat.testBit_add_one]

theorem incStream_bf : ∀ (s : ℕ) (cy : Bool) (v : ℕ),
    incStream cy (bf s v) = bf s (v + cy.toNat)
  | 0, cy, v => by simp [bf, incStream]
  | s + 1, cy, v => by
    rw [bf_succ, bf_succ, incStream, incStream_bf s]
    have k1 : (v + cy.toNat) / 2 = v / 2 + (cy && v.testBit 0).toNat := by
      cases cy <;> rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega
    have k2 : (v + cy.toNat).testBit 0 = xor cy (v.testBit 0) := by
      cases cy <;> rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega
    rw [k1, k2]

theorem bf_length (s v : ℕ) : (bf s v).length = s := by simp [bf]

theorem bf_zero (s : ℕ) : bf s 0 = List.replicate s false := by
  rw [List.eq_replicate_iff]; simp [bf]

/-! ## The machine -/

inductive Src | B | V | N
  deriving DecidableEq

instance : Fintype Src := ⟨{.B, .V, .N}, fun x => by cases x <;> simp⟩

inductive Em | bit | zero | skip
  deriving DecidableEq

instance : Fintype Em := ⟨{.bit, .zero, .skip}, fun x => by cases x <;> simp⟩

@[simp] def Src.idx : Src → Fin 8
  | .B => 2
  | .V => 4
  | .N => 5

@[simp] def Src.push : Src → Bool → Fin 8 → List Bool
  | .B, b => ![[], [], [b], [], [], [], [], []]
  | .V, b => ![[], [], [], [], [b], [], [], []]
  | .N, b => ![[], [], [], [], [], [b], [], []]

@[simp] def emb : Em → Bool → List Bool
  | .bit, b => [b]
  | .zero, _ => [false]
  | .skip, _ => []

inductive Ret | hdr | iN | iI | u (j : Fin 4) (c : Bool) | nx (j : Fin 4) | rst | t1 | t2 | t3
  deriving DecidableEq, Fintype

inductive GQ
  | Hc (k : Fin 4) | H | Inc | C | Z | D (k : Fin 3) | I | P (j : Fin 4) | E (j : Fin 4) (c : Bool)
  | Nx (j : Fin 4) | DI | T | T1 | T2 | ClV | ClN | Fl
  | Wk (s : Src) (e : Em) (z cy : Bool) (r : Ret) | Rs (s : Src) (r : Ret)
  deriving DecidableEq, Fintype

@[simp] def Ret.tgt : Ret → GQ
  | .hdr => .H
  | .iN => .Wk .N .skip false true .iI
  | .iI => .I
  | .u j c => .E j c
  | .nx j => .Nx j
  | .rst => .DI
  | .t1 => .T1
  | .t2 => .T2
  | .t3 => .T

@[simp] def nil8 : Fin 8 → List Bool := ![[], [], [], [], [], [], [], []]

@[simp] def gspec : Spec (Fin 8) GQ where
  rd q := match q with
    | .Hc _ => some 0
    | .H => some 0
    | .Inc => some 2
    | .C => some 0
    | .Z => some 2
    | .D _ => some 3
    | .I => some 3
    | .P _ => none
    | .E _ _ => none
    | .Nx _ => none
    | .DI => some 0
    | .T => some 0
    | .T1 => none
    | .T2 => none
    | .ClV => some 4
    | .ClN => some 5
    | .Fl => some 1
    | .Wk s _ _ _ _ => some s.idx
    | .Rs _ _ => some 6
  δ q o := match q, o with
    | .Hc k, some b => some (if k = 3 then .H else .Hc (k + 1), ![[], [b], [], [], [], [], [], []])
    | .Hc _, none => none
    | .H, some true => some (.Inc, ![[], [true], [], [true], [], [], [], []])
    | .H, _ => some (.C, ![[], [false], [], [], [], [], [], []])
    | .Inc, some true => some (.Inc, ![[], [], [], [], [], [], [false], []])
    | .Inc, _ => some (.Rs .B .hdr, ![[], [], [true], [], [], [], [], []])
    | .C, some b => some (.C, ![[], [b], [], [], [], [], [], []])
    | .C, none => some (.Z, nil8)
    | .Z, some _ => some (.Z, ![[], [], [], [], [false], [false], [], []])
    | .Z, none => some (.D 0, nil8)
    | .D k, _ => some (if k = 2 then .I else .D (k + 1), nil8)
    | .I, some _ => some (.Wk .V .skip false true .iN, ![[true], [], [], [], [], [], [], []])
    | .I, none => some (.P 0, nil8)
    | .P j, _ => some (.Wk .V .bit false true (.u j false), ![[], [false], [], [], [], [], [], []])
    | .E j c, _ => some (.Wk .V .zero false false (if c then .nx j else .u j true),
        ![[], [false], [], [], [], [], [], []])
    | .Nx j, _ => some (if j = 3 then .Wk .V .skip true true .rst else .P (j + 1), nil8)
    | .DI, _ => some (.T, nil8)
    | .T, some _ => some (.Wk .V .bit false true .t1, ![[], [false], [], [], [], [], [], []])
    | .T, none => some (.ClV, nil8)
    | .T1, _ => some (.Wk .N .bit false false .t2, ![[], [false], [], [], [], [], [], []])
    | .T2, _ => some (.Wk .V .zero false false .t3, ![[], [false], [], [], [], [], [], []])
    | .ClV, some _ => some (.ClV, nil8)
    | .ClV, none => some (.ClN, nil8)
    | .ClN, some _ => some (.ClN, nil8)
    | .ClN, none => some (.Fl, nil8)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [], [], [], [b]])
    | .Fl, none => none
    | .Wk s e z cy r, some b => some (.Wk s e z (cy && (!z && b)) r,
        ![[], emb e (!z && b), [], [], [], [], [xor cy (!z && b)], []])
    | .Wk s _ _ _ r, none => some (.Rs s r, nil8)
    | .Rs s r, some b => some (.Rs s r, s.push b)
    | .Rs _ r, none => some (r.tgt, nil8)

/-! ## Generic walk and restore -/

/-- What the walk writes to R (in output order). -/
def emitW (e : Em) : List Bool → List Bool
  | [] => []
  | b :: x => emb e b ++ emitW e x

/-- The walked value (all zeros when `z`). -/
def zm (z : Bool) (x : List Bool) : List Bool := x.map (fun b => !z && b)

theorem emitW_bit : ∀ x : List Bool, emitW .bit x = x
  | [] => rfl
  | b :: x => by simp [emitW, emitW_bit x]

theorem emitW_zero : ∀ x : List Bool, emitW .zero x = List.replicate x.length false
  | [] => rfl
  | b :: x => by simp [emitW, emitW_zero x, List.replicate_succ]

theorem emitW_skip : ∀ x : List Bool, emitW .skip x = []
  | [] => rfl
  | b :: x => by simp [emitW, emitW_skip x]

theorem zm_false (x : List Bool) : zm false x = x := by simp [zm]

theorem zm_true (x : List Bool) : zm true x = List.replicate x.length false := by
  simp [zm, List.map_const']

theorem zm_length (z : Bool) (x : List Bool) : (zm z x).length = x.length := by simp [zm]

theorem rsB : ∀ (W : List Bool) (r : Ret) (a R X u v n o : List Bool),
    Runs gspec (.run (.Rs .B r) ![a, R, X, u, v, n, W, o])
      (.run r.tgt ![a, R, W.reverse ++ X, u, v, n, [], o]) (W.length + 1)
  | [], r, a, R, X, u, v, n, o => by sm_step
  | x :: W, r, a, R, X, u, v, n, o => by
    have h1 : Runs gspec (.run (.Rs .B r) ![a, R, X, u, v, n, x :: W, o])
        (.run (.Rs .B r) ![a, R, x :: X, u, v, n, W, o]) 1 := by sm_step
    have h := rsB W r a R (x :: X) u v n o
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem rsV : ∀ (W : List Bool) (r : Ret) (a R b u X n o : List Bool),
    Runs gspec (.run (.Rs .V r) ![a, R, b, u, X, n, W, o])
      (.run r.tgt ![a, R, b, u, W.reverse ++ X, n, [], o]) (W.length + 1)
  | [], r, a, R, b, u, X, n, o => by sm_step
  | x :: W, r, a, R, b, u, X, n, o => by
    have h1 : Runs gspec (.run (.Rs .V r) ![a, R, b, u, X, n, x :: W, o])
        (.run (.Rs .V r) ![a, R, b, u, x :: X, n, W, o]) 1 := by sm_step
    have h := rsV W r a R b u (x :: X) n o
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem rsN : ∀ (W : List Bool) (r : Ret) (a R b u v X o : List Bool),
    Runs gspec (.run (.Rs .N r) ![a, R, b, u, v, X, W, o])
      (.run r.tgt ![a, R, b, u, v, W.reverse ++ X, [], o]) (W.length + 1)
  | [], r, a, R, b, u, v, X, o => by sm_step
  | x :: W, r, a, R, b, u, v, X, o => by
    have h1 : Runs gspec (.run (.Rs .N r) ![a, R, b, u, v, X, x :: W, o])
        (.run (.Rs .N r) ![a, R, b, u, v, x :: X, W, o]) 1 := by sm_step
    have h := rsN W r a R b u v (x :: X) o
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem walkV : ∀ (x : List Bool) (e : Em) (z cy : Bool) (r : Ret) (a R b u n W o : List Bool),
    Runs gspec (.run (.Wk .V e z cy r) ![a, R, b, u, x, n, W, o])
      (.run (.Rs .V r) ![a, (emitW e (zm z x)).reverse ++ R, b, u, [], n,
        (incStream cy (zm z x)).reverse ++ W, o]) (x.length + 1)
  | [], e, z, cy, r, a, R, b, u, n, W, o => by
    apply Runs.single
    simp [step, popS, zm, emitW, incStream]
    try (funext k; fin_cases k <;> simp)
  | y :: x, e, z, cy, r, a, R, b, u, n, W, o => by
    have h1 : Runs gspec (.run (.Wk .V e z cy r) ![a, R, b, u, y :: x, n, W, o])
        (.run (.Wk .V e z (cy && (!z && y)) r) ![a, emb e (!z && y) ++ R, b, u, x, n,
          xor cy (!z && y) :: W, o]) 1 := by sm_step
    have h2 := walkV x e z (cy && (!z && y)) r a (emb e (!z && y) ++ R) b u n
      (xor cy (!z && y) :: W) o
    have e1 : (emitW e (zm z x)).reverse ++ (emb e (!z && y) ++ R) =
        (emitW e (zm z (y :: x))).reverse ++ R := by
      cases e <;> simp [emitW, zm]
    have e2 : (incStream (cy && (!z && y)) (zm z x)).reverse ++ xor cy (!z && y) :: W =
        (incStream cy (zm z (y :: x))).reverse ++ W := by
      simp [zm, incStream]
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem walkN : ∀ (x : List Bool) (e : Em) (z cy : Bool) (r : Ret) (a R b u v W o : List Bool),
    Runs gspec (.run (.Wk .N e z cy r) ![a, R, b, u, v, x, W, o])
      (.run (.Rs .N r) ![a, (emitW e (zm z x)).reverse ++ R, b, u, v, [],
        (incStream cy (zm z x)).reverse ++ W, o]) (x.length + 1)
  | [], e, z, cy, r, a, R, b, u, v, W, o => by
    apply Runs.single
    simp [step, popS, zm, emitW, incStream]
    try (funext k; fin_cases k <;> simp)
  | y :: x, e, z, cy, r, a, R, b, u, v, W, o => by
    have h1 : Runs gspec (.run (.Wk .N e z cy r) ![a, R, b, u, v, y :: x, W, o])
        (.run (.Wk .N e z (cy && (!z && y)) r) ![a, emb e (!z && y) ++ R, b, u, v, x,
          xor cy (!z && y) :: W, o]) 1 := by sm_step
    have h2 := walkN x e z (cy && (!z && y)) r a (emb e (!z && y) ++ R) b u v
      (xor cy (!z && y) :: W) o
    have e1 : (emitW e (zm z x)).reverse ++ (emb e (!z && y) ++ R) =
        (emitW e (zm z (y :: x))).reverse ++ R := by
      cases e <;> simp [emitW, zm]
    have e2 : (incStream (cy && (!z && y)) (zm z x)).reverse ++ xor cy (!z && y) :: W =
        (incStream cy (zm z (y :: x))).reverse ++ W := by
      simp [zm, incStream]
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem passV (x : List Bool) (e : Em) (z cy : Bool) (r : Ret) (a R b u n o : List Bool) :
    Runs gspec (.run (.Wk .V e z cy r) ![a, R, b, u, x, n, [], o])
      (.run r.tgt ![a, (emitW e (zm z x)).reverse ++ R, b, u, incStream cy (zm z x), n, [], o])
      (2 * x.length + 2) := by
  have h1 := walkV x e z cy r a R b u n [] o
  have h2 := rsV ((incStream cy (zm z x)).reverse ++ []) r a ((emitW e (zm z x)).reverse ++ R) b u
    [] n o
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, incStream_length,
    zm_length] at h1 h2
  exact (h1.trans h2).cast (by omega)

theorem passN (x : List Bool) (e : Em) (z cy : Bool) (r : Ret) (a R b u v o : List Bool) :
    Runs gspec (.run (.Wk .N e z cy r) ![a, R, b, u, v, x, [], o])
      (.run r.tgt ![a, (emitW e (zm z x)).reverse ++ R, b, u, v, incStream cy (zm z x), [], o])
      (2 * x.length + 2) := by
  have h1 := walkN x e z cy r a R b u v [] o
  have h2 := rsN ((incStream cy (zm z x)).reverse ++ []) r a ((emitW e (zm z x)).reverse ++ R) b u
    v [] o
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse, incStream_length,
    zm_length] at h1 h2
  exact (h1.trans h2).cast (by omega)

/-! ### The passes used, on fixed-width values -/

theorem passV_bit (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs gspec (.run (.Wk .V .bit false true r) ![a, R, b, u, bf S v, n, [], o])
      (.run r.tgt ![a, (bf S v).reverse ++ R, b, u, bf S (v + 1), n, [], o]) (2 * S + 2) := by
  have h := passV (bf S v) .bit false true r a R b u n o
  rw [zm_false, emitW_bit, incStream_bf, bf_length] at h
  exact h

theorem passV_zero (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs gspec (.run (.Wk .V .zero false false r) ![a, R, b, u, bf S v, n, [], o])
      (.run r.tgt ![a, List.replicate S false ++ R, b, u, bf S v, n, [], o]) (2 * S + 2) := by
  have h := passV (bf S v) .zero false false r a R b u n o
  rw [zm_false, emitW_zero, incStream_false, bf_length, List.reverse_replicate] at h
  exact h

theorem passV_skip (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs gspec (.run (.Wk .V .skip false true r) ![a, R, b, u, bf S v, n, [], o])
      (.run r.tgt ![a, R, b, u, bf S (v + 1), n, [], o]) (2 * S + 2) := by
  have h := passV (bf S v) .skip false true r a R b u n o
  rw [zm_false, emitW_skip, incStream_bf, bf_length] at h
  simpa using h

theorem passV_reset (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs gspec (.run (.Wk .V .skip true true r) ![a, R, b, u, bf S v, n, [], o])
      (.run r.tgt ![a, R, b, u, bf S 1, n, [], o]) (2 * S + 2) := by
  have h := passV (bf S v) .skip true true r a R b u n o
  rw [zm_true, emitW_skip, bf_length, ← bf_zero, incStream_bf] at h
  simpa using h

theorem passN_bit (S c : ℕ) (r : Ret) (a R b u v o : List Bool) :
    Runs gspec (.run (.Wk .N .bit false false r) ![a, R, b, u, v, bf S c, [], o])
      (.run r.tgt ![a, (bf S c).reverse ++ R, b, u, v, bf S c, [], o]) (2 * S + 2) := by
  have h := passN (bf S c) .bit false false r a R b u v o
  rw [zm_false, emitW_bit, incStream_false, bf_length] at h
  exact h

theorem passN_skip (S c : ℕ) (r : Ret) (a R b u v o : List Bool) :
    Runs gspec (.run (.Wk .N .skip false true r) ![a, R, b, u, v, bf S c, [], o])
      (.run r.tgt ![a, R, b, u, v, bf S (c + 1), [], o]) (2 * S + 2) := by
  have h := passN (bf S c) .skip false true r a R b u v o
  rw [zm_false, emitW_skip, incStream_bf, bf_length] at h
  simpa using h

/-! ## Header: copy `1110`, then read `1^(n+4) 0` with a binary and a unary counter -/

theorem hc_run (rest R : List Bool) :
    Runs gspec (.run (.Hc 0) ![true :: true :: true :: false :: rest, R, [], [], [], [], [], []])
      (.run .H ![rest, false :: true :: true :: true :: R, [], [], [], [], [], []]) 4 := by
  have h1 : Runs gspec (.run (.Hc 0) ![true :: true :: true :: false :: rest, R, [], [], [], [], [], []])
      (.run (.Hc 1) ![true :: true :: false :: rest, true :: R, [], [], [], [], [], []]) 1 := by sm_step
  have h2 : Runs gspec (.run (.Hc 1) ![true :: true :: false :: rest, true :: R, [], [], [], [], [], []])
      (.run (.Hc 2) ![true :: false :: rest, true :: true :: R, [], [], [], [], [], []]) 1 := by sm_step
  have h3 : Runs gspec (.run (.Hc 2) ![true :: false :: rest, true :: true :: R, [], [], [], [], [], []])
      (.run (.Hc 3) ![false :: rest, true :: true :: true :: R, [], [], [], [], [], []]) 1 := by sm_step
  have h4 : Runs gspec (.run (.Hc 3) ![false :: rest, true :: true :: true :: R, [], [], [], [], [], []])
      (.run .H ![rest, false :: true :: true :: true :: R, [], [], [], [], [], []]) 1 := by sm_step
  exact ((h1.trans h2).trans h3).trans h4

theorem inc_pop : ∀ (j : ℕ) (a R r u t : List Bool),
    Runs gspec (.run .Inc ![a, R, List.replicate j true ++ r, u, [], [], t, []])
      (.run .Inc ![a, R, r, u, [], [], List.replicate j false ++ t, []]) j
  | 0, a, R, r, u, t => by simpa using Runs.refl gspec _
  | j + 1, a, R, r, u, t => by
    have h1 : Runs gspec (.run .Inc ![a, R, List.replicate (j + 1) true ++ r, u, [], [], t, []])
        (.run .Inc ![a, R, List.replicate j true ++ r, u, [], [], false :: t, []]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a R r u (false :: t))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a R u : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs gspec (.run .Inc ![a, R, Nat.bits m, u, [], [], [], []])
      (.run .H ![a, R, Nat.bits (m + 1), u, [], [], [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop j a R r u []
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs gspec (.run .Inc ![a, R, [], u, [], [], List.replicate j false, []])
        (.run (.Rs .B .hdr) ![a, R, [true], u, [], [], List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsB (List.replicate j false) .hdr a R [true] u [] [] []
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩
  · have h2 : Runs gspec (.run .Inc ![a, R, false :: r', u, [], [], List.replicate j false, []])
        (.run (.Rs .B .hdr) ![a, R, true :: r', u, [], [], List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsB (List.replicate j false) .hdr a R (true :: r') u [] [] []
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc u : List Bool), ∃ t ≤ j * (2 * (m + j) + 3) + 1,
    Runs gspec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, u, [], [], [], []])
      (.run .C ![rest, false :: (List.replicate j true ++ acc), Nat.bits (m + j),
        List.replicate j true ++ u, [], [], [], []]) t
  | 0, m, rest, acc, u => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc, u => by
    have h1 : Runs gspec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m, u,
          [], [], [], []])
        (.run .Inc ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m, true :: u,
          [], [], [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_runs (List.replicate j true ++ false :: rest) (true :: acc)
      (true :: u) m
    obtain ⟨t₃, ht₃, h3⟩ := hdr_loop j (m + 1) rest (true :: acc) (true :: u)
    have e1 : ∀ l : List Bool, List.replicate j true ++ true :: l = List.replicate (j + 1) true ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    have e2 : m + 1 + j = m + (j + 1) := by omega
    rw [e1, e1, e2] at h3
    refine ⟨1 + t₂ + t₃, ?_, (h1.trans h2).trans h3⟩
    have : t₃ ≤ j * (2 * (m + (j + 1)) + 3) + 1 := by rw [← e2]; exact ht₃
    nlinarith

theorem c_loop : ∀ (w R B u : List Bool),
    Runs gspec (.run .C ![w, R, B, u, [], [], [], []])
      (.run .Z ![[], w.reverse ++ R, B, u, [], [], [], []]) (w.length + 1)
  | [], R, B, u => by sm_step
  | b :: w, R, B, u => by
    have h1 : Runs gspec (.run .C ![b :: w, R, B, u, [], [], [], []])
        (.run .C ![w, b :: R, B, u, [], [], [], []]) 1 := by sm_step
    have h := c_loop w (b :: R) B u
    have e1 : w.reverse ++ b :: R = (b :: w).reverse ++ R := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem z_loop (R u : List Bool) : ∀ (x V N : List Bool),
    Runs gspec (.run .Z ![[], R, x, u, V, N, [], []])
      (.run (.D 0) ![[], R, [], u, List.replicate x.length false ++ V,
        List.replicate x.length false ++ N, [], []]) (x.length + 1)
  | [], V, N => by sm_step
  | b :: x, V, N => by
    have h1 : Runs gspec (.run .Z ![[], R, b :: x, u, V, N, [], []])
        (.run .Z ![[], R, x, u, false :: V, false :: N, [], []]) 1 := by sm_step
    have h := z_loop R u x (false :: V) (false :: N)
    have e1 : ∀ l : List Bool, List.replicate x.length false ++ false :: l =
        List.replicate (b :: x).length false ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    rw [e1, e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem d_run (a R V N U : List Bool) :
    Runs gspec (.run (.D 0) ![a, R, [], true :: true :: true :: U, V, N, [], []])
      (.run .I ![a, R, [], U, V, N, [], []]) 3 := by
  have h1 : Runs gspec (.run (.D 0) ![a, R, [], true :: true :: true :: U, V, N, [], []])
      (.run (.D 1) ![a, R, [], true :: true :: U, V, N, [], []]) 1 := by sm_step
  have h2 : Runs gspec (.run (.D 1) ![a, R, [], true :: true :: U, V, N, [], []])
      (.run (.D 2) ![a, R, [], true :: U, V, N, [], []]) 1 := by sm_step
  have h3 : Runs gspec (.run (.D 2) ![a, R, [], true :: U, V, N, [], []])
      (.run .I ![a, R, [], U, V, N, [], []]) 1 := by sm_step
  exact (h1.trans h2).trans h3

/-! ## Counting the fixed-width counters up to `n+1` -/

theorem i_loop (S : ℕ) : ∀ (k v : ℕ) (a R : List Bool),
    Runs gspec (.run .I ![a, R, [], List.replicate k true, bf S v, bf S v, [], []])
      (.run (.P 0) ![List.replicate k true ++ a, R, [], [], bf S (v + k), bf S (v + k), [], []])
      (k * (4 * S + 5) + 1)
  | 0, v, a, R => by
    refine (Runs.single ?_).cast (by simp)
    simp [step, popS]
    try (funext k; fin_cases k <;> simp)
  | k + 1, v, a, R => by
    have h1 : Runs gspec (.run .I ![a, R, [], List.replicate (k + 1) true, bf S v, bf S v, [], []])
        (.run (.Wk .V .skip false true .iN) ![true :: a, R, [], List.replicate k true, bf S v, bf S v,
          [], []]) 1 := by sm_step
    have h2 := passV_skip S v .iN (true :: a) R [] (List.replicate k true) (bf S v) []
    have h3 := passN_skip S v .iI (true :: a) R [] (List.replicate k true) (bf S (v + 1)) []
    simp only [Ret.tgt] at h2 h3
    have h4 := i_loop S k (v + 1) (true :: a) R
    have e1 : List.replicate k true ++ true :: a = List.replicate (k + 1) true ++ a := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : v + 1 + k = v + (k + 1) := by omega
    rw [e1, e2] at h4
    exact (((h1.trans h2).trans h3).trans h4).cast (by ring)

/-! ## The unit clauses -/

theorem rep_cons (S : ℕ) (a : Bool) (l : List Bool) :
    List.replicate S a ++ a :: l = a :: (List.replicate S a ++ l) := by
  induction S with
  | zero => rfl
  | succ S ih => simp [List.replicate_succ, ih]

/-- A unit clause: slot `v` and two empty positions. -/
def uc (S v : ℕ) : List Bool :=
  (false :: bf S v) ++ List.replicate (S + 1) false ++ List.replicate (S + 1) false

theorem unit_run (j : Fin 4) (S v : ℕ) (a R N : List Bool) :
    Runs gspec (.run (.P j) ![a, R, [], [], bf S v, N, [], []])
      (.run (.Nx j) ![a, (uc S v).reverse ++ R, [], [], bf S (v + 1), N, [], []]) (6 * S + 9) := by
  have h1 : Runs gspec (.run (.P j) ![a, R, [], [], bf S v, N, [], []])
      (.run (.Wk .V .bit false true (.u j false)) ![a, false :: R, [], [], bf S v, N, [], []]) 1 := by
    sm_step
  have h2 := passV_bit S v (.u j false) a (false :: R) [] [] N []
  have h3 : Runs gspec (.run (.E j false) ![a, (bf S v).reverse ++ false :: R, [], [], bf S (v + 1),
        N, [], []])
      (.run (.Wk .V .zero false false (.u j true)) ![a, false :: ((bf S v).reverse ++ false :: R),
        [], [], bf S (v + 1), N, [], []]) 1 := by sm_step
  have h4 := passV_zero S (v + 1) (.u j true) a (false :: ((bf S v).reverse ++ false :: R)) [] [] N []
  have h5 : Runs gspec (.run (.E j true) ![a, List.replicate S false ++ false ::
        ((bf S v).reverse ++ false :: R), [], [], bf S (v + 1), N, [], []])
      (.run (.Wk .V .zero false false (.nx j)) ![a, false :: (List.replicate S false ++ false ::
        ((bf S v).reverse ++ false :: R)), [], [], bf S (v + 1), N, [], []]) 1 := by sm_step
  have h6 := passV_zero S (v + 1) (.nx j) a (false :: (List.replicate S false ++ false ::
        ((bf S v).reverse ++ false :: R))) [] [] N []
  simp only [Ret.tgt] at h2 h4 h6
  have e : List.replicate S false ++ false :: (List.replicate S false ++ false ::
        ((bf S v).reverse ++ false :: R)) = (uc S v).reverse ++ R := by
    simp [uc, rep_cons, List.replicate_succ, List.append_assoc, -List.replicate_append_replicate]
  rw [e] at h6
  exact (((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).cast (by ring)

/-! ## The tautological clauses -/

/-- The clause `(slot i+1, slot c, empty)`. -/
def tc (S c i : ℕ) : List Bool :=
  (false :: bf S (i + 1)) ++ (false :: bf S c) ++ List.replicate (S + 1) false

def tl (S c : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | i, k + 1 => tc S c i ++ tl S c (i + 1) k

theorem t_loop (S c : ℕ) : ∀ (k i : ℕ) (R : List Bool),
    Runs gspec (.run .T ![List.replicate k true, R, [], [], bf S (i + 1), bf S c, [], []])
      (.run .T ![[], (tl S c i k).reverse ++ R, [], [], bf S (i + k + 1), bf S c, [], []])
      (k * (6 * S + 9))
  | 0, i, R => by simpa [tl] using Runs.refl gspec _
  | k + 1, i, R => by
    have h1 : Runs gspec (.run .T ![List.replicate (k + 1) true, R, [], [], bf S (i + 1), bf S c, [], []])
        (.run (.Wk .V .bit false true .t1) ![List.replicate k true, false :: R, [], [], bf S (i + 1),
          bf S c, [], []]) 1 := by sm_step
    have h2 := passV_bit S (i + 1) .t1 (List.replicate k true) (false :: R) [] [] (bf S c) []
    have h3 : Runs gspec (.run .T1 ![List.replicate k true, (bf S (i + 1)).reverse ++ false :: R, [], [],
          bf S (i + 1 + 1), bf S c, [], []])
        (.run (.Wk .N .bit false false .t2) ![List.replicate k true, false :: ((bf S (i + 1)).reverse ++
          false :: R), [], [], bf S (i + 1 + 1), bf S c, [], []]) 1 := by sm_step
    have h4 := passN_bit S c .t2 (List.replicate k true) (false :: ((bf S (i + 1)).reverse ++
          false :: R)) [] [] (bf S (i + 1 + 1)) []
    have h5 : Runs gspec (.run .T2 ![List.replicate k true, (bf S c).reverse ++ false :: ((bf S (i + 1)).reverse ++
          false :: R), [], [], bf S (i + 1 + 1), bf S c, [], []])
        (.run (.Wk .V .zero false false .t3) ![List.replicate k true, false :: ((bf S c).reverse ++
          false :: ((bf S (i + 1)).reverse ++ false :: R)), [], [], bf S (i + 1 + 1), bf S c, [], []]) 1 := by
      sm_step
    have h6 := passV_zero S (i + 1 + 1) .t3 (List.replicate k true) (false :: ((bf S c).reverse ++
          false :: ((bf S (i + 1)).reverse ++ false :: R))) [] [] (bf S c) []
    simp only [Ret.tgt] at h2 h4 h6
    have h7 := t_loop S c k (i + 1) (List.replicate S false ++ false :: ((bf S c).reverse ++
          false :: ((bf S (i + 1)).reverse ++ false :: R)))
    have e1 : (tl S c (i + 1) k).reverse ++ (List.replicate S false ++ false :: ((bf S c).reverse ++
          false :: ((bf S (i + 1)).reverse ++ false :: R))) = (tl S c i (k + 1)).reverse ++ R := by
      simp [tl, tc, rep_cons, List.replicate_succ, List.append_assoc, -List.replicate_append_replicate]
    have e2 : i + 1 + k + 1 = i + (k + 1) + 1 := by omega
    rw [e1, e2] at h7
    exact ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).cast (by ring)

/-! ## Clean-up and output -/

theorem clv_loop (R N : List Bool) : ∀ x : List Bool,
    Runs gspec (.run .ClV ![[], R, [], [], x, N, [], []]) (.run .ClN ![[], R, [], [], [], N, [], []])
      (x.length + 1)
  | [] => by sm_step
  | b :: x => by
    have h1 : Runs gspec (.run .ClV ![[], R, [], [], b :: x, N, [], []])
        (.run .ClV ![[], R, [], [], x, N, [], []]) 1 := by sm_step
    exact (h1.trans (clv_loop R N x)).cast (by simp only [List.length_cons]; omega)

theorem cln_loop (R : List Bool) : ∀ x : List Bool,
    Runs gspec (.run .ClN ![[], R, [], [], [], x, [], []]) (.run .Fl ![[], R, [], [], [], [], [], []])
      (x.length + 1)
  | [] => by sm_step
  | b :: x => by
    have h1 : Runs gspec (.run .ClN ![[], R, [], [], [], b :: x, [], []])
        (.run .ClN ![[], R, [], [], [], x, [], []]) 1 := by sm_step
    exact (h1.trans (cln_loop R x)).cast (by simp only [List.length_cons]; omega)

theorem fl_loop : ∀ (R O : List Bool),
    Runs gspec (.run .Fl ![[], R, [], [], [], [], [], O])
      (.done ![[], [], [], [], [], [], [], R.reverse ++ O]) (R.length + 1)
  | [], O => by sm_step
  | x :: R, O => by
    have h : Runs gspec (.run .Fl ![[], x :: R, [], [], [], [], [], O])
        (.run .Fl ![[], R, [], [], [], [], [], x :: O]) 1 := by sm_step
    have h' := fl_loop R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

/-! ## Small transitions -/

theorem nx_run0 (a R V N : List Bool) :
    Runs gspec (.run (.Nx 0) ![a, R, [], [], V, N, [], []]) (.run (.P 1) ![a, R, [], [], V, N, [], []]) 1 := by
  sm_step

theorem nx_run1 (a R V N : List Bool) :
    Runs gspec (.run (.Nx 1) ![a, R, [], [], V, N, [], []]) (.run (.P 2) ![a, R, [], [], V, N, [], []]) 1 := by
  sm_step

theorem nx_run2 (a R V N : List Bool) :
    Runs gspec (.run (.Nx 2) ![a, R, [], [], V, N, [], []]) (.run (.P 3) ![a, R, [], [], V, N, [], []]) 1 := by
  sm_step

theorem nx_run3 (a R V N : List Bool) :
    Runs gspec (.run (.Nx 3) ![a, R, [], [], V, N, [], []])
      (.run (.Wk .V .skip true true .rst) ![a, R, [], [], V, N, [], []]) 1 := by
  sm_step

theorem di_run (a R V N : List Bool) :
    Runs gspec (.run .DI ![true :: a, R, [], [], V, N, [], []]) (.run .T ![a, R, [], [], V, N, [], []]) 1 := by
  sm_step

theorem t_end (R V N : List Bool) :
    Runs gspec (.run .T ![[], R, [], [], V, N, [], []]) (.run .ClV ![[], R, [], [], V, N, [], []]) 1 := by
  sm_step

/-! ## The generated word -/

theorem tl_range (S c : ℕ) : ∀ k i : ℕ, (List.range' i k).flatMap (tc S c) = tl S c i k
  | 0, i => by simp [tl]
  | k + 1, i => by simp [List.range', tl, tl_range S c k (i + 1)]

theorem tl_length (S c : ℕ) : ∀ k i : ℕ, (tl S c i k).length = k * (3 * S + 3)
  | 0, i => by simp [tl]
  | k + 1, i => by
    simp only [tl, List.length_append, tl_length S c k (i + 1)]
    simp [tc, bf_length]; ring

theorem uc_length (S v : ℕ) : (uc S v).length = 3 * S + 3 := by
  simp [uc, bf_length]; ring

theorem genBits_eq (n : ℕ) : genBits n = uc (Nat.size (n + 4)) (n + 1) ++ uc (Nat.size (n + 4)) (n + 1 + 1) ++
    uc (Nat.size (n + 4)) (n + 1 + 1 + 1) ++ uc (Nat.size (n + 4)) (n + 1 + 1 + 1 + 1) ++
    tl (Nat.size (n + 4)) (n + 1) 0 n := by
  have h2 : (List.range n).flatMap (fun i => (false :: bf (Nat.size (n + 4)) (i + 1)) ++
      (false :: bf (Nat.size (n + 4)) (n + 1)) ++ List.replicate (Nat.size (n + 4) + 1) false) =
      tl (Nat.size (n + 4)) (n + 1) 0 n := by
    rw [← tl_range, List.range_eq_range']
    rfl
  unfold genBits
  rw [h2, show List.range 4 = [0, 1, 2, 3] from rfl]
  simp [uc, List.append_assoc]

/-! ## The whole run -/

theorem upd8 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 8) w = ![w, [], [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl

theorem upd8' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (7 : Fin 8) w = ![[], [], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem gen_runs (n : ℕ) (rest : List Bool) : ∃ t ≤ 1000 * (n + 1) ^ 2 + 4 * rest.length + 1000,
    Runs gspec (.run (.Hc 0) ![List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false :: rest),
        [], [], [], [], [], [], []])
      (.done ![[], [], [], [], [], [], [], List.replicate 3 true ++ false ::
        (List.replicate (n + 4) true ++ false :: (rest ++ genBits n))]) t := by
  obtain ⟨S, hS⟩ : ∃ S, Nat.size (n + 4) = S := ⟨_, rfl⟩
  have hSb : (Nat.bits (n + 4)).length = S := by rw [Nat.size_eq_bits_len, hS]
  have hSle : S ≤ n + 4 := by rw [← hSb]; exact bits_length_le _
  have hG := genBits_eq n
  rw [hS] at hG
  have h1 := hc_run (List.replicate (n + 4) true ++ false :: rest) []
  obtain ⟨t2, ht2, h2⟩ := hdr_loop (n + 4) 0 rest [false, true, true, true] []
  rw [Nat.zero_bits, Nat.zero_add, List.append_nil] at h2
  have h3 := c_loop rest (false :: (List.replicate (n + 4) true ++ [false, true, true, true]))
    (Nat.bits (n + 4)) (List.replicate (n + 4) true)
  have h4 := z_loop (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))
    (List.replicate (n + 4) true) (Nat.bits (n + 4)) [] []
  rw [hSb, List.append_nil, ← bf_zero] at h4
  have h5 := d_run [] (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))
    (bf S 0) (bf S 0) (List.replicate (n + 1) true)
  have hrep : true :: true :: true :: List.replicate (n + 1) true = List.replicate (n + 4) true := rfl
  rw [hrep] at h5
  have h6 := i_loop S (n + 1) 0 []
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))
  simp only [List.append_nil, Nat.zero_add] at h6
  have h7 := unit_run 0 S (n + 1) (List.replicate (n + 1) true)
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])) (bf S (n + 1))
  have h8 := nx_run0 (List.replicate (n + 1) true) ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))
    (bf S (n + 1 + 1)) (bf S (n + 1))
  have h9 := unit_run 1 S (n + 1 + 1) (List.replicate (n + 1) true) ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))) (bf S (n + 1))
  have h10 := nx_run1 (List.replicate (n + 1) true) ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))
    (bf S (n + 1 + 1 + 1)) (bf S (n + 1))
  have h11 := unit_run 2 S (n + 1 + 1 + 1) (List.replicate (n + 1) true) ((uc S (n + 1 + 1)).reverse ++
    ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))) (bf S (n + 1))
  have h12 := nx_run2 (List.replicate (n + 1) true) ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))))
    (bf S (n + 1 + 1 + 1 + 1)) (bf S (n + 1))
  have h13 := unit_run 3 S (n + 1 + 1 + 1 + 1) (List.replicate (n + 1) true) ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))) (bf S (n + 1))
  have h14 := nx_run3 (List.replicate (n + 1) true) ((uc S (n + 1 + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))))
    (bf S (n + 1 + 1 + 1 + 1 + 1)) (bf S (n + 1))
  have h15 := passV_reset S (n + 1 + 1 + 1 + 1 + 1) .rst (List.replicate (n + 1) true)
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))))
    [] [] (bf S (n + 1)) []
  simp only [Ret.tgt] at h15
  have h16 := di_run (List.replicate n true)
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))))
    (bf S 1) (bf S (n + 1))
  have h17 := t_loop S (n + 1) n 0
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))))
  simp only [Nat.zero_add] at h17
  have h18 := t_end ((tl S (n + 1) 0 n).reverse ++
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))))))
    (bf S (n + 1)) (bf S (n + 1))
  have h19 := clv_loop ((tl S (n + 1) 0 n).reverse ++
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))))))
    (bf S (n + 1)) (bf S (n + 1))
  have h20 := cln_loop ((tl S (n + 1) 0 n).reverse ++
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))))))
    (bf S (n + 1))
  have h21 := fl_loop ((tl S (n + 1) 0 n).reverse ++
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true])))))))
    []
  have hall := (((((((((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17).trans h18).trans h19).trans h20).trans h21
  have eOut : ((tl S (n + 1) 0 n).reverse ++
    ((uc S (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S (n + 1 + 1 + 1)).reverse ++
    ((uc S (n + 1 + 1)).reverse ++ ((uc S (n + 1)).reverse ++
    (rest.reverse ++ false :: (List.replicate (n + 4) true ++ [false, true, true, true]))))))).reverse ++ [] =
      List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false :: (rest ++ genBits n)) := by
    rw [hG]
    simp [List.append_assoc]
  rw [eOut] at hall
  refine ⟨_, ?_, hall⟩
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, tl_length,
    uc_length, bf_length, hSb, List.length_replicate]
  have hnS : n * S ≤ n * (n + 4) := Nat.mul_le_mul_left n hSle
  nlinarith

/-- The generator machine. -/
noncomputable abbrev genTM : Turing.FinTM2 := StackMachine.tm gspec (.Hc 0) 0 7

/-- **Append the generated clauses.** -/
theorem gen_outputs (n : ℕ) (rest : List Bool) :
    ∃ t ≤ 1000 * (n + 1) ^ 2 + 4 * rest.length + 1000,
      Nonempty (Turing.TM2OutputsInTime genTM
        (List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false :: rest))
        (some (List.replicate 3 true ++ false :: (List.replicate (n + 4) true ++ false :: (rest ++ genBits n)))) t) := by
  obtain ⟨t, ht, h⟩ := gen_runs n rest
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList genTM _)
  rw [init_eq, halt_eq, upd8, upd8']
  exact (tm2_iter gspec _ _).trans (congrArg (Option.map StackMachine.emb) h)

end ETHC2Gen

#print axioms ETHC2Gen.gen_outputs
