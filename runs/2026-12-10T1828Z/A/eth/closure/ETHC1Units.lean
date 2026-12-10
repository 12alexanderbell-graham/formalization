import Closure.ETHC2Gen

/-!
# The four unit clauses for reader C's Theorem 1 closure (run 2026-12-10T1828Z)

`unitsTM` maps `1^k 0 1^(n+4) 0 rest` (`k ≥ 1`) to `1^k 0 1^(n+4) 0 rest unitBits k n` within
`1000 (n+k+1)² + 4 |rest| + 1000` steps, where `unitBits k n` is the frozen encoding (width
`Nat.size (n+4) + 1` per position, `k` positions per clause) of four unit clauses on the slot values
`n+1 … n+4`: the literal position `false :: bf S v`, then `k − 1` empty positions.

A close variant of `ETHC2Gen.genTM` (no tautological clauses; the first header is an arbitrary
`1^k 0`, kept as the unary template `K = 1^(k−1)`).

Stacks (`Fin 8`): 0 In, 1 R (output reversed), 2 B (binary counter `Nat.bits (n+4)`, then the
scratch for restoring K), 3 U (unary `n+4`), 4 V (running fixed-width counter), 5 K (unary `k−1`),
6 W (scratch of the counter walk), 7 Out.
-/

open StackMachine StackMachines

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace ETHC1Units

/-- Four unit clauses at `k` positions: slot values n+1 … n+4 (as `false :: bf S v`), then k − 1 empty positions. -/
def unitBits (k n : ℕ) : List Bool :=
  (List.range 4).flatMap (fun j => (false :: ETHC2Gen.bf (Nat.size (n + 4)) (n + j + 1)) ++
    List.replicate ((k - 1) * (Nat.size (n + 4) + 1)) false)

/-! ## The machine -/

inductive Src | B | V
  deriving DecidableEq

instance : Fintype Src := ⟨{.B, .V}, fun x => by cases x <;> simp⟩

@[simp] def Src.push : Src → Bool → Fin 8 → List Bool
  | .B, b => ![[], [], [b], [], [], [], [], []]
  | .V, b => ![[], [], [], [], [b], [], [], []]

inductive Ret | hdr | iI | u (j : Fin 4)
  deriving DecidableEq, Fintype

inductive UQ
  | H0 | H1 | H | Inc | C | Z | D (k : Fin 3) | I | P (j : Fin 4) | E (j : Fin 4) | Q (j : Fin 4)
  | Nx (j : Fin 4) | ClV | ClK | Fl
  | Wk (e : ETHC2Gen.Em) (cy : Bool) (r : Ret) | Rs (s : Src) (r : Ret)
  deriving DecidableEq, Fintype

@[simp] def Ret.tgt : Ret → UQ
  | .hdr => .H
  | .iI => .I
  | .u j => .E j

@[simp] def z8 : Fin 8 → List Bool := ![[], [], [], [], [], [], [], []]

@[simp] def uspec : Spec (Fin 8) UQ where
  rd q := match q with
    | .H0 => some 0
    | .H1 => some 0
    | .H => some 0
    | .Inc => some 2
    | .C => some 0
    | .Z => some 2
    | .D _ => some 3
    | .I => some 3
    | .P _ => none
    | .E _ => some 5
    | .Q _ => some 2
    | .Nx _ => none
    | .ClV => some 4
    | .ClK => some 5
    | .Fl => some 1
    | .Wk _ _ _ => some 4
    | .Rs _ _ => some 6
  δ q o := match q, o with
    | .H0, some b => some (.H1, ![[], [b], [], [], [], [], [], []])
    | .H0, none => none
    | .H1, some true => some (.H1, ![[], [true], [], [], [], [true], [], []])
    | .H1, _ => some (.H, ![[], [false], [], [], [], [], [], []])
    | .H, some true => some (.Inc, ![[], [true], [], [true], [], [], [], []])
    | .H, _ => some (.C, ![[], [false], [], [], [], [], [], []])
    | .Inc, some true => some (.Inc, ![[], [], [], [], [], [], [false], []])
    | .Inc, _ => some (.Rs .B .hdr, ![[], [], [true], [], [], [], [], []])
    | .C, some b => some (.C, ![[], [b], [], [], [], [], [], []])
    | .C, none => some (.Z, z8)
    | .Z, some _ => some (.Z, ![[], [], [], [], [false], [], [], []])
    | .Z, none => some (.D 0, z8)
    | .D k, _ => some (if k = 2 then .I else .D (k + 1), z8)
    | .I, some _ => some (.Wk .skip true .iI, z8)
    | .I, none => some (.P 0, z8)
    | .P j, _ => some (.Wk .bit true (.u j), ![[], [false], [], [], [], [], [], []])
    | .E j, some _ => some (.Wk .zero false (.u j), ![[], [false], [true], [], [], [], [], []])
    | .E j, none => some (.Q j, z8)
    | .Q j, some b => some (.Q j, ![[], [], [], [], [], [b], [], []])
    | .Q j, none => some (.Nx j, z8)
    | .Nx j, _ => some (if j = 3 then .ClV else .P (j + 1), z8)
    | .ClV, some _ => some (.ClV, z8)
    | .ClV, none => some (.ClK, z8)
    | .ClK, some _ => some (.ClK, z8)
    | .ClK, none => some (.Fl, z8)
    | .Fl, some b => some (.Fl, ![[], [], [], [], [], [], [], [b]])
    | .Fl, none => none
    | .Wk e cy r, some b => some (.Wk e (cy && b) r,
        ![[], ETHC2Gen.emb e b, [], [], [], [], [xor cy b], []])
    | .Wk _ _ r, none => some (.Rs .V r, z8)
    | .Rs s r, some b => some (.Rs s r, s.push b)
    | .Rs _ r, none => some (r.tgt, z8)

/-! ## Walk and restore of the counter V -/

theorem rsB : ∀ (W : List Bool) (r : Ret) (a R X u v n o : List Bool),
    Runs uspec (.run (.Rs .B r) ![a, R, X, u, v, n, W, o])
      (.run r.tgt ![a, R, W.reverse ++ X, u, v, n, [], o]) (W.length + 1)
  | [], r, a, R, X, u, v, n, o => by sm_step
  | x :: W, r, a, R, X, u, v, n, o => by
    have h1 : Runs uspec (.run (.Rs .B r) ![a, R, X, u, v, n, x :: W, o])
        (.run (.Rs .B r) ![a, R, x :: X, u, v, n, W, o]) 1 := by sm_step
    have h := rsB W r a R (x :: X) u v n o
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem rsV : ∀ (W : List Bool) (r : Ret) (a R b u X n o : List Bool),
    Runs uspec (.run (.Rs .V r) ![a, R, b, u, X, n, W, o])
      (.run r.tgt ![a, R, b, u, W.reverse ++ X, n, [], o]) (W.length + 1)
  | [], r, a, R, b, u, X, n, o => by sm_step
  | x :: W, r, a, R, b, u, X, n, o => by
    have h1 : Runs uspec (.run (.Rs .V r) ![a, R, b, u, X, n, x :: W, o])
        (.run (.Rs .V r) ![a, R, b, u, x :: X, n, W, o]) 1 := by sm_step
    have h := rsV W r a R b u (x :: X) n o
    have e1 : W.reverse ++ x :: X = (x :: W).reverse ++ X := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem walkV : ∀ (x : List Bool) (e : ETHC2Gen.Em) (cy : Bool) (r : Ret) (a R b u n W o : List Bool),
    Runs uspec (.run (.Wk e cy r) ![a, R, b, u, x, n, W, o])
      (.run (.Rs .V r) ![a, (ETHC2Gen.emitW e x).reverse ++ R, b, u, [], n,
        (ETHC2Gen.incStream cy x).reverse ++ W, o]) (x.length + 1)
  | [], e, cy, r, a, R, b, u, n, W, o => by
    apply Runs.single
    simp [step, popS, ETHC2Gen.emitW, ETHC2Gen.incStream]
    try (funext k; fin_cases k <;> simp)
  | y :: x, e, cy, r, a, R, b, u, n, W, o => by
    have h1 : Runs uspec (.run (.Wk e cy r) ![a, R, b, u, y :: x, n, W, o])
        (.run (.Wk e (cy && y) r) ![a, ETHC2Gen.emb e y ++ R, b, u, x, n,
          xor cy y :: W, o]) 1 := by sm_step
    have h2 := walkV x e (cy && y) r a (ETHC2Gen.emb e y ++ R) b u n (xor cy y :: W) o
    have e1 : (ETHC2Gen.emitW e x).reverse ++ (ETHC2Gen.emb e y ++ R) =
        (ETHC2Gen.emitW e (y :: x)).reverse ++ R := by
      cases e <;> simp [ETHC2Gen.emitW]
    have e2 : (ETHC2Gen.incStream (cy && y) x).reverse ++ xor cy y :: W =
        (ETHC2Gen.incStream cy (y :: x)).reverse ++ W := by
      simp [ETHC2Gen.incStream]
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem passV (x : List Bool) (e : ETHC2Gen.Em) (cy : Bool) (r : Ret) (a R b u n o : List Bool) :
    Runs uspec (.run (.Wk e cy r) ![a, R, b, u, x, n, [], o])
      (.run r.tgt ![a, (ETHC2Gen.emitW e x).reverse ++ R, b, u, ETHC2Gen.incStream cy x, n, [], o])
      (2 * x.length + 2) := by
  have h1 := walkV x e cy r a R b u n [] o
  have h2 := rsV ((ETHC2Gen.incStream cy x).reverse ++ []) r a ((ETHC2Gen.emitW e x).reverse ++ R) b u
    [] n o
  simp only [List.append_nil, List.reverse_reverse, List.length_reverse,
    ETHC2Gen.incStream_length] at h1 h2
  exact (h1.trans h2).cast (by omega)

theorem passV_bit (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs uspec (.run (.Wk .bit true r) ![a, R, b, u, ETHC2Gen.bf S v, n, [], o])
      (.run r.tgt ![a, (ETHC2Gen.bf S v).reverse ++ R, b, u, ETHC2Gen.bf S (v + 1), n, [], o])
      (2 * S + 2) := by
  have h := passV (ETHC2Gen.bf S v) .bit true r a R b u n o
  rw [ETHC2Gen.emitW_bit, ETHC2Gen.incStream_bf, ETHC2Gen.bf_length] at h
  exact h

theorem passV_zero (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs uspec (.run (.Wk .zero false r) ![a, R, b, u, ETHC2Gen.bf S v, n, [], o])
      (.run r.tgt ![a, List.replicate S false ++ R, b, u, ETHC2Gen.bf S v, n, [], o]) (2 * S + 2) := by
  have h := passV (ETHC2Gen.bf S v) .zero false r a R b u n o
  rw [ETHC2Gen.emitW_zero, ETHC2Gen.incStream_false, ETHC2Gen.bf_length,
    List.reverse_replicate] at h
  exact h

theorem passV_skip (S v : ℕ) (r : Ret) (a R b u n o : List Bool) :
    Runs uspec (.run (.Wk .skip true r) ![a, R, b, u, ETHC2Gen.bf S v, n, [], o])
      (.run r.tgt ![a, R, b, u, ETHC2Gen.bf S (v + 1), n, [], o]) (2 * S + 2) := by
  have h := passV (ETHC2Gen.bf S v) .skip true r a R b u n o
  rw [ETHC2Gen.emitW_skip, ETHC2Gen.incStream_bf, ETHC2Gen.bf_length] at h
  simpa using h

/-! ## Headers: copy `1^k 0` keeping `1^(k-1)` on K, then read `1^(n+4) 0` with two counters -/

theorem h0_run (w : List Bool) :
    Runs uspec (.run .H0 ![true :: w, [], [], [], [], [], [], []])
      (.run .H1 ![w, [true], [], [], [], [], [], []]) 1 := by sm_step

theorem h1_loop : ∀ (j : ℕ) (w R K : List Bool),
    Runs uspec (.run .H1 ![List.replicate j true ++ false :: w, R, [], [], [], K, [], []])
      (.run .H ![w, false :: (List.replicate j true ++ R), [], [], [], List.replicate j true ++ K, [], []])
      (j + 1)
  | 0, w, R, K => by sm_step
  | j + 1, w, R, K => by
    have h1 : Runs uspec (.run .H1 ![List.replicate (j + 1) true ++ false :: w, R, [], [], [], K, [], []])
        (.run .H1 ![List.replicate j true ++ false :: w, true :: R, [], [], [], true :: K, [], []]) 1 := by
      sm_step
    have h := h1_loop j w (true :: R) (true :: K)
    have e1 : ∀ l : List Bool, List.replicate j true ++ true :: l = List.replicate (j + 1) true ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    rw [e1, e1] at h
    exact (h1.trans h).cast (by omega)

theorem inc_pop : ∀ (j : ℕ) (a R r u K t : List Bool),
    Runs uspec (.run .Inc ![a, R, List.replicate j true ++ r, u, [], K, t, []])
      (.run .Inc ![a, R, r, u, [], K, List.replicate j false ++ t, []]) j
  | 0, a, R, r, u, K, t => by simpa using Runs.refl uspec _
  | j + 1, a, R, r, u, K, t => by
    have h1 : Runs uspec (.run .Inc ![a, R, List.replicate (j + 1) true ++ r, u, [], K, t, []])
        (.run .Inc ![a, R, List.replicate j true ++ r, u, [], K, false :: t, []]) 1 := by
      sm_step
    have := h1.trans (inc_pop j a R r u K (false :: t))
    simpa [Nat.add_comm, List.replicate_succ', List.append_assoc] using this

theorem inc_runs (a R u K : List Bool) (m : ℕ) : ∃ t ≤ 2 * m + 2,
    Runs uspec (.run .Inc ![a, R, Nat.bits m, u, [], K, [], []])
      (.run .H ![a, R, Nat.bits (m + 1), u, [], K, [], []]) t := by
  obtain ⟨j, r, hc, hr⟩ := split_ones (Nat.bits m)
  have hj : j ≤ m := by
    have := bits_length_le m
    rw [hc] at this; simp at this; omega
  rw [bits_succ, hc, incL_ones]
  have h1 := inc_pop j a R r u K []
  rw [List.append_nil] at h1
  rcases hr with rfl | ⟨r', rfl⟩
  · have h2 : Runs uspec (.run .Inc ![a, R, [], u, [], K, List.replicate j false, []])
        (.run (.Rs .B .hdr) ![a, R, [true], u, [], K, List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsB (List.replicate j false) .hdr a R [true] u [] K []
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩
  · have h2 : Runs uspec (.run .Inc ![a, R, false :: r', u, [], K, List.replicate j false, []])
        (.run (.Rs .B .hdr) ![a, R, true :: r', u, [], K, List.replicate j false, []]) 1 := by
      sm_step
    have h3 := rsB (List.replicate j false) .hdr a R (true :: r') u [] K []
    simp only [List.reverse_replicate, List.length_replicate, Ret.tgt] at h3
    exact ⟨j + 1 + (j + 1), by omega, (h1.trans h2).trans h3⟩

theorem hdr_loop : ∀ (j m : ℕ) (rest acc u K : List Bool), ∃ t ≤ j * (2 * (m + j) + 3) + 1,
    Runs uspec (.run .H ![List.replicate j true ++ false :: rest, acc, Nat.bits m, u, [], K, [], []])
      (.run .C ![rest, false :: (List.replicate j true ++ acc), Nat.bits (m + j),
        List.replicate j true ++ u, [], K, [], []]) t
  | 0, m, rest, acc, u, K => ⟨1, by omega, by sm_step⟩
  | j + 1, m, rest, acc, u, K => by
    have h1 : Runs uspec (.run .H ![List.replicate (j + 1) true ++ false :: rest, acc, Nat.bits m, u,
          [], K, [], []])
        (.run .Inc ![List.replicate j true ++ false :: rest, true :: acc, Nat.bits m, true :: u,
          [], K, [], []]) 1 := by
      sm_step
    obtain ⟨t₂, ht₂, h2⟩ := inc_runs (List.replicate j true ++ false :: rest) (true :: acc)
      (true :: u) K m
    obtain ⟨t₃, ht₃, h3⟩ := hdr_loop j (m + 1) rest (true :: acc) (true :: u) K
    have e1 : ∀ l : List Bool, List.replicate j true ++ true :: l = List.replicate (j + 1) true ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    have e2 : m + 1 + j = m + (j + 1) := by omega
    rw [e1, e1, e2] at h3
    refine ⟨1 + t₂ + t₃, ?_, (h1.trans h2).trans h3⟩
    have : t₃ ≤ j * (2 * (m + (j + 1)) + 3) + 1 := by rw [← e2]; exact ht₃
    nlinarith

theorem c_loop : ∀ (w R B u K : List Bool),
    Runs uspec (.run .C ![w, R, B, u, [], K, [], []])
      (.run .Z ![[], w.reverse ++ R, B, u, [], K, [], []]) (w.length + 1)
  | [], R, B, u, K => by sm_step
  | b :: w, R, B, u, K => by
    have h1 : Runs uspec (.run .C ![b :: w, R, B, u, [], K, [], []])
        (.run .C ![w, b :: R, B, u, [], K, [], []]) 1 := by sm_step
    have h := c_loop w (b :: R) B u K
    have e1 : w.reverse ++ b :: R = (b :: w).reverse ++ R := by simp
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem z_loop (R u K : List Bool) : ∀ (x V : List Bool),
    Runs uspec (.run .Z ![[], R, x, u, V, K, [], []])
      (.run (.D 0) ![[], R, [], u, List.replicate x.length false ++ V, K, [], []]) (x.length + 1)
  | [], V => by sm_step
  | b :: x, V => by
    have h1 : Runs uspec (.run .Z ![[], R, b :: x, u, V, K, [], []])
        (.run .Z ![[], R, x, u, false :: V, K, [], []]) 1 := by sm_step
    have h := z_loop R u K x (false :: V)
    have e1 : ∀ l : List Bool, List.replicate x.length false ++ false :: l =
        List.replicate (b :: x).length false ++ l := by
      intro l; simp [List.replicate_succ', List.append_assoc]
    rw [e1] at h
    exact (h1.trans h).cast (by simp only [List.length_cons]; omega)

theorem d_run (a R V K U : List Bool) :
    Runs uspec (.run (.D 0) ![a, R, [], true :: true :: true :: U, V, K, [], []])
      (.run .I ![a, R, [], U, V, K, [], []]) 3 := by
  have h1 : Runs uspec (.run (.D 0) ![a, R, [], true :: true :: true :: U, V, K, [], []])
      (.run (.D 1) ![a, R, [], true :: true :: U, V, K, [], []]) 1 := by sm_step
  have h2 : Runs uspec (.run (.D 1) ![a, R, [], true :: true :: U, V, K, [], []])
      (.run (.D 2) ![a, R, [], true :: U, V, K, [], []]) 1 := by sm_step
  have h3 : Runs uspec (.run (.D 2) ![a, R, [], true :: U, V, K, [], []])
      (.run .I ![a, R, [], U, V, K, [], []]) 1 := by sm_step
  exact (h1.trans h2).trans h3

/-! ## Counting V up to `n+1` -/

theorem i_loop (S : ℕ) (K : List Bool) : ∀ (k v : ℕ) (R : List Bool),
    Runs uspec (.run .I ![[], R, [], List.replicate k true, ETHC2Gen.bf S v, K, [], []])
      (.run (.P 0) ![[], R, [], [], ETHC2Gen.bf S (v + k), K, [], []]) (k * (2 * S + 3) + 1)
  | 0, v, R => by
    refine (Runs.single ?_).cast (by simp)
    simp [step, popS]
    try (funext k; fin_cases k <;> simp)
  | k + 1, v, R => by
    have h1 : Runs uspec (.run .I ![[], R, [], List.replicate (k + 1) true, ETHC2Gen.bf S v, K, [], []])
        (.run (.Wk .skip true .iI) ![[], R, [], List.replicate k true, ETHC2Gen.bf S v, K,
          [], []]) 1 := by sm_step
    have h2 := passV_skip S v .iI [] R [] (List.replicate k true) K []
    simp only [Ret.tgt] at h2
    have h3 := i_loop S K k (v + 1) R
    have e2 : v + 1 + k = v + (k + 1) := by omega
    rw [e2] at h3
    exact ((h1.trans h2).trans h3).cast (by ring)

/-! ## A unit clause -/

/-- A unit clause at `m + 1` positions: slot `v`, then `m` empty positions. -/
def uc (S m v : ℕ) : List Bool :=
  (false :: ETHC2Gen.bf S v) ++ List.replicate (m * (S + 1)) false

theorem rep_merge (a c : ℕ) (b : Bool) (l : List Bool) :
    List.replicate a b ++ (List.replicate c b ++ b :: l) = List.replicate (a + c + 1) b ++ l := by
  rw [show b :: l = List.replicate 1 b ++ l from rfl, ← List.append_assoc, ← List.append_assoc,
    List.replicate_append_replicate, List.replicate_append_replicate]

theorem e_loop (j : Fin 4) (S w : ℕ) : ∀ (m : ℕ) (R X : List Bool),
    Runs uspec (.run (.E j) ![[], R, X, [], ETHC2Gen.bf S w, List.replicate m true, [], []])
      (.run (.E j) ![[], List.replicate (m * (S + 1)) false ++ R, List.replicate m true ++ X, [],
        ETHC2Gen.bf S w, [], [], []]) (m * (2 * S + 3))
  | 0, R, X => by simpa using Runs.refl uspec _
  | m + 1, R, X => by
    have h1 : Runs uspec (.run (.E j) ![[], R, X, [], ETHC2Gen.bf S w, List.replicate (m + 1) true, [], []])
        (.run (.Wk .zero false (.u j)) ![[], false :: R, true :: X, [], ETHC2Gen.bf S w,
          List.replicate m true, [], []]) 1 := by sm_step
    have h2 := passV_zero S w (.u j) [] (false :: R) (true :: X) [] (List.replicate m true) []
    simp only [Ret.tgt] at h2
    have h3 := e_loop j S w m (List.replicate S false ++ false :: R) (true :: X)
    have e1 : List.replicate m true ++ true :: X = List.replicate (m + 1) true ++ X := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : List.replicate (m * (S + 1)) false ++ (List.replicate S false ++ false :: R) =
        List.replicate ((m + 1) * (S + 1)) false ++ R := by
      rw [rep_merge]; congr 2; ring
    rw [e1, e2] at h3
    exact ((h1.trans h2).trans h3).cast (by ring)

theorem q_loop (j : Fin 4) (R V : List Bool) : ∀ (m : ℕ) (K : List Bool),
    Runs uspec (.run (.Q j) ![[], R, List.replicate m true, [], V, K, [], []])
      (.run (.Nx j) ![[], R, [], [], V, List.replicate m true ++ K, [], []]) (m + 1)
  | 0, K => by sm_step
  | m + 1, K => by
    have h1 : Runs uspec (.run (.Q j) ![[], R, List.replicate (m + 1) true, [], V, K, [], []])
        (.run (.Q j) ![[], R, List.replicate m true, [], V, true :: K, [], []]) 1 := by sm_step
    have h := q_loop j R V m (true :: K)
    have e1 : List.replicate m true ++ true :: K = List.replicate (m + 1) true ++ K := by
      simp [List.replicate_succ', List.append_assoc]
    rw [e1] at h
    exact (h1.trans h).cast (by omega)

theorem unit_run (j : Fin 4) (S v m : ℕ) (R : List Bool) :
    Runs uspec (.run (.P j) ![[], R, [], [], ETHC2Gen.bf S v, List.replicate m true, [], []])
      (.run (.Nx j) ![[], (uc S m v).reverse ++ R, [], [], ETHC2Gen.bf S (v + 1),
        List.replicate m true, [], []]) (2 * S + m * (2 * S + 3) + m + 5) := by
  have h1 : Runs uspec (.run (.P j) ![[], R, [], [], ETHC2Gen.bf S v, List.replicate m true, [], []])
      (.run (.Wk .bit true (.u j)) ![[], false :: R, [], [], ETHC2Gen.bf S v,
        List.replicate m true, [], []]) 1 := by sm_step
  have h2 := passV_bit S v (.u j) [] (false :: R) [] [] (List.replicate m true) []
  simp only [Ret.tgt] at h2
  have h3 := e_loop j S (v + 1) m ((ETHC2Gen.bf S v).reverse ++ false :: R) []
  rw [List.append_nil] at h3
  have h4 : Runs uspec (.run (.E j) ![[], List.replicate (m * (S + 1)) false ++
        ((ETHC2Gen.bf S v).reverse ++ false :: R), List.replicate m true, [], ETHC2Gen.bf S (v + 1),
        [], [], []])
      (.run (.Q j) ![[], List.replicate (m * (S + 1)) false ++
        ((ETHC2Gen.bf S v).reverse ++ false :: R), List.replicate m true, [], ETHC2Gen.bf S (v + 1),
        [], [], []]) 1 := by sm_step
  have h5 := q_loop j (List.replicate (m * (S + 1)) false ++
    ((ETHC2Gen.bf S v).reverse ++ false :: R)) (ETHC2Gen.bf S (v + 1)) m []
  rw [List.append_nil] at h5
  have e : List.replicate (m * (S + 1)) false ++ ((ETHC2Gen.bf S v).reverse ++ false :: R) =
      (uc S m v).reverse ++ R := by
    simp [uc, List.append_assoc]
  rw [e] at h3 h4 h5
  exact ((((h1.trans h2).trans h3).trans h4).trans h5).cast (by ring)

theorem nx_run0 (R V K : List Bool) :
    Runs uspec (.run (.Nx 0) ![[], R, [], [], V, K, [], []]) (.run (.P 1) ![[], R, [], [], V, K, [], []]) 1 := by
  sm_step

theorem nx_run1 (R V K : List Bool) :
    Runs uspec (.run (.Nx 1) ![[], R, [], [], V, K, [], []]) (.run (.P 2) ![[], R, [], [], V, K, [], []]) 1 := by
  sm_step

theorem nx_run2 (R V K : List Bool) :
    Runs uspec (.run (.Nx 2) ![[], R, [], [], V, K, [], []]) (.run (.P 3) ![[], R, [], [], V, K, [], []]) 1 := by
  sm_step

theorem nx_run3 (R V K : List Bool) :
    Runs uspec (.run (.Nx 3) ![[], R, [], [], V, K, [], []]) (.run .ClV ![[], R, [], [], V, K, [], []]) 1 := by
  sm_step

/-! ## Clean-up and output -/

theorem clv_loop (R K : List Bool) : ∀ x : List Bool,
    Runs uspec (.run .ClV ![[], R, [], [], x, K, [], []]) (.run .ClK ![[], R, [], [], [], K, [], []])
      (x.length + 1)
  | [] => by sm_step
  | b :: x => by
    have h1 : Runs uspec (.run .ClV ![[], R, [], [], b :: x, K, [], []])
        (.run .ClV ![[], R, [], [], x, K, [], []]) 1 := by sm_step
    exact (h1.trans (clv_loop R K x)).cast (by simp only [List.length_cons]; omega)

theorem clk_loop (R : List Bool) : ∀ x : List Bool,
    Runs uspec (.run .ClK ![[], R, [], [], [], x, [], []]) (.run .Fl ![[], R, [], [], [], [], [], []])
      (x.length + 1)
  | [] => by sm_step
  | b :: x => by
    have h1 : Runs uspec (.run .ClK ![[], R, [], [], [], b :: x, [], []])
        (.run .ClK ![[], R, [], [], [], x, [], []]) 1 := by sm_step
    exact (h1.trans (clk_loop R x)).cast (by simp only [List.length_cons]; omega)

theorem fl_loop : ∀ (R O : List Bool),
    Runs uspec (.run .Fl ![[], R, [], [], [], [], [], O])
      (.done ![[], [], [], [], [], [], [], R.reverse ++ O]) (R.length + 1)
  | [], O => by sm_step
  | x :: R, O => by
    have h : Runs uspec (.run .Fl ![[], x :: R, [], [], [], [], [], O])
        (.run .Fl ![[], R, [], [], [], [], [], x :: O]) 1 := by sm_step
    have h' := fl_loop R (x :: O)
    have e : R.reverse ++ x :: O = (x :: R).reverse ++ O := by simp
    rw [e] at h'
    exact (h.trans h').cast (by simp only [List.length_cons]; omega)

/-! ## The whole run -/

theorem unitBits_eq (m n : ℕ) : unitBits (m + 1) n =
    uc (Nat.size (n + 4)) m (n + 1) ++ uc (Nat.size (n + 4)) m (n + 1 + 1) ++
    uc (Nat.size (n + 4)) m (n + 1 + 1 + 1) ++ uc (Nat.size (n + 4)) m (n + 1 + 1 + 1 + 1) := by
  unfold unitBits
  rw [show List.range 4 = [0, 1, 2, 3] from rfl]
  simp [uc, List.append_assoc]

theorem uc_length (S m v : ℕ) : (uc S m v).length = S + 1 + m * (S + 1) := by
  simp [uc, ETHC2Gen.bf_length]; ring

theorem upd8 (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (0 : Fin 8) w = ![w, [], [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl

theorem upd8' (w : List Bool) :
    Function.update (fun _ => ([] : List Bool)) (7 : Fin 8) w = ![[], [], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

theorem units_runs (k n : ℕ) (hk : 1 ≤ k) (rest : List Bool) :
    ∃ t ≤ 1000 * (n + k + 1) ^ 2 + 4 * rest.length + 1000,
    Runs uspec (.run .H0 ![List.replicate k true ++ false :: (List.replicate (n + 4) true ++ false :: rest),
        [], [], [], [], [], [], []])
      (.done ![[], [], [], [], [], [], [], List.replicate k true ++ false ::
        (List.replicate (n + 4) true ++ false :: (rest ++ unitBits k n))]) t := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨S, hS⟩ : ∃ S, Nat.size (n + 4) = S := ⟨_, rfl⟩
  have hSb : (Nat.bits (n + 4)).length = S := by rw [Nat.size_eq_bits_len, hS]
  have hSle : S ≤ n + 4 := by rw [← hSb]; exact bits_length_le _
  have hU := unitBits_eq m n
  rw [hS] at hU
  have hin : List.replicate (m + 1) true ++ false :: (List.replicate (n + 4) true ++ false :: rest) =
      true :: (List.replicate m true ++ false :: (List.replicate (n + 4) true ++ false :: rest)) := by
    simp [List.replicate_succ]
  rw [hin]
  have h1 := h0_run (List.replicate m true ++ false :: (List.replicate (n + 4) true ++ false :: rest))
  have h2 := h1_loop m (List.replicate (n + 4) true ++ false :: rest) [true] []
  rw [List.append_nil] at h2
  obtain ⟨R1, hR1⟩ : ∃ R1, R1 = false :: (List.replicate m true ++ [true]) := ⟨_, rfl⟩
  rw [← hR1] at h2
  obtain ⟨t3, ht3, h3⟩ := hdr_loop (n + 4) 0 rest R1 [] (List.replicate m true)
  rw [Nat.zero_bits, Nat.zero_add, List.append_nil] at h3
  have h4 := c_loop rest (false :: (List.replicate (n + 4) true ++ R1)) (Nat.bits (n + 4))
    (List.replicate (n + 4) true) (List.replicate m true)
  obtain ⟨R3, hR3⟩ : ∃ R3, R3 = rest.reverse ++ false :: (List.replicate (n + 4) true ++ R1) := ⟨_, rfl⟩
  rw [← hR3] at h4
  have h5 := z_loop R3 (List.replicate (n + 4) true) (List.replicate m true) (Nat.bits (n + 4)) []
  rw [hSb, List.append_nil, ← ETHC2Gen.bf_zero] at h5
  have h6 := d_run [] R3 (ETHC2Gen.bf S 0) (List.replicate m true) (List.replicate (n + 1) true)
  have hrep : true :: true :: true :: List.replicate (n + 1) true = List.replicate (n + 4) true := rfl
  rw [hrep] at h6
  have h7 := i_loop S (List.replicate m true) (n + 1) 0 R3
  rw [Nat.zero_add] at h7
  have h8 := unit_run 0 S (n + 1) m R3
  have h9 := nx_run0 ((uc S m (n + 1)).reverse ++ R3) (ETHC2Gen.bf S (n + 1 + 1)) (List.replicate m true)
  have h10 := unit_run 1 S (n + 1 + 1) m ((uc S m (n + 1)).reverse ++ R3)
  have h11 := nx_run1 ((uc S m (n + 1 + 1)).reverse ++ ((uc S m (n + 1)).reverse ++ R3))
    (ETHC2Gen.bf S (n + 1 + 1 + 1)) (List.replicate m true)
  have h12 := unit_run 2 S (n + 1 + 1 + 1) m ((uc S m (n + 1 + 1)).reverse ++ ((uc S m (n + 1)).reverse ++ R3))
  have h13 := nx_run2 ((uc S m (n + 1 + 1 + 1)).reverse ++ ((uc S m (n + 1 + 1)).reverse ++
    ((uc S m (n + 1)).reverse ++ R3))) (ETHC2Gen.bf S (n + 1 + 1 + 1 + 1)) (List.replicate m true)
  have h14 := unit_run 3 S (n + 1 + 1 + 1 + 1) m ((uc S m (n + 1 + 1 + 1)).reverse ++
    ((uc S m (n + 1 + 1)).reverse ++ ((uc S m (n + 1)).reverse ++ R3)))
  obtain ⟨R7, hR7⟩ : ∃ R7, R7 = (uc S m (n + 1 + 1 + 1 + 1)).reverse ++ ((uc S m (n + 1 + 1 + 1)).reverse ++
    ((uc S m (n + 1 + 1)).reverse ++ ((uc S m (n + 1)).reverse ++ R3))) := ⟨_, rfl⟩
  rw [← hR7] at h14
  have h15 := nx_run3 R7 (ETHC2Gen.bf S (n + 1 + 1 + 1 + 1 + 1)) (List.replicate m true)
  have h16 := clv_loop R7 (List.replicate m true) (ETHC2Gen.bf S (n + 1 + 1 + 1 + 1 + 1))
  have h17 := clk_loop R7 (List.replicate m true)
  have h18 := fl_loop R7 []
  have hall := ((((((((((((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12).trans h13).trans h14).trans h15).trans h16).trans h17).trans h18
  have eOut : R7.reverse ++ [] = List.replicate (m + 1) true ++ false ::
      (List.replicate (n + 4) true ++ false :: (rest ++ unitBits (m + 1) n)) := by
    rw [hU, hR7, hR3, hR1, show List.replicate (m + 1) true = true :: List.replicate m true from rfl]
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse, List.reverse_replicate,
      List.append_assoc, List.cons_append, List.nil_append, List.singleton_append, List.append_nil,
      List.reverse_nil]
  rw [eOut] at hall
  refine ⟨_, ?_, hall⟩
  have hR7l : R7.length = rest.length + n + m + 7 + 4 * (S + 1 + m * (S + 1)) := by
    rw [hR7, hR3, hR1]
    simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil, uc_length,
      List.length_replicate]
    ring
  simp only [List.length_append, List.length_reverse, List.length_cons, List.length_nil,
    ETHC2Gen.bf_length, hSb, List.length_replicate, hR7l]
  have hnS : n * S ≤ n * (n + 4) := Nat.mul_le_mul_left n hSle
  have hmS : m * S ≤ m * (n + 4) := Nat.mul_le_mul_left m hSle
  nlinarith

/-- The unit-clause machine. -/
noncomputable abbrev unitsTM : Turing.FinTM2 := StackMachine.tm uspec .H0 0 7

/-- **Append the four unit clauses.** -/
theorem units_outputs (k n : ℕ) (hk : 1 ≤ k) (rest : List Bool) :
    ∃ t ≤ 1000 * (n + k + 1) ^ 2 + 4 * rest.length + 1000,
      Nonempty (Turing.TM2OutputsInTime unitsTM
        (List.replicate k true ++ false :: (List.replicate (n + 4) true ++ false :: rest))
        (some (List.replicate k true ++ false :: (List.replicate (n + 4) true ++ false :: (rest ++ unitBits k n)))) t) := by
  obtain ⟨t, ht, h⟩ := units_runs k n hk rest
  refine ⟨t, ht, ⟨⟨⟨t, ?_⟩, le_rfl⟩⟩⟩
  show _ = some (Turing.haltList unitsTM _)
  rw [init_eq, halt_eq, upd8, upd8']
  exact (tm2_iter uspec _ _).trans (congrArg (Option.map StackMachine.emb) h)

end ETHC1Units

#print axioms ETHC1Units.units_outputs
