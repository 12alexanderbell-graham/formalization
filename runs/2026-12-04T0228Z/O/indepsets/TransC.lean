import Closure.TransB
import Closure.StackMachines3

/-!
# O105: reader C's formula translator `TransC`, proved

Reader C writes every number as the Elias gamma code of `n + 1`, most significant digit first,
and a literal's sign after its variable; the frozen code writes `Nat.bits n` (least significant
first) framed, the sign first, a literal count before each clause and a clause count in front.
Pipeline `chFun ∘ runT δT finT qT ∘ brF ∘ runC δG finG .z0 0`:

* `δG` (one-counter transducer): parses the gamma codes (zeros counted up, digits counted down),
  drops the two header numbers, and writes each literal as one block: the digits of `v + 1`
  (most significant first) and the sign, then an end marker;
* `brF` (block reversal): each block becomes sign, then the digits of `v + 1` least significant
  first;
* `δT` (finite-state): writes the frozen literal: the sign, then `v = (v + 1) - 1` by a
  borrow, least significant first, framed (the top digit dropped when the borrow reaches it), a
  clause header before every third literal, one tick per clause;
* `countHeader` writes the clause count.
-/

open OAI.LargeIndependentSets StackMachine StackMachines IndepSetsClosure TM2Compose TransAProof

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TransCProof

/-! ## Gamma codes and `Nat.bits` -/

theorem toDigits_two (n : ℕ) (hn : 0 < n) :
    (Nat.toDigits 2 n).map (fun c => decide (c = '1')) = (Nat.bits n).reverse := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [Nat.toDigits_eq_ite (by decide)]
    by_cases h2 : n < 2
    · have : n = 1 := by omega
      subst this
      simp [bits1]
    · rw [if_neg h2, List.map_append, ih (n / 2) (by omega) (by omega)]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
      · rw [Nat.bit0_bits k (by omega)]
        have : 2 * k / 2 = k := by omega
        have h0 : 2 * k % 2 = 0 := by omega
        simp [this, h0]
      · rw [Nat.bit1_bits k]
        have : (2 * k + 1) / 2 = k := by omega
        have h1 : (2 * k + 1) % 2 = 1 := by omega
        simp [this, h1]

theorem bits_last : ∀ n : ℕ, 0 < n → ∃ r, (Nat.bits n).reverse = true :: r
  | n, hn => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · have hk : k ≠ 0 := by omega
      rw [Nat.bit0_bits k hk]
      obtain ⟨r, hr⟩ := bits_last k (by omega)
      exact ⟨r ++ [false], by simp [hr]⟩
    · rw [Nat.bit1_bits k]
      by_cases hk : k = 0
      · subst hk; exact ⟨[], by simp⟩
      · obtain ⟨r, hr⟩ := bits_last k (by omega)
        exact ⟨r ++ [true], by simp [hr]⟩

/-- The gamma digits of `m + 1`, most significant first. -/
def gam (m : ℕ) : List Bool := (Nat.bits (m + 1)).reverse

theorem encNat_eq (m : ℕ) : ReaderC.encNat m = List.replicate ((gam m).length - 1) false ++ gam m := by
  have h := toDigits_two (m + 1) (by omega)
  have hl : (Nat.toDigits 2 (m + 1)).length = (gam m).length := by
    rw [gam, ← h, List.length_map]
  simp only [ReaderC.encNat, hl, h, gam]

/-! ## One-counter transducers: generic running lemmas -/

section Gen
variable {Qc : Type} (δc : Qc → Bool → Bool → Qc × List Bool × Op) (fin : Qc → List Bool)

def runNF : Qc → ℕ → List Bool → List Bool
  | _, _, [] => []
  | q, n, b :: bs => (δc q b (n == 0)).2.1 ++ runNF (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs

def aft : Qc → ℕ → List Bool → Qc × ℕ
  | q, n, [] => (q, n)
  | q, n, b :: bs => aft (δc q b (n == 0)).1 ((δc q b (n == 0)).2.2.apply n) bs

theorem runC_append : ∀ (q : Qc) (n : ℕ) (a b : List Bool),
    runC δc fin q n (a ++ b) = runNF δc q n a ++ runC δc fin (aft δc q n a).1 (aft δc q n a).2 b
  | q, n, [], b => rfl
  | q, n, x :: a, b => by simp [runC, runNF, aft, runC_append _ _ a b]

theorem runNF_append : ∀ (q : Qc) (n : ℕ) (a b : List Bool),
    runNF δc q n (a ++ b) = runNF δc q n a ++ runNF δc (aft δc q n a).1 (aft δc q n a).2 b
  | q, n, [], b => rfl
  | q, n, x :: a, b => by simp [runNF, aft, runNF_append _ _ a b]

theorem aft_append : ∀ (q : Qc) (n : ℕ) (a b : List Bool),
    aft δc q n (a ++ b) = aft δc (aft δc q n a).1 (aft δc q n a).2 b
  | q, n, [], b => rfl
  | q, n, x :: a, b => by simp [aft, aft_append _ _ a b]

end Gen

/-! ## Left pass: parse the gamma codes -/

inductive GQ | z0 | z1 | z2 | d0 | d1 | d2
  deriving DecidableEq

instance : Fintype GQ where
  elems := {.z0, .z1, .z2, .d0, .d1, .d2}
  complete := fun x => by cases x <;> simp

def δG : GQ → Bool → Bool → GQ × List Bool × Op
  | .z0, false, _ => (.z0, [], .inc)
  | .z0, true, _ => (.d0, [], .keep)
  | .z1, false, _ => (.z1, [], .inc)
  | .z1, true, _ => (.d1, [], .keep)
  | .z2, false, _ => (.z2, [], .inc)
  | .z2, true, _ => (.d2, [false, true], .keep)
  | .d0, _, false => (.d0, [], .dec)
  | .d1, _, false => (.d1, [], .dec)
  | .d2, b, false => (.d2, [false, b], .dec)
  | .d0, false, true => (.z1, [], .inc)
  | .d0, true, true => (.d1, [], .keep)
  | .d1, false, true => (.z2, [], .inc)
  | .d1, true, true => (.d2, [false, true], .keep)
  | .d2, b, true => (.z2, [false, b, true, true], .keep)

def finG : GQ → List Bool := fun _ => []

theorem bound_δG : ∀ q b z, (δG q b z).2.1.length ≤ 4 := by decide
theorem bound_finG : ∀ q, (finG q).length ≤ 4 := by decide

/-- Zero-phase state and digit-phase state of field `k`, and what the field writes. -/
def zst : Fin 3 → GQ | 0 => .z0 | 1 => .z1 | 2 => .z2
def dst : Fin 3 → GQ | 0 => .d0 | 1 => .d1 | 2 => .d2
def wr (k : Fin 3) (x : List Bool) : List Bool := if k = 2 then P x else []

theorem zeros_run (k : Fin 3) : ∀ (z n : ℕ),
    runNF δG (zst k) n (List.replicate z false) = [] ∧
      aft δG (zst k) n (List.replicate z false) = (zst k, n + z)
  | 0, n => by simp [runNF, aft]
  | z + 1, n => by
    obtain ⟨h1, h2⟩ := zeros_run k z (n + 1)
    fin_cases k <;>
    · simp only [List.replicate_succ, runNF, aft, zst, δG, Op.apply] at h1 h2 ⊢
      simp only [h1, h2]; simp; omega

theorem digits_run (k : Fin 3) : ∀ ds : List Bool,
    runNF δG (dst k) ds.length ds = wr k ds ∧ aft δG (dst k) ds.length ds = (dst k, 0)
  | [] => by simp [runNF, aft, wr, P]
  | d :: ds => by
    obtain ⟨h1, h2⟩ := digits_run k ds
    fin_cases k <;>
    · simp only [List.length_cons, runNF, aft, dst, δG, Op.apply, Nat.add_one_ne_zero,
        beq_iff_eq, decide_false, Nat.add_sub_cancel, wr] at h1 h2 ⊢
      simp [h1, h2, P]

theorem gamma_run (k : Fin 3) (m : ℕ) :
    runNF δG (zst k) 0 (ReaderC.encNat m) = wr k (gam m) ∧
      aft δG (zst k) 0 (ReaderC.encNat m) = (dst k, 0) := by
  obtain ⟨r, hr⟩ := bits_last (m + 1) (by omega)
  have hg : gam m = true :: r := hr
  rw [encNat_eq, hg]
  simp only [List.length_cons, Nat.add_sub_cancel]
  obtain ⟨z1, z2⟩ := zeros_run k r.length 0
  obtain ⟨d1, d2⟩ := digits_run k r
  have e : true :: r = [true] ++ r := rfl
  rw [e, runNF_append, aft_append, z1, z2, Nat.zero_add, runNF_append, aft_append]
  have s : runNF δG (zst k) r.length [true] = wr k [true] ∧
      aft δG (zst k) r.length [true] = (dst k, r.length) := by
    fin_cases k <;> simp [runNF, aft, zst, dst, δG, Op.apply, wr, P]
  rw [s.1, s.2, d1, d2]
  refine ⟨?_, rfl⟩
  fin_cases k <;> simp [wr, P]

theorem d0_z1 (w : List Bool) : runC δG finG .d0 0 w = runC δG finG .z1 0 w := by
  rcases w with _ | ⟨b, w⟩
  · rfl
  · cases b <;> rfl

theorem d1_z2 (w : List Bool) : runC δG finG .d1 0 w = runC δG finG .z2 0 w := by
  rcases w with _ | ⟨b, w⟩
  · rfl
  · cases b <;> rfl

/-- A literal of reader C's code. -/
def litC (l : ReaderC.Lit) : List Bool := ReaderC.encNat l.1 ++ [l.2]

/-- What the left pass writes for it: one block. -/
def litG (l : ReaderC.Lit) : List Bool := P (gam l.1 ++ [l.2]) ++ [true, true]

theorem lit_runG (l : ReaderC.Lit) :
    runNF δG .z2 0 (litC l) = litG l ∧ aft δG .z2 0 (litC l) = (.z2, 0) := by
  obtain ⟨g1, g2⟩ := gamma_run 2 l.1
  simp only [zst, dst, wr, if_pos rfl] at g1 g2
  rw [litC, runNF_append, aft_append, g1, g2]
  refine ⟨?_, ?_⟩ <;> simp [runNF, aft, δG, litG, P, Op.apply]

theorem lits_runG : ∀ ls : List ReaderC.Lit,
    runNF δG .z2 0 (ls.flatMap litC) = ls.flatMap litG ∧ aft δG .z2 0 (ls.flatMap litC) = (.z2, 0)
  | [] => by simp [runNF, aft]
  | l :: ls => by
    obtain ⟨h1, h2⟩ := lit_runG l
    obtain ⟨i1, i2⟩ := lits_runG ls
    rw [List.flatMap_cons, runNF_append, aft_append, h1, h2, i1, i2]
    simp

theorem formula_runG (φ : ReaderC.CNF3) :
    runC δG finG .z0 0 (ReaderC.encCNF φ) = (φ.clauses.flatMap id).flatMap litG := by
  have hL : φ.clauses.flatMap (fun c => c.flatMap fun l => ReaderC.encNat l.1 ++ [l.2]) =
      (φ.clauses.flatMap id).flatMap litC := by
    rw [List.flatMap_assoc]; rfl
  rw [ReaderC.encCNF, List.append_assoc, runC_append]
  obtain ⟨a1, a2⟩ := gamma_run 0 φ.nvars
  simp only [zst, dst] at a1 a2
  rw [a1, a2, d0_z1, runC_append]
  obtain ⟨b1, b2⟩ := gamma_run 1 φ.clauses.length
  simp only [zst, dst] at b1 b2
  rw [b1, b2, d1_z2, hL]
  have : runC δG finG .z2 0 ((φ.clauses.flatMap id).flatMap litC) =
      runNF δG .z2 0 ((φ.clauses.flatMap id).flatMap litC) ++
        finG (aft δG .z2 0 ((φ.clauses.flatMap id).flatMap litC)).1 := by
    have := runC_append δG finG .z2 0 ((φ.clauses.flatMap id).flatMap litC) []
    simpa [runC] using this
  rw [this, (lits_runG _).1]
  simp [wr, finG]

/-! ## Block reversal of the left output -/

theorem brAux_P : ∀ (x acc w : List Bool), brAux acc (P x ++ w) = brAux (x.reverse ++ acc) w
  | [], acc, w => rfl
  | d :: x, acc, w => by
    simp only [P, List.flatMap_cons, List.cons_append, List.nil_append] at *
    rw [brAux]
    have := brAux_P x (d :: acc) w
    simp only [P] at this
    rw [this]
    simp

/-- A literal block after the reversal: sign, then the digits of `v + 1`, least significant first. -/
def litB (l : ReaderC.Lit) : List Bool := P (l.2 :: Nat.bits (l.1 + 1)) ++ [true, true]

theorem br_lits : ∀ ls : List ReaderC.Lit, brF (ls.flatMap litG) = ls.flatMap litB
  | [] => rfl
  | l :: ls => by
    have ih := br_lits ls
    simp only [brF] at ih ⊢
    rw [List.flatMap_cons, litG, List.append_assoc, brAux_P]
    simp only [List.cons_append, List.nil_append, brAux, ih]
    simp [litB, gam, PE, P]

/-! ## Right pass: sign first, decrement, frame, clause headers -/

section GenT
variable {Qt : Type} (δt : Qt → Bool → Qt × List Bool)

def runNT : Qt → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => (δt q b).2 ++ runNT (δt q b).1 bs

def aftT : Qt → List Bool → Qt
  | q, [] => q
  | q, b :: bs => aftT (δt q b).1 bs

theorem runT_eqT (fin : Qt → List Bool) : ∀ (q : Qt) (w : List Bool),
    runT δt fin q w = runNT δt q w ++ fin (aftT δt q w)
  | q, [] => by simp [runT, runNT, aftT]
  | q, b :: bs => by simp [runT, runNT, aftT, runT_eqT fin _ bs]

theorem runNT_append : ∀ (q : Qt) (a b : List Bool),
    runNT δt q (a ++ b) = runNT δt q a ++ runNT δt (aftT δt q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [runNT, aftT, runNT_append _ a b]

theorem aftT_append : ∀ (q : Qt) (a b : List Bool), aftT δt q (a ++ b) = aftT δt (aftT δt q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [aftT, aftT_append _ a b]

end GenT

def hdr3L : List Bool := [true, true, true, true, false]

theorem nameBits3 : nameBits 3 = hdr3L := by simp [nameBits, bits3, frame, hdr3L]

/-- State: pending first bit of a pair, in the digits, borrow, held output bit, literal index. -/
abbrev St := Option Bool × Bool × Bool × Option Bool × Fin 3

def δT : St → Bool → St × List Bool
  | (none, r), b => ((some b, r), [])
  | (some false, false, _, _, i), y =>
      ((none, true, true, none, i), (if i = 0 then [true, true] ++ P hdr3L else []) ++ P [y])
  | (some false, true, br, h, i), y =>
      ((none, true, br && !y, some (xor y br), i), match h with
        | some c => P [true, c]
        | none => [])
  | (some true, _, _, h, i), _ =>
      ((none, false, true, none, i + 1), (if h = some true then P [true, true] else []) ++ P [false])

def finT : St → List Bool := fun _ => []

def qT : St := (none, false, true, none, 0)

theorem bound_δT : ∀ q b, (δT q b).2.length ≤ 16 := by decide
theorem bound_finT : ∀ q, (finT q).length ≤ 16 := by decide

/-- What the digit phase writes (before pair encoding). -/
def decOut : Bool → Option Bool → List Bool → List Bool
  | _, h, [] => (if h = some true then [true, true] else []) ++ [false]
  | b, h, y :: ys => (match h with
      | some c => [true, c]
      | none => []) ++ decOut (b && !y) (some (xor y b)) ys

theorem P_append (x y : List Bool) : P (x ++ y) = P x ++ P y := by simp [P]

theorem digits_runT : ∀ (ys : List Bool) (b : Bool) (h : Option Bool) (i : Fin 3),
    runNT δT (none, true, b, h, i) (P ys ++ [true, true]) = P (decOut b h ys) ∧
      aftT δT (none, true, b, h, i) (P ys ++ [true, true]) = (none, false, true, none, i + 1)
  | [], b, h, i => by
    refine ⟨?_, ?_⟩
    · simp only [P, List.flatMap_nil, List.nil_append, runNT, δT, decOut, List.append_nil]
      by_cases hh : h = some true <;> simp [hh, P]
    · simp [P, runNT, aftT, δT]
  | y :: ys, b, h, i => by
    obtain ⟨h1, h2⟩ := digits_runT ys (b && !y) (some (xor y b)) i
    simp only [P, List.flatMap_cons, List.cons_append, List.nil_append] at h1 h2 ⊢
    refine ⟨?_, ?_⟩
    · simp only [runNT, δT, List.nil_append, h1, decOut]
      rcases h with _ | c
      · simp
      · simp [P]
    · simp only [aftT, δT, h2]

theorem frame_eq : ∀ bs : List Bool, frame bs = bs.flatMap (fun b => [true, b]) ++ [false]
  | [] => rfl
  | b :: bs => by simp [frame, frame_eq bs]

theorem decOut_copy (c : Bool) : ∀ r : List Bool,
    decOut false (some c) (r ++ [true]) = [true, c] ++ (r ++ [true]).flatMap (fun b => [true, b]) ++ [false]
  | [] => by simp [decOut]
  | y :: r => by
    have := decOut_copy y r
    simp only [List.cons_append, decOut, Bool.false_and, Bool.xor_false] at this ⊢
    rw [this]
    simp

theorem decOut_shift (b c y : Bool) (ys : List Bool) :
    decOut b (some c) (y :: ys) = [true, c] ++ decOut b none (y :: ys) := by
  simp [decOut]

theorem bits_snoc (n : ℕ) (hn : 0 < n) : ∃ r, Nat.bits n = r ++ [true] := by
  obtain ⟨r, hr⟩ := bits_last n hn
  refine ⟨r.reverse, ?_⟩
  have := congrArg List.reverse hr
  simpa using this

theorem decOut_bits : ∀ v : ℕ, decOut true none (Nat.bits (v + 1)) = frame (Nat.bits v)
  | v => by
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' v
    · rw [Nat.bit1_bits]
      simp only [decOut, Bool.true_and, Bool.not_true, Bool.xor_true, Bool.not_true, List.nil_append]
      by_cases hk : k = 0
      · subst hk; simp [decOut, frame]
      · rw [Nat.bit0_bits k hk]
        obtain ⟨r, hr⟩ := bits_snoc k (by omega)
        rw [hr, decOut_copy, frame_eq]
        simp
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, Nat.bit0_bits _ (by omega), Nat.bit1_bits]
      simp only [decOut, Bool.true_and, Bool.not_false, Bool.false_xor, List.nil_append]
      obtain ⟨r, hr⟩ := bits_snoc (k + 1) (by omega)
      have hne : Nat.bits (k + 1) = (r ++ [true]).head! :: (r ++ [true]).tail := by
        rw [hr]; cases r <;> rfl
      rw [hne, decOut_shift, ← hne, decOut_bits k]
      simp [frame]

/-- The frozen literal of a reader-C literal. -/
def flC (l : ReaderC.Lit) : Literal := ⟨l.1, l.2⟩

theorem lit_runT (l : ReaderC.Lit) (b : Bool) (h : Option Bool) (i : Fin 3) :
    runNT δT (none, false, b, h, i) (litB l) =
        (if i = 0 then [true, true] ++ P hdr3L else []) ++ P (literalBits (flC l)) ∧
      aftT δT (none, false, b, h, i) (litB l) = (none, false, true, none, i + 1) := by
  obtain ⟨d1, d2⟩ := digits_runT (Nat.bits (l.1 + 1)) true none i
  have e : litB l = [false, l.2] ++ (P (Nat.bits (l.1 + 1)) ++ [true, true]) := by
    simp [litB, P]
  rw [e, runNT_append, aftT_append]
  have s : runNT δT (none, false, b, h, i) [false, l.2] =
      (if i = 0 then [true, true] ++ P hdr3L else []) ++ P [l.2] ∧
      aftT δT (none, false, b, h, i) [false, l.2] = (none, true, true, none, i) := by
    simp [runNT, aftT, δT]
  rw [s.1, s.2, d1, d2, decOut_bits]
  refine ⟨?_, rfl⟩
  simp [literalBits, flC, nameBits, P]

theorem clause_runT (c : List ReaderC.Lit) (hc : c.length = 3) (b : Bool) (h : Option Bool) :
    runNT δT (none, false, b, h, 0) (c.flatMap litB) =
        [true, true] ++ P (clauseBits (c.map flC)) ∧
      aftT δT (none, false, b, h, 0) (c.flatMap litB) = (none, false, true, none, 0) := by
  match c, hc with
  | [l1, l2, l3], _ =>
    obtain ⟨a1, a2⟩ := lit_runT l1 b h 0
    obtain ⟨b1, b2⟩ := lit_runT l2 true none 1
    obtain ⟨c1, c2⟩ := lit_runT l3 true none 2
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, runNT_append, aftT_append,
      a1, a2] at *
    rw [show (0 : Fin 3) + 1 = 1 from rfl, b1, b2, show (1 : Fin 3) + 1 = 2 from rfl, c1, c2]
    refine ⟨?_, rfl⟩
    simp [clauseBits, nameBits3, P_append, P, List.flatMap_map]

theorem clauses_runT : ∀ (cs : List (List ReaderC.Lit)), (∀ c ∈ cs, c.length = 3) →
    runNT δT qT (cs.flatMap fun c => c.flatMap litB) =
        cs.flatMap (fun c => [true, true] ++ P (clauseBits (c.map flC))) ∧
      aftT δT qT (cs.flatMap fun c => c.flatMap litB) = qT
  | [], _ => by simp [runNT, aftT]
  | c :: cs, hcs => by
    obtain ⟨h1, h2⟩ := clause_runT c (hcs c (by simp)) true none
    obtain ⟨i1, i2⟩ := clauses_runT cs (fun c' hc' => hcs c' (by simp [hc']))
    rw [List.flatMap_cons, runNT_append, aftT_append]
    simp only [qT] at h1 h2 i1 i2 ⊢
    rw [h1, h2, i1, i2]
    simp

theorem ch_clausesC : ∀ cs : List (List ReaderC.Lit),
    ticks (cs.flatMap fun c => [true, true] ++ P (clauseBits (c.map flC))) = cs.length ∧
      payload (cs.flatMap fun c => [true, true] ++ P (clauseBits (c.map flC))) =
        cs.flatMap fun c => clauseBits (c.map flC)
  | [] => by simp [ticks, payload]
  | c :: cs => by
    obtain ⟨h1, h2⟩ := ch_clausesC cs
    rw [List.flatMap_cons, List.append_assoc, ticks_tick, ticks_P, payload_tick, payload_P, h1, h2]
    simp

/-- The word-level translator. -/
def TC : List Bool → List Bool :=
  chFun ∘ runT δT finT qT ∘ brF ∘ runC δG finG .z0 0

theorem TC_spec (φ : ReaderC.CNF3) : TC (ReaderC.encCNF φ) = formulaBits (toFC φ) := by
  have h1 : (φ.clauses.flatMap id).flatMap litB = φ.clauses.flatMap fun c => c.flatMap litB := by
    rw [List.flatMap_assoc]; rfl
  obtain ⟨r1, r2⟩ := clauses_runT φ.clauses φ.clause_len
  obtain ⟨c1, c2⟩ := ch_clausesC φ.clauses
  simp only [TC, Function.comp, formula_runG, br_lits, runT_eqT, h1, r1, r2, finT, List.append_nil,
    chFun, c1, c2, frameL_eq]
  simp only [formulaBits, toFC, List.length_map, List.flatMap_map]
  rfl

/-- **`TransC` is proved.** -/
theorem transC_proved : TransC :=
  ⟨TM2Transducer.ofWord (Poly'.compPoly (Poly'.compPoly (Poly'.compPoly
    (counterTransducer δG finG .z0 4 bound_δG bound_finG) blockReverse)
    (transducer δT finT qT 16 bound_δT bound_finT)) countHeader) TC_spec⟩

end TransCProof

#print axioms TransCProof.transC_proved
