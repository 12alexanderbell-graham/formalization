import Closure.MinUncutB2AIface

/-!
# The count checker's last stage: the function and its meaning (O155 reader B, `reading_minuncut_2cnf_approx`)

`PopModel.F a` on `enc x ++ [false, false] ++ l`: split the pair code (`spP`), read `x` as reader B's `encNat`
(`rdN`: doubled digits, LSB first, ended by `true, false`), count two units per `true` of `l`, and answer as the
uncut checker does: `true` if the count `T < 2`, else `!cmp a q (T - 2)` (`cmp a L T` decides `2a·L ≤ T`).
On `x = encNat t` this is `#true(l) ≤ a·t` (`F_spec`). The full checker (`Pop.lean`) first replaces the frozen output
word by `encNat threshold` (`PopThr.lean`) with `TM2Swap.swap` and `TM2Keep.keep`.
-/

namespace PopModel

variable (a : ℕ)

def spP : List Bool → Option (List Bool × List Bool)
  | true :: x :: r => (spP r).map fun p => (x :: p.1, p.2)
  | false :: _ :: r => some ([], r)
  | _ => none

/-- Reader B's `encNat`, read: the digits. -/
def rdN : List Bool → Option (List Bool)
  | x :: y :: r => if x = y then (rdN r).map (x :: ·) else if x then some [] else none
  | _ => none

/-- `2a · (value of L, LSB first) ≤ T`, by halving. -/
def cmp : List Bool → ℕ → Bool
  | [], _ => true
  | d :: L, T => if d then (if T < 2 * a then false else cmp L ((T - 2 * a) / 2)) else cmp L (T / 2)

def verd (q : List Bool) (T : ℕ) : Bool := if T < 2 then true else !cmp a q (T - 2)

/-- **The last stage.** -/
def F (u : List Bool) : Bool :=
  match spP u with
  | none => false
  | some (x, l) =>
    match rdN x with
    | none => false
    | some q => verd a q (2 * l.count true)

def bitsValue : List Bool → ℕ
  | [] => 0
  | b :: bits => Nat.bit b (bitsValue bits)

theorem spP_enc (x w : List Bool) : spP (TM2Keep.enc x ++ [false, false] ++ w) = some (x, w) := by
  induction x with
  | nil => simp [TM2Keep.enc, spP]
  | cons c x ih =>
    simp only [TM2Keep.enc, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc] at ih ⊢
    simp [spP, ih]

theorem rdN_enc (l : List Bool) : rdN ((l.flatMap fun b => [b, b]) ++ [true, false]) = some l := by
  induction l with
  | nil => simp [rdN]
  | cons c l ih => simp [rdN, ih]

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsValue]
  | bit c n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bitsValue, ih]

theorem cmp_eq : ∀ (L : List Bool) (T : ℕ), cmp a L T = decide (2 * a * bitsValue L ≤ T)
  | [], T => by simp [cmp, bitsValue]
  | d :: L, T => by
    rw [cmp, bitsValue, Nat.bit_val]
    cases d
    · simp only [Bool.false_eq_true, ite_false, cmp_eq L, Bool.toNat_false, add_zero]
      apply decide_eq_decide.2
      constructor
      · intro h; have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 h; nlinarith
      · intro h; apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2; nlinarith
    · simp only [ite_true, cmp_eq L, Bool.toNat_true]
      by_cases hT : T < 2 * a
      · simp only [hT, ite_true]; symm; simp only [decide_eq_false_iff_not, not_le]; nlinarith
      · simp only [hT, ite_false]
        apply decide_eq_decide.2
        constructor
        · have e : 2 * a * (2 * bitsValue L + 1) = 2 * (2 * a * bitsValue L) + 2 * a := by ring
          intro h; have := (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).1 h; omega
        · intro h; apply (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).2
          have : 2 * a * (2 * bitsValue L + 1) = 2 * (2 * a * bitsValue L) + 2 * a := by ring
          omega

/-- **The last stage on `enc (encNat t) ++ [false, false] ++ l`.** -/
theorem F_spec (l : List Bool) (t : ℕ) :
    F a (TM2Keep.enc (ReaderB.encNat t) ++ [false, false] ++ l) = decide (l.count true ≤ a * t) := by
  rw [F, spP_enc]
  simp only [ReaderB.encNat, rdN_enc, verd]
  rw [cmp_eq, bitsValue_bits]
  by_cases h0 : 2 * l.count true < 2
  · have : l.count true = 0 := by omega
    simp [this]
  · simp only [h0, ite_false]
    rw [← decide_not]
    apply decide_eq_decide.2
    have e : 2 * a * t = 2 * (a * t) := by ring
    rw [e]; omega

end PopModel

#print axioms PopModel.F_spec
