import Closure.StackMachineG
import Closure.ETHABBits
import Readings.ETHB
import Readings.ETHC

namespace ETHBFront
open Turing StackMachineG

abbrev G := ReaderETHB.Sym ⊕ Bool

def toLit {n : ℕ} (l : ReaderETHB.Lit n) : ReaderETHC.Lit n := ⟨l.1, l.2⟩

def toC (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) : ReaderETHC.Inst :=
  ⟨n, cs.map (List.map toLit)⟩

def wB (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) : List ReaderETHB.Sym :=
  ReaderETHB.encNat n ++ [ReaderETHB.Sym.stop] ++
    (cs.map (fun c => c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop])).flatten

/-!
# Reader B's CNF encoding to reader C's Bool encoding (run 2026-12-10T2028Z, project eth)

A `StackMachineG.Spec` over 7 stacks of `G = Sym ⊕ Bool`:
0 input, 1 `R` (the output, reversed), 2 `W` (width tokens, `Nat.size n` of them), 3 `T` (scratch),
4 `Bf` (header bits, then a literal's index bits), 5 `Bf2` (reversal buffer), 6 output.

* `H` reads the binary header (LSB first): each bit goes on `Bf` (as `inr b`) and a width token on `W`.
* `D`/`Dbl b`/`Cpy` turn the header into unary on `R`, most significant bit first (`Bf` pops the last
  header bit first): `u ↦ 2u + b` by doubling `R` onto `T` and copying back. Linear time.
* `Cl`/`Cw` read a literal's index bits into `Bf`, counting each against one width token (`W → T`);
  `Sg` reads the sign and writes `true, s`; `Rv`/`Cp` put the bits on `R` in order; `Pd` pads with
  zeros for every width token left; `Rs` restores `W`. A clause `stop` writes `false`.
* `Fl` reverses `R` onto the output, `Clr` empties `W`, then halt.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The machine's states. -/
inductive Q
  | H | D | Dbl (b : Bool) | Cpy | Cl | Cw | Sg | Rv | Cp | Pd | Rs | Fl | Clr
  deriving DecidableEq, Fintype

/-- The translator. -/
@[simp] def spec : Spec (Fin 7) Q G where
  rd q := match q with
    | .H => some 0
    | .D => some 4
    | .Dbl _ => some 1
    | .Cpy => some 3
    | .Cl => some 0
    | .Cw => some 2
    | .Sg => some 0
    | .Rv => some 4
    | .Cp => some 5
    | .Pd => some 2
    | .Rs => some 3
    | .Fl => some 1
    | .Clr => some 2
  δ q o := match q, o with
    | .H, some (.inl .zero) => some (.H, ![[], [], [.inr true], [], [.inr false], [], []])
    | .H, some (.inl .one) => some (.H, ![[], [], [.inr true], [], [.inr true], [], []])
    | .H, _ => some (.D, fun _ => [])
    | .D, some (.inr b) => some (.Dbl b, fun _ => [])
    | .D, _ => some (.Cl, ![[], [.inr false], [], [], [], [], []])
    | .Dbl b, some _ => some (.Dbl b, ![[], [], [], [.inr true, .inr true], [], [], []])
    | .Dbl true, none => some (.Cpy, ![[], [], [], [.inr true], [], [], []])
    | .Dbl false, none => some (.Cpy, fun _ => [])
    | .Cpy, some x => some (.Cpy, ![[], [x], [], [], [], [], []])
    | .Cpy, none => some (.D, fun _ => [])
    | .Cl, some (.inl .zero) => some (.Cw, ![[], [], [], [], [.inr false], [], []])
    | .Cl, some (.inl .one) => some (.Cw, ![[], [], [], [], [.inr true], [], []])
    | .Cl, some (.inl .sep) => some (.Sg, fun _ => [])
    | .Cl, some (.inl .stop) => some (.Cl, ![[], [.inr false], [], [], [], [], []])
    | .Cl, _ => some (.Fl, fun _ => [])
    | .Cw, some x => some (.Cl, ![[], [], [], [x], [], [], []])
    | .Cw, none => some (.Cl, fun _ => [])
    | .Sg, some (.inl .one) => some (.Rv, ![[], [.inr true, .inr true], [], [], [], [], []])
    | .Sg, some (.inl .zero) => some (.Rv, ![[], [.inr false, .inr true], [], [], [], [], []])
    | .Sg, _ => none
    | .Rv, some x => some (.Rv, ![[], [], [], [], [], [x], []])
    | .Rv, none => some (.Cp, fun _ => [])
    | .Cp, some x => some (.Cp, ![[], [x], [], [], [], [], []])
    | .Cp, none => some (.Pd, fun _ => [])
    | .Pd, some x => some (.Pd, ![[], [.inr false], [], [x], [], [], []])
    | .Pd, none => some (.Rs, fun _ => [])
    | .Rs, some x => some (.Rs, ![[], [], [x], [], [], [], []])
    | .Rs, none => some (.Cl, fun _ => [])
    | .Fl, some x => some (.Fl, ![[], [], [], [], [], [], [x]])
    | .Fl, none => some (.Clr, fun _ => [])
    | .Clr, some _ => some (.Clr, fun _ => [])
    | .Clr, none => none

local notation "tk" => (Sum.inr true : G)
local notation "ir" => (Sum.inr : Bool → G)

/-- An index bit as an input symbol. -/
def bS (b : Bool) : G := Sum.inl (if b then ReaderETHB.Sym.one else ReaderETHB.Sym.zero)

/-- One machine step, by evaluation. -/
macro "st" : tactic => `(tactic| (
  apply StackMachineG.Runs.single
  simp [StackMachineG.step, StackMachineG.popS, List.replicate_succ, bS]
  try (funext k; fin_cases k <;> simp)))

theorem rcongr {c₁ c₂ d₁ d₂ : Cfg (Fin 7) Q G} {t₁ t₂ : ℕ} (h : Runs spec c₁ d₁ t₁)
    (hc : c₁ = c₂) (hd : d₁ = d₂) (ht : t₁ = t₂) : Runs spec c₂ d₂ t₂ := hc ▸ hd ▸ ht ▸ h

/-! ## Header: read the binary `n` -/

theorem hdr_loop : ∀ (bs : List Bool) (rest R W T B C O : List G),
    Runs spec (.run .H ![bs.map bS ++ Sum.inl .stop :: rest, R, W, T, B, C, O])
      (.run .D ![rest, R, List.replicate bs.length tk ++ W, T, (bs.map ir).reverse ++ B, C, O])
      (bs.length + 1)
  | [], rest, R, W, T, B, C, O => by st
  | b :: bs, rest, R, W, T, B, C, O => by
    have h1 : Runs spec (.run .H ![(b :: bs).map bS ++ Sum.inl .stop :: rest, R, W, T, B, C, O])
        (.run .H ![bs.map bS ++ Sum.inl .stop :: rest, R, tk :: W, T, ir b :: B, C, O]) 1 := by
      cases b <;> st
    have h2 := hdr_loop bs rest R (tk :: W) T (ir b :: B) C O
    have e1 : List.replicate bs.length tk ++ tk :: W = List.replicate (b :: bs).length tk ++ W := by
      simp [List.replicate_succ', List.append_assoc]
    have e2 : (bs.map ir).reverse ++ ir b :: B = ((b :: bs).map ir).reverse ++ B := by simp
    rw [e1, e2] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-! ## Binary to unary by doubling -/

theorem dbl_loop (b : Bool) : ∀ (u : ℕ) (I W T B : List G),
    Runs spec (.run (.Dbl b) ![I, List.replicate u tk, W, T, B, [], []])
      (.run (.Dbl b) ![I, [], W, List.replicate (2 * u) tk ++ T, B, [], []]) u
  | 0, I, W, T, B => by
    simp only [Nat.mul_zero, List.replicate_zero, List.nil_append]; exact Runs.refl _ _
  | u + 1, I, W, T, B => by
    have h1 : Runs spec (.run (.Dbl b) ![I, List.replicate (u + 1) tk, W, T, B, [], []])
        (.run (.Dbl b) ![I, List.replicate u tk, W, tk :: tk :: T, B, [], []]) 1 := by st
    have h2 := dbl_loop b u I W (tk :: tk :: T) B
    have e : List.replicate (2 * u) tk ++ tk :: tk :: T = List.replicate (2 * (u + 1)) tk ++ T := by
      rw [show 2 * (u + 1) = 2 * u + 1 + 1 by ring]
      simp [List.replicate_succ', List.append_assoc]
    rw [e] at h2
    exact (h1.trans h2).cast (by omega)

theorem cpy_loop : ∀ (T I R W B : List G),
    Runs spec (.run .Cpy ![I, R, W, T, B, [], []]) (.run .D ![I, T.reverse ++ R, W, [], B, [], []])
      (T.length + 1)
  | [], I, R, W, B => by st
  | x :: T, I, R, W, B => by
    have h1 : Runs spec (.run .Cpy ![I, R, W, x :: T, B, [], []])
        (.run .Cpy ![I, x :: R, W, T, B, [], []]) 1 := by st
    have h2 := cpy_loop T I (x :: R) W B
    rw [show T.reverse ++ x :: R = (x :: T).reverse ++ R by simp] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

/-- Most significant bit first: `u ↦ 2u + b`. -/
def fold (u : ℕ) (m : List Bool) : ℕ := m.foldl (fun u b => 2 * u + b.toNat) u

theorem fold_ge : ∀ (m : List Bool) (u : ℕ), u ≤ fold u m
  | [], u => le_rfl
  | b :: m, u => by
    show u ≤ fold (2 * u + b.toNat) m
    exact le_trans (by omega) (fold_ge m _)

theorem d_loop : ∀ (m : List Bool) (u : ℕ) (I W : List G),
    ∃ t ≤ (m.length + 1) * (3 * fold u m + 4),
    Runs spec (.run .D ![I, List.replicate u tk, W, [], m.map ir, [], []])
      (.run .Cl ![I, Sum.inr false :: List.replicate (fold u m) tk, W, [], [], [], []]) t
  | [], u, I, W => ⟨1, by simp [fold], by simp only [fold, List.foldl_nil]; st⟩
  | b :: m, u, I, W => by
    have h1 : Runs spec (.run .D ![I, List.replicate u tk, W, [], (b :: m).map ir, [], []])
        (.run (.Dbl b) ![I, List.replicate u tk, W, [], m.map ir, [], []]) 1 := by st
    have h2 := dbl_loop b u I W [] (m.map ir)
    have h3 : Runs spec
        (.run (.Dbl b) ![I, [], W, List.replicate (2 * u) tk ++ [], m.map ir, [], []])
        (.run .Cpy ![I, [], W, List.replicate (2 * u + b.toNat) tk, m.map ir, [], []]) 1 := by
      cases b <;> st
    have h4 := cpy_loop (List.replicate (2 * u + b.toNat) tk) I [] W (m.map ir)
    simp only [List.reverse_replicate, List.length_replicate, List.append_nil] at h4
    obtain ⟨t, ht, h5⟩ := d_loop m (2 * u + b.toNat) I W
    have hf : fold u (b :: m) = fold (2 * u + b.toNat) m := rfl
    have hg := fold_ge m (2 * u + b.toNat)
    refine ⟨1 + u + 1 + (2 * u + b.toNat + 1) + t, ?_,
      (((h1.trans h2).trans h3).trans h4).trans h5⟩
    rw [hf]
    simp only [List.length_cons]
    have : b.toNat ≤ 1 := Bool.toNat_le b
    nlinarith

/-- The value of an LSB-first bit list. -/
def val : List Bool → ℕ
  | [] => 0
  | b :: l => b.toNat + 2 * val l

theorem fold_rev (l : List Bool) : fold 0 l.reverse = val l := by
  rw [fold, List.foldl_reverse]
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.foldr_cons, val, ih]; omega

theorem val_bits (n : ℕ) : val (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp [val]
    · rw [ETHABBits.bits_pos n hp, val, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [Nat.testBit_zero, h] <;> omega

/-! ## A literal -/

theorem bits_loop : ∀ (bs : List Bool) (a : ℕ) (rest R T B : List G),
    Runs spec (.run .Cl ![bs.map bS ++ rest, R, List.replicate (bs.length + a) tk, T, B, [], []])
      (.run .Cl ![rest, R, List.replicate a tk, List.replicate bs.length tk ++ T,
        (bs.map ir).reverse ++ B, [], []]) (2 * bs.length)
  | [], a, rest, R, T, B => by
    simp only [List.map_nil, List.nil_append, List.length_nil, Nat.zero_add, List.replicate_zero,
      List.reverse_nil, Nat.mul_zero]
    exact Runs.refl _ _
  | b :: bs, a, rest, R, T, B => by
    have s1 : Runs spec
        (.run .Cl ![(b :: bs).map bS ++ rest, R, List.replicate ((bs.length + a) + 1) tk, T, B, [], []])
        (.run .Cw ![bs.map bS ++ rest, R, List.replicate ((bs.length + a) + 1) tk, T, ir b :: B,
          [], []]) 1 := by
      cases b <;> st
    have s2 : Runs spec
        (.run .Cw ![bs.map bS ++ rest, R, List.replicate ((bs.length + a) + 1) tk, T, ir b :: B,
          [], []])
        (.run .Cl ![bs.map bS ++ rest, R, List.replicate (bs.length + a) tk, tk :: T, ir b :: B,
          [], []]) 1 := by st
    have h2 := bits_loop bs a rest R (tk :: T) (ir b :: B)
    refine rcongr ((s1.trans s2).trans h2) ?_ ?_ ?_
    · congr 1; funext k; fin_cases k <;> simp; omega
    · congr 1; funext k; fin_cases k <;> simp [List.replicate_succ', List.append_assoc]
    · simp only [List.length_cons]; omega

theorem rv_loop : ∀ (B C I R W T : List G),
    Runs spec (.run .Rv ![I, R, W, T, B, C, []]) (.run .Cp ![I, R, W, T, [], B.reverse ++ C, []])
      (B.length + 1)
  | [], C, I, R, W, T => by st
  | x :: B, C, I, R, W, T => by
    have h1 : Runs spec (.run .Rv ![I, R, W, T, x :: B, C, []])
        (.run .Rv ![I, R, W, T, B, x :: C, []]) 1 := by st
    have h2 := rv_loop B (x :: C) I R W T
    rw [show B.reverse ++ x :: C = (x :: B).reverse ++ C by simp] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem cp_loop : ∀ (C I R W T : List G),
    Runs spec (.run .Cp ![I, R, W, T, [], C, []]) (.run .Pd ![I, C.reverse ++ R, W, T, [], [], []])
      (C.length + 1)
  | [], I, R, W, T => by st
  | x :: C, I, R, W, T => by
    have h1 : Runs spec (.run .Cp ![I, R, W, T, [], x :: C, []])
        (.run .Cp ![I, x :: R, W, T, [], C, []]) 1 := by st
    have h2 := cp_loop C I (x :: R) W T
    rw [show C.reverse ++ x :: R = (x :: C).reverse ++ R by simp] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem pd_loop : ∀ (a : ℕ) (I R T : List G),
    Runs spec (.run .Pd ![I, R, List.replicate a tk, T, [], [], []])
      (.run .Rs ![I, List.replicate a (Sum.inr false) ++ R, [], List.replicate a tk ++ T, [], [], []])
      (a + 1)
  | 0, I, R, T => by st
  | a + 1, I, R, T => by
    have h1 : Runs spec (.run .Pd ![I, R, List.replicate (a + 1) tk, T, [], [], []])
        (.run .Pd ![I, Sum.inr false :: R, List.replicate a tk, tk :: T, [], [], []]) 1 := by st
    have h2 := pd_loop a I (Sum.inr false :: R) (tk :: T)
    refine rcongr (h1.trans h2) rfl ?_ (by omega)
    congr 1; funext k; fin_cases k <;> simp [List.replicate_succ', List.append_assoc]

theorem rs_loop : ∀ (T I R W : List G),
    Runs spec (.run .Rs ![I, R, W, T, [], [], []]) (.run .Cl ![I, R, T.reverse ++ W, [], [], [], []])
      (T.length + 1)
  | [], I, R, W => by st
  | x :: T, I, R, W => by
    have h1 : Runs spec (.run .Rs ![I, R, W, x :: T, [], [], []])
        (.run .Rs ![I, R, x :: W, T, [], [], []]) 1 := by st
    have h2 := rs_loop T I R (x :: W)
    rw [show T.reverse ++ x :: W = (x :: T).reverse ++ W by simp] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem lit_run {n : ℕ} (l : ReaderETHB.Lit n) (rest R : List G) :
    Runs spec (.run .Cl ![(ReaderETHB.encLit l).map Sum.inl ++ rest, R,
        List.replicate (Nat.size n) tk, [], [], [], []])
      (.run .Cl ![rest, ((ReaderETHC.encLit (toLit l)).map ir).reverse ++ R,
        List.replicate (Nat.size n) tk, [], [], [], []])
      (3 * Nat.size l.1.val + 2 * Nat.size n + 6) := by
  obtain ⟨v, s⟩ := l
  have hlt : v.val < 2 ^ Nat.size n := ETHABBits.lt_two_pow_size_of_lt v.isLt
  have hk : Nat.size v.val ≤ Nat.size n := ETHABBits.size_le_of_lt hlt
  have hS : Nat.size v.val + (Nat.size n - Nat.size v.val) = Nat.size n := by omega
  have hS' : Nat.size n - Nat.size v.val + Nat.size v.val = Nat.size n := by omega
  have h1 := bits_loop (Nat.bits v.val) (Nat.size n - Nat.size v.val)
    (Sum.inl .sep :: Sum.inl (if s then .one else .zero) :: rest) R [] []
  have h2 : Runs spec
      (.run .Cl ![Sum.inl .sep :: Sum.inl (if s then .one else .zero) :: rest, R,
        List.replicate (Nat.size n - Nat.size v.val) tk, List.replicate (Nat.bits v.val).length tk ++ [],
        ((Nat.bits v.val).map ir).reverse ++ [], [], []])
      (.run .Sg ![Sum.inl (if s then .one else .zero) :: rest, R,
        List.replicate (Nat.size n - Nat.size v.val) tk, List.replicate (Nat.bits v.val).length tk ++ [],
        ((Nat.bits v.val).map ir).reverse ++ [], [], []]) 1 := by st
  have h3 : Runs spec
      (.run .Sg ![Sum.inl (if s then .one else .zero) :: rest, R,
        List.replicate (Nat.size n - Nat.size v.val) tk, List.replicate (Nat.bits v.val).length tk ++ [],
        ((Nat.bits v.val).map ir).reverse ++ [], [], []])
      (.run .Rv ![rest, ir s :: tk :: R,
        List.replicate (Nat.size n - Nat.size v.val) tk, List.replicate (Nat.bits v.val).length tk ++ [],
        ((Nat.bits v.val).map ir).reverse ++ [], [], []]) 1 := by cases s <;> st
  have h4 := rv_loop (((Nat.bits v.val).map ir).reverse ++ []) [] rest (ir s :: tk :: R)
    (List.replicate (Nat.size n - Nat.size v.val) tk) (List.replicate (Nat.bits v.val).length tk ++ [])
  have h5 := cp_loop ((((Nat.bits v.val).map ir).reverse ++ []).reverse ++ []) rest (ir s :: tk :: R)
    (List.replicate (Nat.size n - Nat.size v.val) tk) (List.replicate (Nat.bits v.val).length tk ++ [])
  have h6 := pd_loop (Nat.size n - Nat.size v.val) rest
    (((((Nat.bits v.val).map ir).reverse ++ []).reverse ++ []).reverse ++ ir s :: tk :: R)
    (List.replicate (Nat.bits v.val).length tk ++ [])
  have h7 := rs_loop (List.replicate (Nat.size n - Nat.size v.val) tk ++
      (List.replicate (Nat.bits v.val).length tk ++ [])) rest
    (List.replicate (Nat.size n - Nat.size v.val) (Sum.inr false) ++
      ((((((Nat.bits v.val).map ir).reverse ++ []).reverse ++ []).reverse ++ ir s :: tk :: R))) []
  refine rcongr ((((((h1.trans h2).trans h3).trans h4).trans h5).trans h6).trans h7) ?_ ?_ ?_
  · congr 1; funext k; fin_cases k <;>
      simp [ReaderETHB.encLit, ReaderETHB.encNat, bS, ETHABBits.bits_length, hS]
  · congr 1; funext k; fin_cases k <;>
      simp [ReaderETHC.encLit, toLit, ETHABBits.bitsFixed_eq _ _ hlt, ETHABBits.bits_length, hS, hS',
        List.reverse_replicate]
  · simp only [List.length_append, List.length_reverse, List.length_map, List.length_replicate,
      List.length_nil, ETHABBits.bits_length]
    omega

theorem encLitB_length {n : ℕ} (l : ReaderETHB.Lit n) :
    (ReaderETHB.encLit l).length = Nat.size l.1.val + 2 := by
  simp [ReaderETHB.encLit, ReaderETHB.encNat, ETHABBits.bits_length]

theorem encLitC_length {n : ℕ} (l : ReaderETHC.Lit n) :
    (ReaderETHC.encLit l).length = Nat.size n + 2 := by
  simp [ReaderETHC.encLit, ReaderETHC.bitsFixed]

/-! ## Clauses -/

theorem lits_run {n : ℕ} : ∀ (c : List (ReaderETHB.Lit n)) (rest R : List G),
    ∃ t ≤ (c.flatMap ReaderETHB.encLit).length * (2 * Nat.size n + 6),
    Runs spec (.run .Cl ![(c.flatMap ReaderETHB.encLit).map Sum.inl ++ rest, R,
        List.replicate (Nat.size n) tk, [], [], [], []])
      (.run .Cl ![rest, (((c.map toLit).flatMap ReaderETHC.encLit).map ir).reverse ++ R,
        List.replicate (Nat.size n) tk, [], [], [], []]) t
  | [], rest, R => ⟨0, Nat.zero_le _, by
      simp only [List.flatMap_nil, List.map_nil, List.nil_append, List.reverse_nil]
      exact Runs.refl _ _⟩
  | l :: c, rest, R => by
    have h1 := lit_run l ((c.flatMap ReaderETHB.encLit).map Sum.inl ++ rest) R
    obtain ⟨t, ht, h2⟩ := lits_run c rest (((ReaderETHC.encLit (toLit l)).map ir).reverse ++ R)
    have e1 : ((l :: c).flatMap ReaderETHB.encLit).map Sum.inl ++ rest =
        (ReaderETHB.encLit l).map Sum.inl ++ ((c.flatMap ReaderETHB.encLit).map Sum.inl ++ rest) := by
      simp
    have e2 : ((((l :: c).map toLit).flatMap ReaderETHC.encLit).map ir).reverse ++ R =
        (((c.map toLit).flatMap ReaderETHC.encLit).map ir).reverse ++
          (((ReaderETHC.encLit (toLit l)).map ir).reverse ++ R) := by
      simp
    rw [e1, e2]
    refine ⟨_, ?_, h1.trans h2⟩
    rw [List.flatMap_cons, List.length_append, encLitB_length]
    nlinarith

theorem lits_len {n : ℕ} : ∀ c : List (ReaderETHB.Lit n),
    ((c.map toLit).flatMap ReaderETHC.encLit).length ≤
      (c.flatMap ReaderETHB.encLit).length * (Nat.size n + 2)
  | [] => by simp
  | l :: c => by
    have ih := lits_len c
    simp only [List.map_cons, List.flatMap_cons, List.length_append, encLitB_length, encLitC_length]
    nlinarith

theorem clause_run {n : ℕ} (c : List (ReaderETHB.Lit n)) (rest R : List G) :
    ∃ t ≤ (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).length * (2 * Nat.size n + 6),
    Runs spec (.run .Cl ![(c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).map Sum.inl ++ rest,
        R, List.replicate (Nat.size n) tk, [], [], [], []])
      (.run .Cl ![rest, ((ReaderETHC.encClause (c.map toLit)).map ir).reverse ++ R,
        List.replicate (Nat.size n) tk, [], [], [], []]) t := by
  obtain ⟨t, ht, h1⟩ := lits_run c (Sum.inl .stop :: rest) R
  have h2 : Runs spec (.run .Cl ![Sum.inl .stop :: rest,
        (((c.map toLit).flatMap ReaderETHC.encLit).map ir).reverse ++ R,
        List.replicate (Nat.size n) tk, [], [], [], []])
      (.run .Cl ![rest, Sum.inr false :: ((((c.map toLit).flatMap ReaderETHC.encLit).map ir).reverse ++ R),
        List.replicate (Nat.size n) tk, [], [], [], []]) 1 := by st
  refine ⟨t + 1, ?_, rcongr (h1.trans h2) ?_ ?_ rfl⟩
  · simp only [List.length_append, List.length_singleton]; nlinarith
  · simp
  · simp [ReaderETHC.encClause]

theorem clause_len {n : ℕ} (c : List (ReaderETHB.Lit n)) :
    (ReaderETHC.encClause (c.map toLit)).length ≤
      (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).length * (Nat.size n + 2) := by
  have := lits_len c
  simp only [ReaderETHC.encClause, List.length_append, List.length_singleton]
  nlinarith

/-- The clause part of reader B's word. -/
def body {n : ℕ} (cs : List (List (ReaderETHB.Lit n))) : List ReaderETHB.Sym :=
  (cs.map (fun c => c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop])).flatten

theorem clauses_run {n : ℕ} : ∀ (cs : List (List (ReaderETHB.Lit n))) (rest R : List G),
    ∃ t ≤ (body cs).length * (2 * Nat.size n + 6),
    Runs spec (.run .Cl ![(body cs).map Sum.inl ++ rest, R, List.replicate (Nat.size n) tk,
        [], [], [], []])
      (.run .Cl ![rest, ((((cs.map (List.map toLit))).flatMap ReaderETHC.encClause).map ir).reverse ++ R,
        List.replicate (Nat.size n) tk, [], [], [], []]) t
  | [], rest, R => ⟨0, Nat.zero_le _, by
      simp only [body, List.map_nil, List.flatten_nil, List.flatMap_nil, List.nil_append,
        List.reverse_nil]
      exact Runs.refl _ _⟩
  | c :: cs, rest, R => by
    obtain ⟨t₁, ht₁, h1⟩ := clause_run c ((body cs).map Sum.inl ++ rest) R
    obtain ⟨t₂, ht₂, h2⟩ := clauses_run cs rest
      (((ReaderETHC.encClause (c.map toLit)).map ir).reverse ++ R)
    have e1 : (body (c :: cs)).map Sum.inl ++ rest =
        (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).map Sum.inl ++
          ((body cs).map Sum.inl ++ rest) := by
      simp [body]
    have e2 : ((((c :: cs).map (List.map toLit)).flatMap ReaderETHC.encClause).map ir).reverse ++ R =
        ((((cs.map (List.map toLit))).flatMap ReaderETHC.encClause).map ir).reverse ++
          (((ReaderETHC.encClause (c.map toLit)).map ir).reverse ++ R) := by
      simp
    rw [e1, e2]
    refine ⟨t₁ + t₂, ?_, h1.trans h2⟩
    have eb : (body (c :: cs)).length =
        (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).length + (body cs).length := by
      simp [body]; omega
    rw [eb]
    nlinarith

theorem clauses_len {n : ℕ} : ∀ cs : List (List (ReaderETHB.Lit n)),
    ((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).length ≤
      (body cs).length * (Nat.size n + 2)
  | [] => by simp [body]
  | c :: cs => by
    have ih := clauses_len cs
    have h := clause_len c
    have eb : (body (c :: cs)).length =
        (c.flatMap ReaderETHB.encLit ++ [ReaderETHB.Sym.stop]).length + (body cs).length := by
      simp [body]; omega
    rw [eb]
    simp only [List.map_cons, List.flatMap_cons, List.length_append] at h ⊢
    nlinarith

/-! ## End: flush and clear -/

theorem fl_loop : ∀ (R O W : List G),
    Runs spec (.run .Fl ![[], R, W, [], [], [], O]) (.run .Clr ![[], [], W, [], [], [], R.reverse ++ O])
      (R.length + 1)
  | [], O, W => by st
  | x :: R, O, W => by
    have h1 : Runs spec (.run .Fl ![[], x :: R, W, [], [], [], O])
        (.run .Fl ![[], R, W, [], [], [], x :: O]) 1 := by st
    have h2 := fl_loop R (x :: O) W
    rw [show R.reverse ++ x :: O = (x :: R).reverse ++ O by simp] at h2
    exact (h1.trans h2).cast (by simp only [List.length_cons]; omega)

theorem clr_loop : ∀ (W O : List G),
    Runs spec (.run .Clr ![[], [], W, [], [], [], O]) (.done ![[], [], [], [], [], [], O]) (W.length + 1)
  | [], O => by st
  | x :: W, O => by
    have h1 : Runs spec (.run .Clr ![[], [], x :: W, [], [], [], O])
        (.run .Clr ![[], [], W, [], [], [], O]) 1 := by st
    exact (h1.trans (clr_loop W O)).cast (by simp only [List.length_cons]; omega)

/-! ## The whole run -/

theorem main_run (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) :
    ∃ t ≤ 100 * (n + (wB n cs).length + 1) ^ 2,
    Runs spec (.run .H ![(wB n cs).map Sum.inl, [], [], [], [], [], []])
      (.done ![[], [], [], [], [], [], (ReaderETHC.encInst (toC n cs)).map Sum.inr]) t := by
  have h1 := hdr_loop (Nat.bits n) ((body cs).map Sum.inl) [] [] [] [] [] []
  obtain ⟨t₂, ht₂, h2⟩ := d_loop (Nat.bits n).reverse 0 ((body cs).map Sum.inl)
    (List.replicate (Nat.bits n).length tk ++ [])
  rw [fold_rev, val_bits] at h2 ht₂
  obtain ⟨t₃, ht₃, h3⟩ := clauses_run cs [] (Sum.inr false :: List.replicate n tk)
  have h4 : Runs spec (.run .Cl ![[], (((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).map ir).reverse ++
        Sum.inr false :: List.replicate n tk, List.replicate (Nat.size n) tk, [], [], [], []])
      (.run .Fl ![[], (((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).map ir).reverse ++
        Sum.inr false :: List.replicate n tk, List.replicate (Nat.size n) tk, [], [], [], []]) 1 := by
    st
  have h5 := fl_loop ((((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).map ir).reverse ++
    Sum.inr false :: List.replicate n tk) [] (List.replicate (Nat.size n) tk)
  have h6 := clr_loop (List.replicate (Nat.size n) tk)
    (((((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).map ir).reverse ++
      Sum.inr false :: List.replicate n tk).reverse ++ [])
  have h23 : Runs spec (.run .D ![(body cs).map Sum.inl, [], List.replicate (Nat.bits n).length tk ++ [],
      [], ((Nat.bits n).map ir).reverse ++ [], [], []])
      (.run .Cl ![(body cs).map Sum.inl ++ [], Sum.inr false :: List.replicate n tk,
        List.replicate (Nat.size n) tk, [], [], [], []]) t₂ := by
    refine rcongr h2 ?_ ?_ rfl
    · congr 1; funext k; fin_cases k <;> simp
    · congr 1; funext k; fin_cases k <;> simp [ETHABBits.bits_length]
  have hall := ((((h1.trans h23).trans h3).trans h4).trans h5).trans h6
  have hw : (wB n cs).map Sum.inl = (Nat.bits n).map bS ++ Sum.inl .stop :: (body cs).map Sum.inl := by
    simp [wB, body, ReaderETHB.encNat, bS]
  have hlen := clauses_len cs
  have hwl : (wB n cs).length = Nat.size n + 1 + (body cs).length := by
    simp [wB, body, ReaderETHB.encNat, ETHABBits.bits_length]; omega
  refine ⟨_, ?_, rcongr hall (by rw [hw]) ?_ rfl⟩
  · simp only [List.length_append, List.length_reverse, List.length_map, List.length_cons,
      List.length_replicate, List.length_nil, ETHABBits.bits_length] at ht₂ ⊢
    rw [hwl]
    set S := Nat.size n
    set L := (body cs).length
    set M := ((cs.map (List.map toLit)).flatMap ReaderETHC.encClause).length
    nlinarith
  · congr 1; funext k; fin_cases k <;>
      simp [ReaderETHC.encInst, ReaderETHC.unary, toC]

theorem upd0 (w : List G) :
    Function.update (fun _ => ([] : List G)) (0 : Fin 7) w = ![w, [], [], [], [], [], []] := by
  funext k; fin_cases k <;> rfl

theorem upd6 (w : List G) :
    Function.update (fun _ => ([] : List G)) (6 : Fin 7) w = ![[], [], [], [], [], [], w] := by
  funext k; fin_cases k <;> rfl

/-- The translator as a TM2 machine: start in `H`, input stack 0, output stack 6. -/
noncomputable abbrev tmB : FinTM2 := StackMachineG.tm spec Q.H 0 6

theorem tmB_outputs (n : ℕ) (cs : List (List (ReaderETHB.Lit n))) :
    ∃ t ≤ 100 * (n + (wB n cs).length + 1) ^ 2,
      Nonempty (TM2OutputsInTime tmB ((wB n cs).map Sum.inl)
        (some ((ReaderETHC.encInst (toC n cs)).map Sum.inr)) t) := by
  obtain ⟨t, ht, h⟩ := main_run n cs
  have h' : Runs spec (.run Q.H (Function.update (fun _ => ([] : List G)) 0 ((wB n cs).map Sum.inl)))
      (.done (Function.update (fun _ => ([] : List G)) 6
        ((ReaderETHC.encInst (toC n cs)).map Sum.inr))) t := by
    rw [upd0, upd6]; exact h
  exact ⟨t, ht, ⟨StackMachineG.outputs spec Q.H 0 6 _ _ t h'⟩⟩

end ETHBFront

#print axioms ETHBFront.tmB_outputs
