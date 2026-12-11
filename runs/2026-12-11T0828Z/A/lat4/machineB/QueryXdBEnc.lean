import Machine4.BDefs
import Machine4.DefsC

/-!
# Writer QB, part 1: the strings of `bitsOf` of the samples, and reader B's numbers as bits (run 2026-12-11T0828Z)

Copied from run 2026-12-11T0428Z's `QueryXdEnc.lean` (writer F) into the namespace `Machine4.QXdB`, plus the
bit strings of reader B's `encNatS` (most significant bit first, `cB` blocks).
-/

noncomputable section

namespace Machine4
namespace QXdB

open QL QL.BinaryTree

/-! ## The strings of Anthropic's encoding -/

/-- The code of a bit. -/
def bitcode (b : Bool) : List Bool := if b then [true, false, false] else [false]

/-- The code of a bit list (as Anthropic writes `ℕ` through `Nat.bits`). -/
def lcode (l : List Bool) : List Bool := (l.flatMap fun b => true :: bitcode b) ++ [false]

/-- The code of a natural number. -/
def natcode (n : ℕ) : List Bool := lcode n.bits

/-- The code of a residue `v` modulo `q`. -/
def zcode (q v : ℕ) : List Bool := true :: (natcode q ++ true :: false :: natcode v)

theorem prefixCode_list (l : List BinaryTree) :
    (BinaryTree.list l).prefixCode = (l.flatMap fun t => true :: t.prefixCode) ++ [false] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (a ⫶ BinaryTree.list l).prefixCode = _
    simp [prefixCode, ih]

theorem prefixCode_bit (b : Bool) : (BinaryTree.bit b).prefixCode = bitcode b := by
  cases b <;> rfl

theorem prefixCode_nat (n : ℕ) : (enc n).prefixCode = natcode n := by
  show (BinaryTree.list (n.bits.map BinaryTree.bit)).prefixCode = _
  rw [prefixCode_list]
  simp [natcode, lcode, prefixCode_bit, List.flatMap_map]

theorem prefixCode_zmod (q : ℕ) [NeZero q] (z : ZMod q) :
    (enc z).prefixCode = zcode q z.val := by
  show (enc q ⫶ (BinaryTree.bit (decide (((z.cast : ℤ)) < 0)) ⫶ enc (z.cast : ℤ).natAbs)).prefixCode = _
  simp only [prefixCode, prefixCode_nat, zcode, BinaryTree.bit]
  rw [ZMod.cast_eq_val (R := ℤ)]
  have h0 : ¬ (((z.val : ℕ) : ℤ) < 0) := by omega
  simp [-ZMod.natCast_val, h0, prefixCode]

/-- The code of the samples. -/
def scode {m n' : ℕ} (q : ℕ) (A : Fin m → Fin n' → ℕ) (b : Fin m → ℕ) : List Bool :=
  true :: (((List.finRange m).flatMap fun i : Fin m => true :: true :: (natcode i.1 ++
      (((List.finRange n').flatMap fun j : Fin n' => true :: true :: (natcode j.1 ++ zcode q (A i j))) ++ [false]))) ++
    [false]) ++
    (((List.finRange m).flatMap fun i : Fin m => true :: true :: (natcode i.1 ++ zcode q (b i))) ++ [false])

theorem bitsOf_samples (n' m q : ℕ) [NeZero q] (S : QL.Common.Samples (ZMod q) (ZMod q) m n') :
    QL.bitsOf S = scode q (fun i j => (S.1 i j).val) (fun i => (S.2 i).val) := by
  show (enc S.1 ⫶ enc S.2).prefixCode = _
  show (true :: ((BinaryTree.list (((List.finRange m).map fun i => (⟨i, S.1 i⟩ : Σ _ : Fin m, Fin n' → ZMod q)).map enc)).prefixCode ++
    (BinaryTree.list (((List.finRange m).map fun i => (⟨i, S.2 i⟩ : Σ _ : Fin m, ZMod q)).map enc)).prefixCode)) = _
  simp only [prefixCode_list, List.map_map, List.flatMap_map, scode]
  congr 3
  · refine congrArg (fun f => List.flatMap f (List.finRange m)) (funext fun i => ?_)
    show true :: (enc i.1 ⫶ BinaryTree.list (((List.finRange n').map fun j => (⟨j, S.1 i j⟩ : Σ _ : Fin n', ZMod q)).map enc)).prefixCode = _
    simp only [prefixCode, prefixCode_list, List.map_map, List.flatMap_map, prefixCode_nat]
    congr 4
    refine congrArg (fun f => List.flatMap f (List.finRange n')) (funext fun j => ?_)
    show true :: (enc j.1 ⫶ enc (S.1 i j)).prefixCode = _
    simp only [prefixCode, prefixCode_nat, prefixCode_zmod]
  · refine congrArg (fun f => List.flatMap f (List.finRange m)) (funext fun i => ?_)
    show true :: (enc i.1 ⫶ enc (S.2 i)).prefixCode = _
    simp only [prefixCode, prefixCode_nat, prefixCode_zmod]

/-! ## Reader B's numbers as bits -/

/-- A binary digit as reader B's symbol. -/
def bsym (b : Bool) : ReaderLat4B.Sym := if b then ReaderLat4B.Sym.one else ReaderLat4B.Sym.zero

/-- What the flush loop emits from the reversed digits `l` (most significant first); `first`: nothing emitted yet. -/
def flushOut : Bool → List Bool → List Bool
  | true, [] => cB .zero ++ cB .sep
  | false, [] => cB .sep
  | _, b :: l => cB (bsym b) ++ flushOut false l

theorem flushOut_false (l : List Bool) : flushOut false l = bEnc (l.map bsym ++ [.sep]) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp [flushOut, ih, bEnc]

theorem flushOut_bits (v : ℕ) : flushOut true v.bits.reverse = bEnc (ReaderLat4B.encNatS v) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · rfl
  · have hne : v.bits.reverse ≠ [] := by
      simp only [ne_eq, List.reverse_eq_nil_iff]
      obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' v
      · rw [Nat.bit0_bits k (by omega)]; simp
      · rw [Nat.bit1_bits]; simp
    obtain ⟨b, l, hbl⟩ := List.exists_cons_of_ne_nil hne
    have e1 : flushOut true v.bits.reverse = bEnc (v.bits.reverse.map bsym ++ [.sep]) := by
      rw [hbl, flushOut, flushOut_false]; simp [bEnc]
    rw [e1]
    simp only [ReaderLat4B.encNatS, ReaderLat4B.encNat, if_neg (Nat.pos_iff_ne_zero.1 hv)]
    rfl

end QXdB
end Machine4
