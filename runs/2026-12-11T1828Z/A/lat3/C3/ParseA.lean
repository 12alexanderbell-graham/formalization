import C3.Defs
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Data.Basic.Loop
import QL.Data.Basic.List
import QL.Data.Basic.Unary
import QL.Data.Basic.Enc
import QL.Data.Index.List
import QL.Data.Index.Fun
import QL.Data.Number.Nat
import QL.Data.Number.Int
import QL.Data.Number.Rat
import QL.Data.Number.Fin
import QL.Data.Number.Binary
import QL.Data.Ring.ZMod
import QL.Num.Bits.Basic

/-! # X3 helper (run 2026-12-11T1828Z): reading reader A's self-delimited naturals in polynomial time

`encNat n` is `n.size` ones, a `false`, then the `n.size` binary digits of `n` (most significant first). `lead` counts
the leading ones, `val1` reads the number at the front, `skip1` drops it; `nums s` reads `s.length` numbers one after
the other (junk once the string is used up). On a string `(xs.flatMap encNat)` the first `xs.length` entries of `nums`
are `xs` (`nums_getD`). Each piece is `Poly` by Anthropic's combinators (`poly_nums`). -/

namespace C3

namespace ParseProof

open QL

/-- The number of leading `true`s. -/
def lead (s : List Bool) : ℕ := (s.takeWhile fun b => b).length

/-- The number written at the front of `s` (as `encNat` writes it). -/
def val1 (s : List Bool) : ℕ := natOfBits ((s.drop (lead s + 1)).take (lead s)).reverse

/-- The string after the number at the front of `s`. -/
def skip1 (s : List Bool) : List Bool := s.drop (2 * lead s + 1)

/-- `s.length` numbers read one after the other. -/
def nums (s : List Bool) : List ℕ := (List.iterate skip1 s s.length).map val1

/-! ## Correctness on reader A's strings -/

theorem lead_encNat (n : ℕ) (l : List Bool) : lead (ReaderLat3A.encNat n ++ l) = n.size := by
  have h1 : (List.replicate n.size true).takeWhile (fun b => b) = List.replicate n.size true :=
    List.takeWhile_eq_self_iff.2 (fun x hx => by rw [List.eq_of_mem_replicate hx])
  rw [lead, ReaderLat3A.encNat, List.append_assoc, List.takeWhile_append, h1]
  simp

theorem natBits_length (n : ℕ) : (ReaderLat3A.natBits n).length = n.size := by
  simp [ReaderLat3A.natBits]

theorem natBits_reverse (n : ℕ) : (ReaderLat3A.natBits n).reverse = lowBits n.size n := by
  rw [ReaderLat3A.natBits, List.map_reverse, List.reverse_reverse, lowBits]

theorem encNat_drop (n : ℕ) (l : List Bool) :
    (ReaderLat3A.encNat n ++ l).drop (n.size + 1) = ReaderLat3A.natBits n ++ l := by
  rw [show ReaderLat3A.encNat n ++ l = (List.replicate n.size true ++ [false]) ++ (ReaderLat3A.natBits n ++ l) by
    simp [ReaderLat3A.encNat]]
  exact List.drop_left' (by simp)

theorem val1_encNat (n : ℕ) (l : List Bool) : val1 (ReaderLat3A.encNat n ++ l) = n := by
  rw [val1, lead_encNat, encNat_drop, List.take_append_of_le_length (by rw [natBits_length]),
    List.take_of_length_le (by rw [natBits_length]), natBits_reverse, natOfBits_lowBits,
    Nat.mod_eq_of_lt (Nat.lt_size_self n)]

theorem skip1_encNat (n : ℕ) (l : List Bool) : skip1 (ReaderLat3A.encNat n ++ l) = l := by
  rw [skip1, lead_encNat, show 2 * n.size + 1 = (n.size + 1) + n.size by omega, ← List.drop_drop, encNat_drop,
    List.drop_append_of_le_length (by rw [natBits_length]), List.drop_of_length_le (by rw [natBits_length])]
  rfl

theorem iterate_skip1 (xs : List ℕ) (m : ℕ) :
    skip1^[m] (xs.flatMap ReaderLat3A.encNat) = (xs.drop m).flatMap ReaderLat3A.encNat := by
  induction m generalizing xs with
  | zero => rfl
  | succ m ih =>
    cases xs with
    | nil =>
      rw [Function.iterate_succ_apply]
      have : skip1 (([] : List ℕ).flatMap ReaderLat3A.encNat) = [] := rfl
      rw [this]
      have h := ih []
      simpa using h
    | cons x xs => rw [Function.iterate_succ_apply, List.flatMap_cons, skip1_encNat, ih]; rfl

theorem length_le_flatMap (xs : List ℕ) : xs.length ≤ (xs.flatMap ReaderLat3A.encNat).length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ReaderLat3A.encNat]; omega

theorem nums_getD (xs : List ℕ) (m : ℕ) (h : m < xs.length) :
    (nums (xs.flatMap ReaderLat3A.encNat)).getD m 0 = xs[m] := by
  have hm : m < (xs.flatMap ReaderLat3A.encNat).length := lt_of_lt_of_le h (length_le_flatMap xs)
  rw [nums, List.getD_eq_getElem _ _ (by simpa using hm), List.getElem_map, List.getElem_iterate,
    iterate_skip1, ← List.cons_getElem_drop_succ (h := h), List.flatMap_cons, val1_encNat]

/-! ## Polynomial time -/

section
variable {Γ : Ctx} {s : Γ.ι → List Bool}

theorem poly_lead (hs : Poly Γ s) : Poly Γ fun i => lead (s i) :=
  (hs.list_takeWhile (q := fun _ b => b) Poly.var).list_length

theorem poly_val1 (hs : Poly Γ s) : Poly Γ fun i => val1 (s i) :=
  (Poly.list_take (poly_lead hs) (Poly.list_drop ((poly_lead hs).nat_add (QL.Poly.const 1)) hs)).list_reverse.nat_ofBits

theorem poly_skip1 (hs : Poly Γ s) : Poly Γ fun i => skip1 (s i) :=
  Poly.list_drop (((QL.Poly.const 2).nat_mul (poly_lead hs)).nat_add (QL.Poly.const 1)) hs

theorem skip1_sublist (j : ℕ) (s : List Bool) : (skip1^[j] s).Sublist s := by
  induction j with
  | zero => exact List.Sublist.refl _
  | succ j ih => rw [Function.iterate_succ_apply']; exact (List.drop_sublist _ _).trans ih

theorem poly_nums (hs : Poly Γ s) : Poly Γ fun i => nums (s i) := by
  refine (Poly.list_iterate (f := fun _ => skip1) hs.un_length hs (poly_skip1 Poly.var)
    ((Small.sublist hs).mono fun i x ⟨j, _, e⟩ => e ▸ skip1_sublist j (s i))).list_map (poly_val1 Poly.var)

end

end ParseProof

end C3
