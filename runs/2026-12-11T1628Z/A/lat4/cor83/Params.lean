import Cor83.ParamsDec

/-! # Writer D (run 2026-12-11T1628Z): `params_fp_of`

From `FP` of reader A's strings `encNat`, `encRat` of the parameters to `FP` of the numbers themselves: the strings
are read back in polynomial time (`ParamsDec.rd` reads a self-delimited prefix), by Anthropic's `Poly`
combinators (`FP.poly`, `Poly.fp`). -/

namespace Cor83

open ReaderLat4A QL ParamsDec

namespace ParamsDec

/-- The number written by `encNat`. -/
def decNat (s : List Bool) : ℕ := natOfBits (rd s).1.reverse

theorem decNat_encNat (a : ℕ) : decNat (encNat a) = a := by
  have h := rd_selfDelim (Nat.bits a) []
  rw [List.append_nil] at h
  simp [decNat, encNat, h]

/-- The rational number written by `encRat`. -/
def decRat (s : List Bool) : ℚ :=
  mkRat (bif ((rd s).1.reverse.headD false) then -((natOfBits (rd s).1.reverse.tail : ℕ) : ℤ)
      else ((natOfBits (rd s).1.reverse.tail : ℕ) : ℤ))
    (decNat (rd s).2.1)

theorem decRat_encRat (r : ℚ) : decRat (encRat r) = r := by
  have h := rd_selfDelim (decide (r.num < 0) :: Nat.bits r.num.natAbs) (encNat r.den)
  have hnum : (bif decide (r.num < 0) then -((r.num.natAbs : ℕ) : ℤ) else ((r.num.natAbs : ℕ) : ℤ)) = r.num := by
    by_cases hr : r.num < 0
    · simp [hr, abs_of_neg hr]
    · simp [hr, abs_of_nonneg (not_lt.1 hr)]
  simp only [decRat, encRat, encInt, h, List.reverse_reverse, List.headD_cons, List.tail_cons, natOfBits_bits,
    decNat_encNat, hnum]
  exact Rat.mkRat_self r

variable {Γ : Ctx}

theorem poly_decNat {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => decNat (s i) :=
  (poly_rd hs).fst.list_reverse.nat_ofBits

theorem poly_decRat {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => decRat (s i) := by
  have hr := poly_rd hs
  have hl : Poly Γ fun i => (rd (s i)).1.reverse := hr.fst.list_reverse
  have hn : Poly Γ fun i => ((natOfBits (rd (s i)).1.reverse.tail : ℕ) : ℤ) := hl.list_tail.nat_ofBits.int_natCast
  exact ((hl.list_headD (QL.Poly.const false)).cond_bool hn.int_neg.weakenSub hn.weakenSub).rat_mkRat
    (poly_decNat hr.snd.fst)

end ParamsDec

/-- Writer D. -/
theorem params_fp_of (q' m' : ℕ → ℕ) (β2 : ℕ → ℚ)
    (hq : QL.FP QL.unary fun n => encNat (q' n))
    (hm : QL.FP QL.unary fun n => encNat (m' n))
    (hb : QL.FP QL.unary fun n => encRat (β2 n)) :
    QL.FP QL.unary fun n => (if q' n = 0 then 1 else q' n, m' n, β2 n) := by
  have hq' : Poly (.given QL.unary) q' := (poly_decNat hq.poly).congr fun n => decNat_encNat _
  have hm' : Poly (.given QL.unary) m' := (poly_decNat hm.poly).congr fun n => decNat_encNat _
  have hb' : Poly (.given QL.unary) β2 := (poly_decRat hb.poly).congr fun n => decRat_encRat _
  exact ((hq'.nat_eq_zero.ite' (QL.Poly.const 1) hq').mk (hm'.mk hb')).fp

end Cor83

#print axioms Cor83.params_fp_of
