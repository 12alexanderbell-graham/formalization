import B4.StrFPBA
import Fwd4.StrFPb
import QL.Data.Basic.Loop

/-! # W3: reader B's word of a view is computed in polynomial time (run 2026-12-11T1828Z)

Route (as run 1228Z's `Rev4.strFP_const` and run 1428Z's `Fwd4.strFP_largest`): `readerStrB` is rewritten at the bit
level (`StrFPBProof.wordBits_encRegev`, module `B4.StrFPBA`), each piece is `Poly` by Anthropic's combinators, then
`Poly.fp`. One generic `poly_readerStrB` with `Poly Γ k` for the dimension factor serves both `k` constant and
`k = largestExponent c₀` (`Fwd4.poly_largest`). -/

namespace B4

open QL ReaderLat4B

namespace StrFPBProof

variable {Γ : Ctx}

theorem poly_natB {a : Γ.ι → ℕ} (h : Poly Γ a) : Poly Γ fun i => natB (a i) :=
  (Poly.ite' h.nat_eq_zero (QL.Poly.const [false, false, false])
    (h.nat_bits.list_reverse.list_flatMap (f := fun _ b => [false, false, b])
      (Poly.cons (QL.Poly.const false) (Poly.cons (QL.Poly.const false) (Poly.cons Poly.var Poly.nil))))).list_append
    (QL.Poly.const [false, true, false])

theorem poly_vecB {d : Γ.ι → ℕ} {f : ∀ i, Fin (d i) → ℕ} (hf : Poly Γ f) : Poly Γ fun i => vecB (f i) :=
  ((Poly.fun_map (φ := fun _ x => natB x) hf (poly_natB Poly.var)).ofFn_fun.list_flatten).congr fun _ => rfl

theorem poly_samplesB {m d : Γ.ι → ℕ} {A : ∀ i, Fin (m i) → Fin (d i) → ℕ} {b : ∀ i, Fin (m i) → ℕ}
    (hA : Poly Γ A) (hb : Poly Γ b) : Poly Γ fun i => samplesB (A i) (b i) :=
  ((Poly.fun_map₂ (φ := fun i x y => vecB (d := d i) x ++ natB y) hA hb
    ((poly_vecB Poly.var.fst).list_append (poly_natB Poly.var.snd))).ofFn_fun.list_flatten).congr fun _ => rfl

theorem poly_readerStrB {k : Γ.ι → ℕ} {N : Γ.ι → ℕ} {v : ∀ i, Rev4.View (fun _ => k i) (N i)}
    (hk : Poly Γ k) (hN : PolyU Γ N) (hv : Poly Γ v) : Poly Γ fun i => readerStrB (v i) := by
  have hNb : Poly Γ N := hN.toPoly
  have hMat : Poly Γ fun i =>
      ((v i).1.1 : Fin (QL.P04.sampleCount (k i) (N i)) → Fin (k i * N i) → ZMod (2 ^ N i)) :=
    Poly.of_enc hv.fst.fst fun _ => rfl
  have hA : Poly Γ fun i => fun r j => ((v i).1.1 r j).val :=
    (Poly.fun_map (φ := fun i (row : Fin (k i * N i) → ZMod (2 ^ N i)) => fun j => (row j).val) hMat
      (Rev4.StrFPProof.poly_vals Poly.var)).congr fun _ => rfl
  have hb : Poly Γ fun i => fun r => ((v i).1.2 r).val := Rev4.StrFPProof.poly_vals hv.fst.snd
  have hct : Poly Γ fun i => fun j => ((v i).2.1 j).val := Rev4.StrFPProof.poly_vals hv.snd.fst
  have hct2 : Poly Γ fun i => ((v i).2.2).val := hv.snd.snd.zmod_val
  refine (((((poly_natB hNb).list_append (poly_natB hk)).list_append (poly_samplesB hA hb)).list_append
    (poly_vecB hct)).list_append (poly_natB hct2)).congr fun i => ?_
  rw [readerStrB, wordBits_encRegev]

end StrFPBProof

open StrFPBProof

/-- W3. -/
theorem strFPB_const (k : ℕ) : StrFPB (fun _ => k) := by
  have input := Poly.given (x := fun p : (Σ n, Rev4.View (fun _ => k) n) => (unary p.1, p.2))
  unfold StrFPB
  exact (poly_readerStrB (k := fun _ => k) (QL.Poly.const k) (.of_unary input.fst) input.snd).fp

/-- W3. -/
theorem strCoinsFPB_const (k : ℕ) : StrCoinsFPB (fun _ => k) := by
  have input :=
    Poly.given (x := fun p : (Σ n, Rev4.View (fun _ => k) n) × List Bool => ((unary p.1.1, p.1.2), p.2))
  unfold StrCoinsFPB
  exact ((poly_readerStrB (k := fun _ => k) (QL.Poly.const k) (.of_unary input.fst.fst) input.fst.snd).mk
    input.snd).fp

/-- W3. -/
theorem strFPB_largest (c₀ : ℕ) : StrFPB (QL.P04.largestExponent c₀) := by
  have input := Poly.given (x := fun p : (Σ n, Rev4.View (QL.P04.largestExponent c₀) n) => (unary p.1, p.2))
  unfold StrFPB
  exact (poly_readerStrB (Fwd4.poly_largest c₀ (.of_unary input.fst)) (.of_unary input.fst) input.snd).fp

/-- W3. -/
theorem strCoinsFPB_largest (c₀ : ℕ) : StrCoinsFPB (QL.P04.largestExponent c₀) := by
  have input := Poly.given
    (x := fun p : (Σ n, Rev4.View (QL.P04.largestExponent c₀) n) × List Bool => ((unary p.1.1, p.1.2), p.2))
  unfold StrCoinsFPB
  exact ((poly_readerStrB (Fwd4.poly_largest c₀ (.of_unary input.fst.fst)) (.of_unary input.fst.fst)
    input.fst.snd).mk input.snd).fp

end B4

#print axioms B4.strFPB_const
#print axioms B4.strCoinsFPB_const
#print axioms B4.strFPB_largest
#print axioms B4.strCoinsFPB_largest
