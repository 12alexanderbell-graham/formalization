import Rev4.StrFP

/-! # Reader A's string of a view in polynomial time, for the dimension factor of Corollary 1.4 (b)
(run 2026-12-11T1428Z)

Run 1228Z's `Rev4.StrFPProof.poly_readerStr` for a dimension factor `k` that depends on the index (`Poly Γ k` in place
of a constant), then `StrFP`/`StrCoinsFP` for `k = largestExponent c₀ = Nat.log (Nat.clog 2 n) (n ^ c₀)` by
Anthropic's `nat_log`, `nat_clog`, `nat_pow`. With run 1228Z's `Rev4.advA_ppt`, every reader-A adversary is a frozen
`PPTInParameter` adversary for the views of `EncryptionFromGapSVP c (largestExponent c₀) _`. -/

namespace Fwd4

open QL Rev4 Rev4.StrFPProof

theorem poly_readerStr' {Γ : Ctx} {k : Γ.ι → ℕ} {N : Γ.ι → ℕ} {v : ∀ i, View (fun _ => k i) (N i)}
    (hk : Poly Γ k) (hN : PolyU Γ N) (hv : Poly Γ v) : Poly Γ fun i => readerStr (v i) := by
  have hNb : Poly Γ N := hN.toPoly
  have hd : Poly Γ fun i => k i * N i := hk.nat_mul hNb
  have hm : Poly Γ fun i => QL.P04.sampleCount (k i) (N i) :=
    ((((hk.nat_mul hNb).nat_add (QL.Poly.const 1)).nat_mul hNb).nat_add ((QL.Poly.const 2).nat_mul hNb)).congr
      fun _ => rfl
  have hq : Poly Γ fun i => 2 ^ N i := (QL.Poly.const 2).nat_pow hN
  have hMat : Poly Γ fun i =>
      ((v i).1.1 : Fin (QL.P04.sampleCount (k i) (N i)) → Fin (k i * N i) → ZMod (2 ^ N i)) :=
    Poly.of_enc hv.fst.fst fun _ => rfl
  have hA : Poly Γ fun i => fun r j => ((v i).1.1 r j).val :=
    (Poly.fun_map (φ := fun i (row : Fin (k i * N i) → ZMod (2 ^ N i)) => fun j => (row j).val) hMat
      (poly_vals Poly.var)).congr fun _ => rfl
  have hb : Poly Γ fun i => fun r => ((v i).1.2 r).val := poly_vals hv.fst.snd
  have hct : Poly Γ fun i => fun j => ((v i).2.1 j).val := poly_vals hv.snd.fst
  have hct2 : Poly Γ fun i => ((v i).2.2).val := hv.snd.snd.zmod_val
  exact (((((poly_encNat hd).list_append (poly_encNat hm)).list_append (poly_encNat hq)).list_append
    (poly_encSamples hA hb)).list_append (poly_encSample hct hct2)).congr fun _ => rfl

theorem poly_largest {Γ : Ctx} {N : Γ.ι → ℕ} (c₀ : ℕ) (hN : PolyU Γ N) :
    Poly Γ fun i => QL.P04.largestExponent c₀ (N i) :=
  ((QL.Poly.const 2).nat_clog hN.toPoly).nat_log (hN.toPoly.nat_pow (QL.Poly.const (QL.UnaryNumber.mk c₀)))

theorem strFP_largest (c₀ : ℕ) : StrFP (QL.P04.largestExponent c₀) := by
  have input := Poly.given (x := fun p : (Σ n, View (QL.P04.largestExponent c₀) n) => (unary p.1, p.2))
  unfold StrFP
  exact (poly_readerStr' (poly_largest c₀ (.of_unary input.fst)) (.of_unary input.fst) input.snd).fp

theorem strCoinsFP_largest (c₀ : ℕ) : StrCoinsFP (QL.P04.largestExponent c₀) := by
  have input := Poly.given
    (x := fun p : (Σ n, View (QL.P04.largestExponent c₀) n) × List Bool => ((unary p.1.1, p.1.2), p.2))
  unfold StrCoinsFP
  exact ((poly_readerStr' (poly_largest c₀ (.of_unary input.fst.fst)) (.of_unary input.fst.fst)
    input.fst.snd).mk input.snd).fp

end Fwd4

#print axioms Fwd4.strFP_largest
#print axioms Fwd4.strCoinsFP_largest
