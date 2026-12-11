import Rev4.RevDefs2
import QL.Close.Short.FP
import QL.Data.Index.Fun
import QL.Data.Ring.ZMod
import QL.Data.Number.Binary
import QL.Data.Basic.Prefix
import QL.Data.Basic.Unary

/-! # W4: reader A's string of a view is computed in polynomial time (constant dimension factor)

Route: Anthropic's `Poly` combinators (`QL.Data.*`), then `Poly.fp`. -/

namespace Rev4

open QL

namespace StrFPProof

variable {Γ : Ctx}

theorem poly_selfDelim {l : Γ.ι → List Bool} (h : Poly Γ l) :
    Poly Γ fun i => ReaderLat4A.selfDelim (l i) :=
  (h.list_flatMap (f := fun _ b => [true, b])
    (Poly.cons (QL.Poly.const (Γ := Γ.ext (fun _ => Bool) fun i x => x ∈ l i) (true : Bool))
      (Poly.cons Poly.var Poly.nil))).list_append (QL.Poly.const _)

theorem poly_encNat {a : Γ.ι → ℕ} (h : Poly Γ a) : Poly Γ fun i => ReaderLat4A.encNat (a i) :=
  poly_selfDelim h.nat_bits

theorem poly_encSample {d : Γ.ι → ℕ} {f : ∀ i, Fin (d i) → ℕ} {b : Γ.ι → ℕ} (hf : Poly Γ f)
    (hb : Poly Γ b) : Poly Γ fun i => ReaderLat4A.encSample (f i, b i) :=
  ((Poly.fun_map (φ := fun _ x => ReaderLat4A.encNat x) hf (poly_encNat Poly.var)).ofFn_fun.list_flatten.list_append
    (poly_encNat hb)).congr fun _ => rfl

theorem poly_encSamples {m d : Γ.ι → ℕ} {A : ∀ i, Fin (m i) → Fin (d i) → ℕ} {b : ∀ i, Fin (m i) → ℕ}
    (hA : Poly Γ A) (hb : Poly Γ b) :
    Poly Γ fun i => ReaderLat4A.encSamples (fun r => (A i r, b i r)) :=
  ((Poly.fun_map₂ (φ := fun i x y => ReaderLat4A.encSample (n' := d i) (x, y)) hA hb
    (poly_encSample Poly.var.fst Poly.var.snd)).ofFn_fun.list_flatten).congr fun _ => rfl

/-- The representatives of a vector of residues. -/
theorem poly_vals {d q : Γ.ι → ℕ} {a : ∀ i, Fin (d i) → ZMod (q i)} (ha : Poly Γ a) :
    Poly Γ fun i => fun j => (a i j).val :=
  (Poly.fun_map (φ := fun _ x => x.val) ha Poly.var.zmod_val).congr fun _ => rfl

theorem poly_readerStr {k : ℕ} {N : Γ.ι → ℕ} {v : ∀ i, View (fun _ => k) (N i)} (hN : PolyU Γ N)
    (hv : Poly Γ v) : Poly Γ fun i => readerStr (v i) := by
  have hNb : Poly Γ N := hN.toPoly
  have hc : Poly Γ fun _ => k := QL.Poly.const k
  have hd : Poly Γ fun i => k * N i := hc.nat_mul hNb
  have hm : Poly Γ fun i => QL.P04.sampleCount k (N i) :=
    ((((hc.nat_mul hNb).nat_add (QL.Poly.const 1)).nat_mul hNb).nat_add ((QL.Poly.const 2).nat_mul hNb)).congr
      fun _ => rfl
  have hq : Poly Γ fun i => 2 ^ N i := (QL.Poly.const 2).nat_pow hN
  have hMat : Poly Γ fun i => ((v i).1.1 : Fin (QL.P04.sampleCount k (N i)) → Fin (k * N i) → ZMod (2 ^ N i)) :=
    Poly.of_enc hv.fst.fst fun _ => rfl
  have hA : Poly Γ fun i => fun r j => ((v i).1.1 r j).val :=
    (Poly.fun_map (φ := fun i (row : Fin (k * N i) → ZMod (2 ^ N i)) => fun j => (row j).val) hMat (poly_vals Poly.var)).congr fun _ => rfl
  have hb : Poly Γ fun i => fun r => ((v i).1.2 r).val := poly_vals hv.fst.snd
  have hct : Poly Γ fun i => fun j => ((v i).2.1 j).val := poly_vals hv.snd.fst
  have hct2 : Poly Γ fun i => ((v i).2.2).val := hv.snd.snd.zmod_val
  exact (((((poly_encNat hd).list_append (poly_encNat hm)).list_append (poly_encNat hq)).list_append
    (poly_encSamples hA hb)).list_append (poly_encSample hct hct2)).congr fun _ => rfl

end StrFPProof

open StrFPProof in
theorem strFP_const (k : ℕ) : StrFP (fun _ => k) := by
  have input := Poly.given (x := fun p : (Σ n, View (fun _ => k) n) => (unary p.1, p.2))
  unfold StrFP
  exact (poly_readerStr (.of_unary input.fst) input.snd).fp

open StrFPProof in
theorem strCoinsFP_const (k : ℕ) : StrCoinsFP (fun _ => k) := by
  have input :=
    Poly.given (x := fun p : (Σ n, View (fun _ => k) n) × List Bool => ((unary p.1.1, p.1.2), p.2))
  unfold StrCoinsFP
  exact ((poly_readerStr (.of_unary input.fst.fst) input.fst.snd).mk input.snd).fp

end Rev4

#print axioms Rev4.strFP_const
#print axioms Rev4.strCoinsFP_const

