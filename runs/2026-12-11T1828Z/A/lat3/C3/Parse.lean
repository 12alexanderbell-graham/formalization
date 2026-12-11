import C3.ParseC

/-! # X3 (run 2026-12-11T1828Z): reader A's string, parsed in Anthropic's `Poly` language, into the frozen decoder

`F s = outC (secret (parseP s).1.2.2.2.2)`: `parseP` (module `C3.ParseC`) reads the numbers of `s` and builds the
frozen decoder's input, with `1 ≤ N, k, q` and `N, k, t ≤ s.length`; each piece is `Poly` (`poly_body`); the frozen
`secret` is composed through `hsec` by `FP.poly` and `Poly.le` / `Poly.le_given`; `outC` is `Poly` (`poly_outC`);
`Poly.fp` gives `FP`.

**The stub `fp_readerC` of `Iface.lean` is false** (not proved here). On `inputC k N q t a j z` the string has
`O(log t)` bits for `t` (`encNat t`, and `j i` may be `0`), while the frozen decoder's input has `N` residues of
`ZMod (2 ^ t)`, each encoded with its modulus `2 ^ t` (`Enc (ZMod q) := enc (q, x.cast)`), so `SecretFP` lets `secret`
run in time polynomial in `t`. A `secret` that reads `t` off the modulus of `j 0` and outputs `g t` (in `ZMod 2`,
`k = N = 1`, `q = 2`) for a `g` computable in time polynomial in `t` but not in `log t` (time hierarchy) satisfies
`hsec`, and any `F` as in the stub would compute `g` in time polynomial in `log t`. Proved here instead:
`fp_readerC_short`, the stub with the extra hypothesis `t ≤ (inputC k N q t a j z).length`. -/

namespace C3

namespace ParseProof

open QL QL.Common ReaderLat3A

variable {Γ : Ctx}

theorem poly_encNat {n : Γ.ι → ℕ} (h : Poly Γ n) : Poly Γ fun i => encNat (n i) := by
  have hs : PolyU Γ fun i => (n i).size := h.un_size
  have hb : Poly Γ fun i => natBits (n i) :=
    ((Poly.list_range hs).list_reverse.list_map (f := fun i b => (n i).testBit b)
      (h.weaken.nat_testBit Poly.var)).congr fun _ => rfl
  exact ((Poly.list_replicate hs (QL.Poly.const true)).list_append
    (Poly.cons (QL.Poly.const false) hb)).congr fun _ => rfl

theorem poly_outC {k q : Γ.ι → ℕ} {v : ∀ i, Fin (k i) → ZMod (q i)} (hv : Poly Γ v) :
    Poly Γ fun i => outC (v i) :=
  ((Poly.fun_map (φ := fun _ x => encNat x.val) hv (poly_encNat Poly.var.zmod_val)).ofFn_fun.list_flatten).congr
    fun _ => rfl

variable {s : Γ.ι → List Bool}

theorem poly_fld {m : Γ.ι → ℕ} (hs : Poly Γ s) (hm : Poly Γ m) : Poly Γ fun i => fld (s i) (m i) :=
  (poly_nums hs).list_getD hm (QL.Poly.const 0)

theorem poly_intOf {sg ab : Γ.ι → ℕ} (hsg : Poly Γ sg) (hab : Poly Γ ab) : Poly Γ fun i => intOf (sg i) (ab i) :=
  Poly.ite' hsg.nat_eq_zero hab.int_natCast hab.int_natCast.int_neg

theorem un_one : PolyU Γ fun _ => 1 := QL.Poly.const _

theorem poly_body (hs : Poly Γ s) :
    Poly Γ fun i => bodyG (s i) (NP (s i)) (kP (s i)) (qP (s i)) (tP (s i)) := by
  have hN : PolyU Γ fun i => NP (s i) :=
    Poly.un_max un_one (Poly.un_min_right (poly_fld hs (QL.Poly.const 1)) hs.un_length)
  have hk : PolyU Γ fun i => kP (s i) :=
    Poly.un_max un_one (Poly.un_min_right (poly_fld hs (QL.Poly.const 0)) hs.un_length)
  have hq : Poly Γ fun i => qP (s i) := (QL.Poly.const 1).nat_max (poly_fld hs (QL.Poly.const 2))
  have ht : PolyU Γ fun i => tP (s i) := Poly.un_min_right (poly_fld hs (QL.Poly.const 3)) hs.un_length
  have hNb := hN.toPoly
  have hkb := hk.toPoly
  have hA : Poly Γ fun i => matG (s i) (NP (s i)) (kP (s i)) (qP (s i)) := by
    refine Poly.of_enc (a := fun i => fun (x : Fin (NP (s i))) (y : Fin (kP (s i))) =>
      ((fld (s i) (4 + x * kP (s i) + y) : ℕ) : ZMod (qP (s i)))) ?_ fun _ => rfl
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hk.weaken) ?_
    exact Poly.zmod_natCast hq.weaken.weaken (poly_fld hs.weaken.weaken
      (((QL.Poly.const 4).nat_add (Poly.var.weaken.fin_val.nat_mul hkb.weaken.weaken)).nat_add Poly.var.fin_val))
  have hb : Poly Γ fun i => vecG (s i) (NP (s i)) (kP (s i)) (tP (s i)) := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    exact Poly.zmod_natCast ((QL.Poly.const 2).nat_pow ht).weaken (poly_fld hs.weaken
      (((QL.Poly.const 4).nat_add (hNb.weaken.nat_mul hkb.weaken)).nat_add Poly.var.fin_val))
  have hz : Poly Γ fun i => zG (s i) (NP (s i)) (kP (s i)) := by
    refine Poly.lam (PolyEnum.fin hN) ?_
    refine Poly.lam (PolyEnum.fin hN.weaken) ?_
    have base : Poly ((Γ.all fun i => Fin (NP (s i))).all fun p => Fin (NP (s p.1))) fun p =>
        4 + NP (s p.1.1) * kP (s p.1.1) + NP (s p.1.1) + p.1.2.1 * (NP (s p.1.1) * 2) :=
      (((QL.Poly.const 4).nat_add (hNb.weaken.weaken.nat_mul hkb.weaken.weaken)).nat_add hNb.weaken.weaken).nat_add
        (Poly.var.weaken.fin_val.nat_mul (hNb.weaken.weaken.nat_mul (QL.Poly.const 2)))
    have off (e : ℕ) : Poly ((Γ.all fun i => Fin (NP (s i))).all fun p => Fin (NP (s p.1))) fun p =>
        4 + NP (s p.1.1) * kP (s p.1.1) + NP (s p.1.1) + p.1.2.1 * (NP (s p.1.1) * 2) + (p.2.1 * 2 + e) :=
      base.nat_add ((Poly.var.fin_val.nat_mul (QL.Poly.const 2)).nat_add (QL.Poly.const e))
    exact (poly_intOf (poly_fld hs.weaken.weaken (off 0)) (poly_fld hs.weaken.weaken (off 1))).rat_intCast
  exact ((hA.mk hb).mk hz).congr fun _ => rfl

theorem poly_parse : Poly (.given fun s : List Bool => s) fun s => (parseP s).1.2.2.2.2 :=
  (poly_body Poly.given).of_enc fun _ => rfl

theorem poly_secret (secret : SecretFn) (hsec : SecretFP secret) :
    Poly (.given fun s : List Bool => s) fun s => secret (parseP s).1.2.2.2.2 :=
  (FP.poly hsec).le (Poly.le_given poly_parse)

end ParseProof

open QL ReaderLat3A

/-- X3, with the hypothesis `t ≤ (inputC k N q t a j z).length` added (the stub `fp_readerC` without it is false: see
the module docstring). -/
theorem fp_readerC_short (secret : SecretFn) (hsec : SecretFP secret) :
    ∃ F : List Bool → List Bool, FP (fun s : List Bool => s) F ∧
      ∀ (k N q t : ℕ) (a : Fin N → Fin k → Fin q) (j : Fin N → Fin (2 ^ t)) (z : Fin N → Fin N → ℤ),
        1 ≤ k → 1 ≤ N → 1 ≤ q → t ≤ (inputC k N q t a j z).length →
        F (inputC k N q t a j z) = outC (secret (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ))) := by
  refine ⟨fun s => outC (secret (ParseProof.parseP s).1.2.2.2.2),
    (ParseProof.poly_outC (ParseProof.poly_secret secret hsec)).fp, ?_⟩
  intro k N q t a j z hk hN hq ht
  let G : InputC → List Bool := fun x => outC (secret x.2.2.2.2)
  show G (ParseProof.parseP (inputC k N q t a j z)).1 = G ⟨N, k, q, t, (Bridge3.toSamplesC a j, fun i l => (z i l : ℚ))⟩
  rw [ParseProof.parseP_inputC a j z hk hN hq ht]

end C3

#print axioms C3.fp_readerC_short
