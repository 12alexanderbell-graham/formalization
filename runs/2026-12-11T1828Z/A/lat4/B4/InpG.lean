import B4.InpGB

/-!
# Writer W4: `inputGapB'` (run 2026-12-11T1828Z)

The stack machine `TM3`: writer IB's setup (a clock of `cc · N²` symbols, `Machine4.InpB.setup_run`), then the
translator `R3` (`B4.InpGA`) with a tick of the clock before each step (`Spec.withClock`). It halts on every input
within `(2 cc + 5)(N + 1)²` steps; on reader B's word `encGap [n] [d0] B` the run of `R3` takes at most `cc · N²`
steps (`R3_run`), so the clock does not run out and `g3` gives Anthropic's string of `(B, d0)`.

`TM3` differs from writer IB's `TM` only at the clocked state `(nb nK, true)`; the setup run of `TM` transfers to
`TM3` by `transfer` with the phase `ph2`.
-/

noncomputable section

namespace B4
namespace InpG

open Machine4 Machine4.Spec Machine4.InpB

/-- The whole machine. -/
def TM3 : Spec Stk (SuSt ⊕ (St × Bool)) Sym := withClock R3 .clk sr sd

/-! ## The setup run of `TM` is a run of `TM3` -/

def ph2 : SuSt ⊕ (St × Bool) → ℕ
  | .inl _ => 0
  | .inr (q, true) => ph q
  | .inr (q, false) => if ph q = 1 then 0 else ph q

theorem TM_mono (q : SuSt ⊕ (St × Bool)) (o : Option Sym) (q' : SuSt ⊕ (St × Bool)) (pu : Stk → List Sym)
    (h : TM.δ q o = some (q', pu)) : ph2 q ≤ ph2 q' := by
  rcases q with s | ⟨q, _ | _⟩
  · exact Nat.zero_le _
  · cases o with
    | none => cases h
    | some x =>
      change some (Sum.inr (q, true), fun _ => []) = some (q', pu) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp only [ph2]; split_ifs <;> omega
  · change (R.δ q o).map (fun p => ((.inr (p.1, false) : SuSt ⊕ (St × Bool)), p.2)) = some (q', pu) at h
    rcases hd : R.δ q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have m := δR_mono q o q2 pu2 hd
      simp only [ph2]
      split_ifs with h2
      · have : ph q ≠ 1 := fun h1 => by have := δR_b q o q2 pu2 h1 hd; omega
        omega
      · exact m

theorem TM_b (q : SuSt ⊕ (St × Bool)) (o : Option Sym) (q' : SuSt ⊕ (St × Bool)) (pu : Stk → List Sym)
    (hq : ph2 q = 1) (h : TM.δ q o = some (q', pu)) : 1 < ph2 q' := by
  rcases q with s | ⟨q, _ | _⟩
  · simp [ph2] at hq
  · simp only [ph2] at hq; split_ifs at hq <;> omega
  · change (R.δ q o).map (fun p => ((.inr (p.1, false) : SuSt ⊕ (St × Bool)), p.2)) = some (q', pu) at h
    rcases hd : R.δ q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have := δR_b q o q2 pu2 hq hd
      simp only [ph2]; split_ifs <;> omega

theorem TM_ag (q : SuSt ⊕ (St × Bool)) (hq : ph2 q ≠ 1) : TM.rd q = TM3.rd q ∧ TM.δ q = TM3.δ q := by
  rcases q with s | ⟨q, _ | _⟩
  · exact ⟨rfl, rfl⟩
  · refine ⟨rfl, ?_⟩
    funext o; cases o <;> rfl
  · refine ⟨rfl, ?_⟩
    funext o
    change (R.δ q o).map (fun p => ((.inr (p.1, false) : SuSt ⊕ (St × Bool)), p.2)) =
      (R3.δ q o).map (fun p => ((.inr (p.1, false) : SuSt ⊕ (St × Bool)), p.2))
    rw [(R_R3_agree q hq).2]

theorem setup_run3 (s : List Bool) :
    ∃ S', TM3.Runs (init s) (.run (.inr (.dA, false)) S')
        ((s.length + 1) + (s.length + 1) + (s.length * (2 * s.length + 3) + 1)) ∧
      S' .inp = bs s ∧ S' .clk = rep (cc * s.length * s.length) ∧
      ∀ k ∈ [Stk.W, .O, .Hn, .Hk, .Hm, .Hp, .Hq, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .out],
        S' k = [] := by
  obtain ⟨S', h, a1, a2, a3⟩ := setup_run s
  exact ⟨S', transfer ph2 1 TM_mono TM_b TM_ag _ _ _ _ h (Or.inr ⟨_, _, rfl, by decide⟩), a1, a2, a3⟩

/-! ## The whole machine -/

theorem TM3_out (q : SuSt ⊕ (St × Bool)) (o : Option Sym) (q' : SuSt ⊕ (St × Bool)) (pu : Stk → List Sym)
    (h : TM3.δ q o = some (q', pu)) : ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  rcases q with s | ⟨q, _ | _⟩
  · exact TM_out (.inl s) o q' pu h
  · cases o with
    | none => cases h
    | some x =>
      change some (Sum.inr (q, true), fun _ => []) = some (q', pu) at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      intro y hy; simp at hy
  · change (R3.δ q o).map (fun p => ((.inr (p.1, false) : SuSt ⊕ (St × Bool)), p.2)) = some (q', pu) at h
    rcases hd : R3.δ q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; cases h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (δ3_push q o q2 pu2 hd).2

/-- The translation. -/
def g3 (s : List Bool) : List Bool := ((TM3.haltAt (init s)) .out).filterMap dec

theorem TM3_halts (s : List Bool) : ∃ t ≤ (2 * cc + 5) * (s.length + 1) ^ 2, ∃ S,
    TM3.Runs (init s) (.done S) t := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := setup_run3 s
  obtain ⟨t2, ht2, S2, h2⟩ := clock_total sr sd R3_rd R3_pu (cc * s.length * s.length) (.dA) S1
    (by rw [a2]; simp)
  refine ⟨_, ?_, S2, h1.trans h2⟩
  set L := s.length
  have e0 : cc * L * L = 256 * (L * L) := by simp [cc]; ring
  have e1 : (2 * cc + 5) * (L + 1) ^ 2 = 517 * (L * L) + 1034 * L + 517 := by simp [cc]; ring
  have e2 : L * (2 * L + 3) = 2 * (L * L) + 3 * L := by ring
  rw [e0] at ht2
  rw [e1, e2]
  omega

theorem TM3_computes : TM3.Computes (.inl .s1) Sym.b .inp .out g3 (2 * cc + 5) 2 := by
  intro s
  obtain ⟨t, ht, S, h⟩ := TM3_halts s
  refine ⟨t, ht, S, h, ?_⟩
  have hS : TM3.haltAt (init s) = S := haltAt_eq h
  have hr := Runs.out_range (M := TM3) .out Sym.b TM3_out (q := .inl .s1)
    (S := Function.update (fun _ => []) .inp (s.map Sym.b)) (by simp) h
  rw [g3, hS, dec_map _ hr]

theorem TM3_valid (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    g3 (bEnc (ReaderLat4B.encGap [n] [d0] B)) = outG B d0 := by
  set s := bEnc (ReaderLat4B.encGap [n] [d0] B)
  obtain ⟨S1, h1, a1, a2', a3⟩ := setup_run3 s
  obtain ⟨tR, htR, S2, h2, b1⟩ := R3_run n B d0 S1 a1 (fun j hj => a3 j (mem_of_sub hj (by decide)))
  have hle : tR ≤ cc * s.length * s.length := by
    have := htR; rw [sq] at this; rw [Nat.mul_assoc]; exact this
  have hclk : S1 .clk = rep tR ++ rep (cc * s.length * s.length - tR) := by
    rw [a2']; simp only [rep]; rw [← List.replicate_add, Nat.add_sub_cancel' hle]
  have hl := clock_lift sr sd R3_rd R3_pu tR .dA S1 (.done S2) (rep tR) (rep (cc * s.length * s.length - tR))
    h2 (by simp)
  rw [← hclk, Function.update_eq_self] at hl
  have h := h1.trans hl
  have hS : TM3.haltAt (init s) = Function.update S2 .clk (rep (cc * s.length * s.length - tR)) :=
    haltAt_eq h
  rw [g3, hS, Function.update_of_ne (by decide), b1, filterMap_dec]

/-! ## Anthropic's string of `(B, d0)` -/

theorem bitsOf_eqG {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    QL.bitsOf ((B : QL.RatMatrix n n), d0) = outG B d0 := by
  have h := Fwd4.GapM.bitsOf_gap (fun i j => B j i) d0
  have e : (Matrix.of fun i j => (fun i j => B j i) j i : QL.RatMatrix n n) = B := rfl
  rw [e] at h
  rw [h, matC_eqB, outG]
  simp

end InpG

open Machine4 Machine4.Spec Machine4.InpB InpG in
theorem inputGapB' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Machine4.Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ),
        g (Machine4.bEnc (ReaderLat4B.encGap [n] [d0] B)) = QL.bitsOf ((B : QL.RatMatrix n n), d0) := by
  refine ⟨Stk, SuSt ⊕ (St × Bool), Machine4.InpB.Sym, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TM3, .inl .s1, Machine4.InpB.Sym.b, fun x y h => by cases h; rfl, .inp, .out, g3, 2 * cc + 5, 2,
    TM3_computes, ?_⟩
  intro n B d0
  rw [TM3_valid, bitsOf_eqG]

end B4

#print axioms B4.inputGapB'
