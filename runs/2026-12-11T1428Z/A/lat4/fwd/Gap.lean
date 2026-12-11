import Fwd4.GapA

/-!
# Writer W2: `inputGap'` (run 2026-12-11T1428Z)

The stack machine `TM2`: run 0428Z's setup (a clock of `cc · N²` symbols), then the translator `R2`
(`Fwd4.GapA`) with a tick of the clock before each step (`Spec.withClock`). It halts on every input within
`(2 cc + 5)(N + 1)²` steps; on reader A's GapSVP input `gapInput B d` the run of `R2` takes at most `cc · N²`
steps, so the clock does not run out and `g` gives Anthropic's string of `(Bᵀ, d)`.
-/

noncomputable section

namespace Fwd4
namespace GapM

open ReaderLat4A (selfDelim encNat encBasis encRat gapInput)
open Machine4 Machine4.Spec Machine4.InXd

/-! ## Anthropic's string of `(Bᵀ, d)` -/

theorem bitsOf_gap {n : ℕ} (B : Fin n → Fin n → ℚ) (d0 : ℚ) :
    QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) = true :: (matC B ++ ratC d0) := by
  have eM : (QL.enc (Matrix.of fun i j => B j i : QL.RatMatrix n n)).prefixCode =
      (QL.enc (fun i j => B j i : Fin n → Fin n → ℚ)).prefixCode := rfl
  simp only [QL.Enc.bitsOf, pc_pair, eM, pc_fun, pc_nat, pc_rat, matC]

theorem gapInput_eq {n : ℕ} (B : Fin n → Fin n → ℚ) (d0 : ℚ) :
    gapInput B d0 = encNat n ++ (encBasis B ++ encRat d0) := by
  simp [gapInput]

/-! ## The run of `R2` on reader A's input, and its length -/

theorem R2_run {n : ℕ} (B : Fin n → Fin n → ℚ) (d0 : ℚ) (S : Stk → List Sym)
    (hS : S .inp = bs (gapInput B d0))
    (h0 : ∀ k ∈ [Stk.O, .NB, .U, .U2, .V, .X, .Y, .D, .Z, .T, .CI, .CJ, .out], S k = []) :
    ∃ t ≤ cc * (gapInput B d0).length ^ 2, ∃ S', R2.Runs (.run (.inl .pa) S) (.done S') t ∧
      S' .out = bs (true :: (matC B ++ ratC d0)) := by
  obtain ⟨S1, h1, a1, a2, a3, a4⟩ := pre_run n.bits S (bs (encBasis B ++ encRat d0))
    (by rw [hS, gapInput_eq]; simp [encNat])
  obtain ⟨t2, ht2, S2, h2, b1⟩ := tail_run B d0 S1 a1 (by rw [a2, h0 .O (by simp)])
    (by rw [a3, h0 .NB (by simp)]; simp)
    (by
      intro k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (rw [a4 _ (by simp)]; exact h0 _ (by simp)))
  have h2' := runs_lift _ .cv S1 (.done S2) h2
  refine ⟨_, ?_, S2, h1.trans h2', b1⟩
  -- the time bound
  set N := (gapInput B d0).length with hN
  set E := (encY (rowsC B)).length with hE
  have hNe : N = (2 * n.bits.length + 2) + (encBasis B).length + (encRat d0).length := by
    rw [hN, gapInput_eq]; simp [encNat, selfDelim_length]; ring
  have hsq : n * n ≤ (encBasis B).length := by
    have := rows_sq n (rowsQ B) (rowsQ_len B)
    rw [rowsQ_length] at this; rw [encBasis_eq]; exact this
  have hEb : E ≤ 2 * (encBasis B).length + n := by
    have := rows_E (rowsQ B)
    rw [rowsQ_length] at this
    rw [hE, encY_rowsC, encBasis_eq]; exact this
  have hD := ratC_len d0
  have hC := colsOut_len (Gm B) n (2 * (encBasis B).length) (Gm_len B)
  have hbn := bits_length_le n
  set b := (encBasis B).length
  set r := (encRat d0).length
  set C := (colsOut (Gm B) n 0 n).length
  set nb := n.bits.length
  have hn : n ≤ n * n := Nat.le_mul_self n
  have hNb : b ≤ N := by omega
  have hn1 : n ≤ N := by omega
  have hnn : n * n ≤ N := by omega
  have hn3 : n * (n * n) ≤ N * N := Nat.mul_le_mul hn1 hnn
  have hnN : n * N ≤ N * N := Nat.mul_le_mul_right N hn1
  have hnnb : n * n * b ≤ N * N := Nat.mul_le_mul hnn hNb
  have hbits : nb * (3 * n + 4) ≤ n * (3 * n + 4) := Nat.mul_le_mul_right _ hbn
  have hC' : C ≤ 4 * (n * n) + 4 * n + 4 * (n * (n * n)) + 3 * (n * n) + 2 * (n * n * b) := by
    have : n * (4 * n + 4 + n * (4 * n + 3 + 2 * b)) =
        4 * (n * n) + 4 * n + 4 * (n * (n * n)) + 3 * (n * n) + 2 * (n * n * b) := by ring
    omega
  have hsq3 : n * (2 * E + 4 * (0 + n + n + 3) ^ 2) =
      2 * (n * E) + 4 * (4 * (n * (n * n)) + 12 * (n * n) + 9 * n) := by ring
  have hnE : n * E ≤ 3 * (N * N) := by
    have : E ≤ 3 * N := by omega
    calc n * E ≤ n * (3 * N) := Nat.mul_le_mul_left _ this
      _ = 3 * (n * N) := by ring
      _ ≤ 3 * (N * N) := by omega
  have hN1 : 1 ≤ N := by omega
  have hNN : N ≤ N * N := Nat.le_mul_self N
  have hcc : cc * N ^ 2 = 256 * (N * N) := by simp [cc]; ring
  rw [hcc]
  have hp : n * (2 * n + 3) = 2 * (n * n) + 3 * n := by ring
  have hb3 : n * (3 * n + 4) = 3 * (n * n) + 4 * n := by ring
  rw [hsq3] at ht2
  omega

/-! ## `R2` never touches the clock and writes only bits on `out` -/

theorem R2_push (q : PS ⊕ St) (o : Option Sym) (q' : PS ⊕ St) (pu : Stk → List Sym)
    (h : R2.δ q o = some (q', pu)) : pu .clk = [] ∧ ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  rcases q with p | q
  · change δ2 (.inl p) o = some (q', pu) at h
    unfold δ2 at h
    split at h <;> (try simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h) <;>
      (try (obtain ⟨-, rfl⟩ := h; exact ⟨by simp [pp], fun x hx => by simp [pp] at hx⟩)) <;> simp_all
  · change (δR q o).map (fun p => ((.inr p.1 : PS ⊕ St), p.2)) = some (q', pu) at h
    rcases hd : δR q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact δR_push q o q2 pu2 hd

theorem R2_rd (q : PS ⊕ St) : R2.rd q ≠ some .clk := by
  rcases q with p | q
  · simp [R2, rd2]
  · exact R_rd q

theorem R2_pu (q : PS ⊕ St) (o : Option Sym) (q' : PS ⊕ St) (pu : Stk → List Sym)
    (h : R2.δ q o = some (q', pu)) : pu .clk = [] := (R2_push q o q' pu h).1

/-! ## Setup and the whole machine -/

def sd2 : SuSt → Option Sym → Option ((SuSt ⊕ ((PS ⊕ St) × Bool)) × (Stk → List Sym))
  | .s1, some x => some (.inl .s1, pp [(.P, [x]), (.A, [.t])])
  | .s1, none => some (.inl .s2, pp [])
  | .s2, some x => some (.inl .s2, pp [(.inp, [x]), (.B, [.t])])
  | .s2, none => some (.inl .s3, pp [])
  | .s3, some _ => some (.inl .s4, pp [])
  | .s3, none => some (.inr (.inl .pa, false), pp [])
  | .s4, some _ => some (.inl .s4, pp [(.B2, [.t]), (.clk, rep cc)])
  | .s4, none => some (.inl .s5, pp [])
  | .s5, some _ => some (.inl .s5, pp [(.B, [.t])])
  | .s5, none => some (.inl .s3, pp [])

/-- The whole machine. -/
def TM2 : Spec Stk (SuSt ⊕ ((PS ⊕ St) × Bool)) Sym := withClock R2 .clk sr sd2

theorem TM2_out (q : SuSt ⊕ ((PS ⊕ St) × Bool)) (o : Option Sym) (q' : SuSt ⊕ ((PS ⊕ St) × Bool))
    (pu : Stk → List Sym) (h : TM2.δ q o = some (q', pu)) : ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  rcases q with s | ⟨q, _ | _⟩
  · cases s <;> cases o <;> simp only [TM2, withClock, sd2, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨-, rfl⟩ := h <;> intro x hx <;> simp [pp] at hx
  · cases o <;> simp only [TM2, withClock, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x hx; simp at hx
  · simp only [TM2, withClock] at h
    rcases hd : R2.δ q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (R2_push q o q2 pu2 hd).2

theorem sq_loop2 (N : ℕ) : ∀ (a : ℕ) (S : Stk → List Sym), S .A = rep a → S .B = rep N → S .B2 = [] →
    ∃ S', TM2.Runs (.run (.inl .s3) S) (.run (.inr (.inl .pa, false)) S') (a * (2 * N + 3) + 1) ∧
      S' .clk = rep (cc * N * a) ++ S .clk ∧ Fr [.A, .B, .B2, .clk] S S'
  | 0, S, hA, _, _ => by
    obtain ⟨S1, h1, e1⟩ : ∃ S1, TM2.Runs (.run (.inl .s3) S) (.run (.inr (.inl .pa, false)) S1) 1 ∧
        S1 = pushAll [] S := ⟨_, step_empty (M := TM2) (q := .inl .s3) (k := .A) rfl (by simpa using hA) rfl, rfl⟩
    refine ⟨S1, h1.cast (by ring), by rw [e1]; simp, ?_⟩
    intro k _; rw [e1]; simp
  | a + 1, S, hA, hB, hB2 => by
    obtain ⟨S1, h1, e1⟩ : ∃ S1, TM2.Runs (.run (.inl .s3) S) (.run (.inl .s4) S1) 1 ∧
        S1 = pushAll [] (Function.update S .A (rep a)) :=
      ⟨_, step_pop (M := TM2) (q := .inl .s3) (k := .A) (x := .t) rfl
        (by simpa [List.replicate_succ] using hA) rfl, rfl⟩
    obtain ⟨S2, h2, e2⟩ : ∃ S2, TM2.Runs (.run (.inl .s4) S1) (.run (.inl .s4) S2) N ∧ S2 =
        Function.update (Function.update (Function.update S1 .B []) .B2
          ((rep N).reverse.flatMap (fun _ => [Sym.t]) ++ S1 .B2)) .clk
          ((rep N).reverse.flatMap (fun _ => rep cc) ++ S1 .clk) :=
      ⟨_, (loop2 (M := TM2) (q := .inl .s4) (k := .B) (k2 := .B2) (k3 := .clk) rfl (by decide) (by decide)
        (by decide) (fun _ => [Sym.t]) (fun _ => rep cc) (rep N) (fun _ _ => rfl) S1 []
        (by rw [e1]; simp [hB])).cast (by simp), rfl⟩
    obtain ⟨S3, h3, e3⟩ : ∃ S3, TM2.Runs (.run (.inl .s4) S2) (.run (.inl .s5) S3) 1 ∧ S3 = pushAll [] S2 :=
      ⟨_, step_empty (M := TM2) (q := .inl .s4) (k := .B) rfl (by rw [e2]; simp) rfl, rfl⟩
    obtain ⟨S4, h4, e4⟩ : ∃ S4, TM2.Runs (.run (.inl .s5) S3) (.run (.inl .s5) S4) N ∧ S4 =
        Function.update (Function.update S3 .B2 []) .B ((rep N).reverse.flatMap (fun y => [y]) ++ S3 .B) :=
      ⟨_, (loop1 (M := TM2) (q := .inl .s5) (k := .B2) (k2 := .B) rfl (by decide) (fun y => [y]) (rep N)
        (fun y hy => by rw [mem_rep hy]; rfl) S3 [] (by rw [e3, e2, e1]; simp [hB2, flatMap_const_t])).cast
        (by simp), rfl⟩
    obtain ⟨S5, h5, e5⟩ : ∃ S5, TM2.Runs (.run (.inl .s5) S4) (.run (.inl .s3) S5) 1 ∧ S5 = pushAll [] S4 :=
      ⟨_, step_empty (M := TM2) (q := .inl .s5) (k := .B2) rfl (by rw [e4]; simp) rfl, rfl⟩
    obtain ⟨S6, h6, f1, f2⟩ := sq_loop2 N a S5 (by rw [e5, e4, e3, e2, e1]; simp)
      (by rw [e5, e4, e3, e2]; simp [flatMap_const_t]) (by rw [e5, e4]; simp)
    refine ⟨S6, (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))).cast (by ring), ?_, ?_⟩
    · rw [f1, e5, e4, e3, e2]
      simp only [pushAll_nil, Function.update_apply, reduceCtorEq, ↓reduceIte, rep, List.reverse_replicate,
        rep_flatMapc]
      rw [e1]
      simp only [pushAll_nil, Function.update_apply, reduceCtorEq, ↓reduceIte, ← List.append_assoc,
        ← List.replicate_add]
      congr 2 <;> ring
    · intro k hk
      rw [f2 k hk, e5, e4, e3, e2, e1]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
      simp [Function.update_apply, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]

/-- The start configuration. -/
def init2 (s : List Bool) : Cfg Stk (SuSt ⊕ ((PS ⊕ St) × Bool)) Sym :=
  .run (.inl .s1) (Function.update (fun _ => []) .inp (s.map Sym.b))

theorem setup_run2 (s : List Bool) :
    ∃ S', TM2.Runs (init2 s) (.run (.inr (.inl .pa, false)) S')
        ((s.length + 1) + (s.length + 1) + (s.length * (2 * s.length + 3) + 1)) ∧
      S' .inp = bs s ∧ S' .clk = rep (cc * s.length * s.length) ∧
      ∀ k ∈ [Stk.O, .NB, .U, .U2, .V, .X, .Y, .D, .Z, .T, .CI, .CJ, .out], S' k = [] := by
  set S0 : Stk → List Sym := Function.update (fun _ => []) .inp (s.map Sym.b) with hS0
  obtain ⟨S1, h1, e1⟩ : ∃ S1, TM2.Runs (.run (.inl .s1) S0) (.run (.inl .s1) S1) s.length ∧ S1 =
      Function.update (Function.update (Function.update S0 .inp []) .P
        ((bs s).reverse.flatMap (fun y => [y]) ++ S0 .P)) .A
        ((bs s).reverse.flatMap (fun _ => [Sym.t]) ++ S0 .A) :=
    ⟨_, (loop2 (M := TM2) (q := .inl .s1) (k := .inp) (k2 := .P) (k3 := .A) rfl (by decide) (by decide)
      (by decide) (fun y => [y]) (fun _ => [Sym.t]) (bs s) (fun _ _ => rfl) S0 [] (by simp [hS0])).cast
      (by simp), rfl⟩
  obtain ⟨S2, h2, e2⟩ : ∃ S2, TM2.Runs (.run (.inl .s1) S1) (.run (.inl .s2) S2) 1 ∧ S2 = pushAll [] S1 :=
    ⟨_, step_empty (M := TM2) (q := .inl .s1) (k := .inp) rfl (by rw [e1]; simp) rfl, rfl⟩
  obtain ⟨S3, h3, e3⟩ : ∃ S3, TM2.Runs (.run (.inl .s2) S2) (.run (.inl .s2) S3) s.length ∧ S3 =
      Function.update (Function.update (Function.update S2 .P []) .inp
        ((bs s).reverse.reverse.flatMap (fun y => [y]) ++ S2 .inp)) .B
        ((bs s).reverse.reverse.flatMap (fun _ => [Sym.t]) ++ S2 .B) :=
    ⟨_, (loop2 (M := TM2) (q := .inl .s2) (k := .P) (k2 := .inp) (k3 := .B) rfl (by decide) (by decide)
      (by decide) (fun y => [y]) (fun _ => [Sym.t]) (bs s).reverse (fun _ _ => rfl) S2 []
      (by rw [e2, e1]; simp [hS0, flatMap_single])).cast (by simp), rfl⟩
  obtain ⟨S4, h4, e4⟩ : ∃ S4, TM2.Runs (.run (.inl .s2) S3) (.run (.inl .s3) S4) 1 ∧ S4 = pushAll [] S3 :=
    ⟨_, step_empty (M := TM2) (q := .inl .s2) (k := .P) rfl (by rw [e3]; simp) rfl, rfl⟩
  have hrep : ∀ l : List Sym, l.flatMap (fun _ => [Sym.t]) = rep l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [ih, List.replicate_succ]
  obtain ⟨S5, h5, f1, f2⟩ := sq_loop2 s.length s.length S4
    (by rw [e4, e3, e2, e1]; simp [hrep, hS0]) (by rw [e4, e3, e2, e1]; simp [hrep, hS0])
    (by rw [e4, e3, e2, e1]; simp [hS0])
  refine ⟨S5, ((h1.trans h2).trans ((h3.trans h4).trans h5)).cast (by ring), ?_, ?_, ?_⟩
  · rw [f2 .inp (by simp), e4, e3]; simp [flatMap_single, e2, e1]
  · rw [f1, e4, e3, e2, e1]; simp [hS0]
  · intro k hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rw [f2 k (by rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp),
      e4, e3, e2, e1]
    rcases hk with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [hS0]

/-- The translation. -/
def g2 (s : List Bool) : List Bool := ((TM2.haltAt (init2 s)) .out).filterMap dec

theorem TM2_halts (s : List Bool) : ∃ t ≤ (2 * cc + 5) * (s.length + 1) ^ 2, ∃ S,
    TM2.Runs (init2 s) (.done S) t := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := setup_run2 s
  obtain ⟨t2, ht2, S2, h2⟩ := clock_total sr sd2 R2_rd R2_pu (cc * s.length * s.length) (.inl .pa) S1
    (by rw [a2]; simp)
  refine ⟨_, ?_, S2, h1.trans h2⟩
  set L := s.length
  have e0 : cc * L * L = 256 * (L * L) := by simp [cc]; ring
  have e1 : (2 * cc + 5) * (L + 1) ^ 2 = 517 * (L * L) + 1034 * L + 517 := by simp [cc]; ring
  have e2 : L * (2 * L + 3) = 2 * (L * L) + 3 * L := by ring
  rw [e0] at ht2
  rw [e1, e2]
  omega

theorem TM2_computes : TM2.Computes (.inl .s1) Sym.b .inp .out g2 (2 * cc + 5) 2 := by
  intro s
  obtain ⟨t, ht, S, h⟩ := TM2_halts s
  refine ⟨t, ht, S, h, ?_⟩
  have hS : TM2.haltAt (init2 s) = S := haltAt_eq h
  have hr := Runs.out_range (M := TM2) .out Sym.b TM2_out (q := .inl .s1)
    (S := Function.update (fun _ => []) .inp (s.map Sym.b)) (by simp) h
  rw [g2, hS, dec_map _ hr]

theorem TM2_valid {n : ℕ} (B : Fin n → Fin n → ℚ) (d0 : ℚ) :
    g2 (gapInput B d0) = true :: (matC B ++ ratC d0) := by
  set s := gapInput B d0
  obtain ⟨S1, h1, a1, a2', a3⟩ := setup_run2 s
  obtain ⟨tR, htR, S2, h2, b1⟩ := R2_run B d0 S1 a1 a3
  have hle : tR ≤ cc * s.length * s.length := by
    have := htR; rw [sq] at this; rw [Nat.mul_assoc]; exact this
  have hclk : S1 .clk = rep tR ++ rep (cc * s.length * s.length - tR) := by
    rw [a2']; simp only [rep]; rw [← List.replicate_add, Nat.add_sub_cancel' hle]
  have hl := clock_lift sr sd2 R2_rd R2_pu tR (.inl .pa) S1 (.done S2) (rep tR)
    (rep (cc * s.length * s.length - tR)) h2 (by simp)
  rw [← hclk, Function.update_eq_self] at hl
  have h := h1.trans hl
  have hS : TM2.haltAt (init2 s) = Function.update S2 .clk (rep (cc * s.length * s.length - tR)) :=
    haltAt_eq h
  rw [g2, hS, Function.update_of_ne (by decide), b1, filterMap_dec]

end GapM

open ReaderLat4A Machine4
open GapM InXd

theorem inputGap' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n : ℕ) (B : Fin n → Fin n → ℚ) (d0 : ℚ),
        g (gapInput B d0) = QL.bitsOf ((Matrix.of fun i j => B j i : QL.RatMatrix n n), d0) := by
  refine ⟨Stk, SuSt ⊕ ((PS ⊕ St) × Bool), InXd.Sym, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TM2, .inl .s1, InXd.Sym.b, fun x y h => by cases h; rfl, .inp, .out, g2, 2 * cc + 5, 2,
    TM2_computes, ?_⟩
  intro n B d0
  rw [TM2_valid, bitsOf_gap]

end Fwd4

#print axioms Fwd4.inputGap'
