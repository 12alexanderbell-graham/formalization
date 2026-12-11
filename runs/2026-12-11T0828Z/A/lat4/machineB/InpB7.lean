import Machine4.InpB6

/-!
# Writer IB, part 7: the clock, and `inputXdB'` (run 2026-12-11T0828Z)

The stack machine `TM`: a setup part copies the input length `N` into a clock of `cc · N²` symbols, then the
translator `R` runs with a tick of the clock before each of its steps (`Spec.withClock`, run 0428Z's writer G), so `TM`
halts on every input within `(2 cc + 5)(N + 1)²` steps. `g s` is what `TM` leaves on the output stack; on
`bEnc (encGap [n, k, m, p, q] [a2, d0] B)` the run of `R` takes at most `cc · N²` steps (`R_run`), so the clock does
not run out and `g` gives Anthropic's string of `((n,q,k,m,p,a2), B, d0)`.
-/

noncomputable section

namespace Machine4
namespace InpB

open Spec InXd

/-! ## `R` never touches the clock and writes only bits on `out` -/

@[simp] theorem tgt_ne_clk (c : NC) : tgt c ≠ .clk := by
  cases c with
  | num r s => cases r <;> intro h <;> cases h
  | den r => cases r <;> decide
  | _ => decide
@[simp] theorem tgt_ne_out (c : NC) : tgt c ≠ .out := by
  cases c with
  | num r s => cases r <;> intro h <;> cases h
  | den r => cases r <;> decide
  | _ => decide
@[simp] theorem cnt_ne_clk (w : Bool) : cnt w ≠ .clk := by cases w <;> decide
@[simp] theorem cnt_ne_out (w : Bool) : cnt w ≠ .out := by cases w <;> decide

theorem δR_push (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (h : δR q o = some (q', pu)) :
    pu .clk = [] ∧ ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  unfold δR at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨-, rfl⟩ := h <;>
    exact ⟨by simp [pp], fun x hx => by simp [pp] at hx <;> exact ⟨_, hx⟩⟩

theorem R_rd (q : St) : R.rd q ≠ some .clk := by
  cases q <;> simp [R, rdR] <;> (try (rename_i j; cases j <;> decide)) <;> (try (rename_i w; cases w <;> decide))

theorem R_pu (q : St) (o : Option Sym) (q' : St) (pu : Stk → List Sym) (h : R.δ q o = some (q', pu)) :
    pu .clk = [] := (δR_push q o q' pu h).1

/-! ## Setup and the whole machine -/

inductive SuSt
  | s1 | s2 | s3 | s4 | s5
  deriving DecidableEq

instance : Fintype SuSt := ⟨{.s1, .s2, .s3, .s4, .s5}, by intro x; cases x <;> simp⟩

def sr : SuSt → Option Stk
  | .s1 => some .inp
  | .s2 => some .P
  | .s3 => some .A
  | .s4 => some .B
  | .s5 => some .B2

def sd : SuSt → Option Sym → Option ((SuSt ⊕ (St × Bool)) × (Stk → List Sym))
  | .s1, some x => some (.inl .s1, pp [(.P, [x]), (.A, [.t])])
  | .s1, none => some (.inl .s2, pp [])
  | .s2, some x => some (.inl .s2, pp [(.inp, [x]), (.B, [.t])])
  | .s2, none => some (.inl .s3, pp [])
  | .s3, some _ => some (.inl .s4, pp [])
  | .s3, none => some (.inr (.dA, false), pp [])
  | .s4, some _ => some (.inl .s4, pp [(.B2, [.t]), (.clk, rep cc)])
  | .s4, none => some (.inl .s5, pp [])
  | .s5, some _ => some (.inl .s5, pp [(.B, [.t])])
  | .s5, none => some (.inl .s3, pp [])

/-- The whole machine. -/
def TM : Spec Stk (SuSt ⊕ (St × Bool)) Sym := withClock R .clk sr sd

theorem TM_out (q : SuSt ⊕ (St × Bool)) (o : Option Sym) (q' : SuSt ⊕ (St × Bool)) (pu : Stk → List Sym)
    (h : TM.δ q o = some (q', pu)) : ∀ x ∈ pu .out, ∃ b, x = Sym.b b := by
  rcases q with s | ⟨q, _ | _⟩
  · cases s <;> cases o <;> simp only [TM, withClock, sd, Option.some.injEq, Prod.mk.injEq] at h <;>
      obtain ⟨-, rfl⟩ := h <;> intro x hx <;> simp [pp] at hx
  · cases o <;> simp only [TM, withClock, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h
    obtain ⟨-, rfl⟩ := h
    intro x hx; simp at hx
  · simp only [TM, withClock] at h
    rcases hd : R.δ q o with _ | ⟨q2, pu2⟩
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact (δR_push q o q2 pu2 hd).2

theorem rep_flatMapc (N : ℕ) :
    (List.replicate N Sym.t).flatMap (fun _ => List.replicate cc Sym.t) = List.replicate (cc * N) Sym.t := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, show cc * (N + 1) = cc + cc * N by ring,
      List.replicate_add]

theorem flatMap_const_t (l : List Sym) : l.flatMap (fun _ => [Sym.t]) = List.replicate l.length Sym.t := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [ih, List.replicate_succ]

theorem sq_loop (N : ℕ) : ∀ (a : ℕ) (S : Stk → List Sym), S .A = rep a → S .B = rep N → S .B2 = [] →
    ∃ S', TM.Runs (.run (.inl .s3) S) (.run (.inr (.dA, false)) S') (a * (2 * N + 3) + 1) ∧
      S' .clk = rep (cc * N * a) ++ S .clk ∧ Fr [.A, .B, .B2, .clk] S S'
  | 0, S, hA, _, _ => by
    obtain ⟨S1, h1, e1⟩ : ∃ S1, TM.Runs (.run (.inl .s3) S) (.run (.inr (.dA, false)) S1) 1 ∧
        S1 = pushAll [] S := ⟨_, step_empty (M := TM) (q := .inl .s3) (k := .A) rfl (by simpa using hA) rfl, rfl⟩
    refine ⟨S1, h1.cast (by ring), by rw [e1]; simp, ?_⟩
    intro k _; rw [e1]; simp
  | a + 1, S, hA, hB, hB2 => by
    obtain ⟨S1, h1, e1⟩ : ∃ S1, TM.Runs (.run (.inl .s3) S) (.run (.inl .s4) S1) 1 ∧
        S1 = pushAll [] (Function.update S .A (rep a)) :=
      ⟨_, step_pop (M := TM) (q := .inl .s3) (k := .A) (x := .t) rfl
        (by simpa [List.replicate_succ] using hA) rfl, rfl⟩
    obtain ⟨S2, h2, e2⟩ : ∃ S2, TM.Runs (.run (.inl .s4) S1) (.run (.inl .s4) S2) N ∧ S2 =
        Function.update (Function.update (Function.update S1 .B []) .B2
          ((rep N).reverse.flatMap (fun _ => [Sym.t]) ++ S1 .B2)) .clk
          ((rep N).reverse.flatMap (fun _ => rep cc) ++ S1 .clk) :=
      ⟨_, (loop2 (M := TM) (q := .inl .s4) (k := .B) (k2 := .B2) (k3 := .clk) rfl (by decide) (by decide)
        (by decide) (fun _ => [Sym.t]) (fun _ => rep cc) (rep N) (fun _ _ => rfl) S1 []
        (by rw [e1]; simp [hB])).cast (by simp), rfl⟩
    obtain ⟨S3, h3, e3⟩ : ∃ S3, TM.Runs (.run (.inl .s4) S2) (.run (.inl .s5) S3) 1 ∧ S3 = pushAll [] S2 :=
      ⟨_, step_empty (M := TM) (q := .inl .s4) (k := .B) rfl (by rw [e2]; simp) rfl, rfl⟩
    obtain ⟨S4, h4, e4⟩ : ∃ S4, TM.Runs (.run (.inl .s5) S3) (.run (.inl .s5) S4) N ∧ S4 =
        Function.update (Function.update S3 .B2 []) .B ((rep N).reverse.flatMap (fun y => [y]) ++ S3 .B) :=
      ⟨_, (loop1 (M := TM) (q := .inl .s5) (k := .B2) (k2 := .B) rfl (by decide) (fun y => [y]) (rep N)
        (fun y hy => by rw [mem_rep hy]; rfl) S3 [] (by rw [e3, e2, e1]; simp [hB2, flatMap_const_t])).cast
        (by simp), rfl⟩
    obtain ⟨S5, h5, e5⟩ : ∃ S5, TM.Runs (.run (.inl .s5) S4) (.run (.inl .s3) S5) 1 ∧ S5 = pushAll [] S4 :=
      ⟨_, step_empty (M := TM) (q := .inl .s5) (k := .B2) rfl (by rw [e4]; simp) rfl, rfl⟩
    obtain ⟨S6, h6, f1, f2⟩ := sq_loop N a S5 (by rw [e5, e4, e3, e2, e1]; simp)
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
def init (s : List Bool) : Cfg Stk (SuSt ⊕ (St × Bool)) Sym :=
  .run (.inl .s1) (Function.update (fun _ => []) .inp (s.map Sym.b))

theorem setup_run (s : List Bool) :
    ∃ S', TM.Runs (init s) (.run (.inr (.dA, false)) S')
        ((s.length + 1) + (s.length + 1) + (s.length * (2 * s.length + 3) + 1)) ∧
      S' .inp = bs s ∧ S' .clk = rep (cc * s.length * s.length) ∧
      ∀ k ∈ [Stk.W, .O, .Hn, .Hk, .Hm, .Hp, .Hq, .F, .G, .Dn, .Dd, .NB, .NB2, .U, .U2, .T, .CI, .CJ, .out],
        S' k = [] := by
  set S0 : Stk → List Sym := Function.update (fun _ => []) .inp (s.map Sym.b) with hS0
  obtain ⟨S1, h1, e1⟩ : ∃ S1, TM.Runs (.run (.inl .s1) S0) (.run (.inl .s1) S1) s.length ∧ S1 =
      Function.update (Function.update (Function.update S0 .inp []) .P
        ((bs s).reverse.flatMap (fun y => [y]) ++ S0 .P)) .A
        ((bs s).reverse.flatMap (fun _ => [Sym.t]) ++ S0 .A) :=
    ⟨_, (loop2 (M := TM) (q := .inl .s1) (k := .inp) (k2 := .P) (k3 := .A) rfl (by decide) (by decide)
      (by decide) (fun y => [y]) (fun _ => [Sym.t]) (bs s) (fun _ _ => rfl) S0 [] (by simp [hS0])).cast
      (by simp), rfl⟩
  obtain ⟨S2, h2, e2⟩ : ∃ S2, TM.Runs (.run (.inl .s1) S1) (.run (.inl .s2) S2) 1 ∧ S2 = pushAll [] S1 :=
    ⟨_, step_empty (M := TM) (q := .inl .s1) (k := .inp) rfl (by rw [e1]; simp) rfl, rfl⟩
  obtain ⟨S3, h3, e3⟩ : ∃ S3, TM.Runs (.run (.inl .s2) S2) (.run (.inl .s2) S3) s.length ∧ S3 =
      Function.update (Function.update (Function.update S2 .P []) .inp
        ((bs s).reverse.reverse.flatMap (fun y => [y]) ++ S2 .inp)) .B
        ((bs s).reverse.reverse.flatMap (fun _ => [Sym.t]) ++ S2 .B) :=
    ⟨_, (loop2 (M := TM) (q := .inl .s2) (k := .P) (k2 := .inp) (k3 := .B) rfl (by decide) (by decide)
      (by decide) (fun y => [y]) (fun _ => [Sym.t]) (bs s).reverse (fun _ _ => rfl) S2 []
      (by rw [e2, e1]; simp [hS0, flatMap_single])).cast (by simp), rfl⟩
  obtain ⟨S4, h4, e4⟩ : ∃ S4, TM.Runs (.run (.inl .s2) S3) (.run (.inl .s3) S4) 1 ∧ S4 = pushAll [] S3 :=
    ⟨_, step_empty (M := TM) (q := .inl .s2) (k := .P) rfl (by rw [e3]; simp) rfl, rfl⟩
  have hrep : ∀ l : List Sym, l.flatMap (fun _ => [Sym.t]) = rep l.length := by
    intro l; induction l with
    | nil => rfl
    | cons x l ih => simp [ih, List.replicate_succ]
  obtain ⟨S5, h5, f1, f2⟩ := sq_loop s.length s.length S4
    (by rw [e4, e3, e2, e1]; simp [hrep, hS0]) (by rw [e4, e3, e2, e1]; simp [hrep, hS0])
    (by rw [e4, e3, e2, e1]; simp [hS0])
  refine ⟨S5, ((h1.trans h2).trans ((h3.trans h4).trans h5)).cast (by ring), ?_, ?_, ?_⟩
  · rw [f2 .inp (by simp), e4, e3]; simp [flatMap_single, e2, e1]
  · rw [f1, e4, e3, e2, e1]; simp [hS0]
  · intro k hk
    have hk1 : k ∉ [Stk.inp, .P, .A, .B, .B2, .clk] := nmem_of hk (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk1
    rw [f2 k (by simp [hk1.2.2.1, hk1.2.2.2.1, hk1.2.2.2.2.1, hk1.2.2.2.2.2]), e4, e3, e2, e1]
    simp [hS0, Function.update_apply, hk1.1, hk1.2.1, hk1.2.2.1, hk1.2.2.2.1]

/-- Decoding of the output stack. -/
def dec : Sym → Option Bool
  | .b x => some x
  | _ => none

theorem dec_map : ∀ l : List Sym, (∀ y ∈ l, ∃ x, y = Sym.b x) → (l.filterMap dec).map Sym.b = l
  | [], _ => rfl
  | y :: l, h => by
    obtain ⟨x, rfl⟩ := h y (by simp)
    simp [dec, dec_map l (fun z hz => h z (by simp [hz]))]

theorem filterMap_dec (w : List Bool) : (bs w).filterMap dec = w := by
  induction w with
  | nil => rfl
  | cons x w ih => simp [dec, ih]

/-- The translation. -/
def g (s : List Bool) : List Bool := ((TM.haltAt (init s)) .out).filterMap dec

theorem TM_halts (s : List Bool) : ∃ t ≤ (2 * cc + 5) * (s.length + 1) ^ 2, ∃ S,
    TM.Runs (init s) (.done S) t := by
  obtain ⟨S1, h1, a1, a2, a3⟩ := setup_run s
  obtain ⟨t2, ht2, S2, h2⟩ := clock_total sr sd R_rd R_pu (cc * s.length * s.length) (.dA) S1
    (by rw [a2]; simp)
  refine ⟨_, ?_, S2, h1.trans h2⟩
  set L := s.length
  have e0 : cc * L * L = 256 * (L * L) := by simp [cc]; ring
  have e1 : (2 * cc + 5) * (L + 1) ^ 2 = 517 * (L * L) + 1034 * L + 517 := by simp [cc]; ring
  have e2 : L * (2 * L + 3) = 2 * (L * L) + 3 * L := by ring
  rw [e0] at ht2
  rw [e1, e2]
  omega

theorem TM_computes : TM.Computes (.inl .s1) Sym.b .inp .out g (2 * cc + 5) 2 := by
  intro s
  obtain ⟨t, ht, S, h⟩ := TM_halts s
  refine ⟨t, ht, S, h, ?_⟩
  have hS : TM.haltAt (init s) = S := haltAt_eq h
  have hr := Runs.out_range (M := TM) .out Sym.b TM_out (q := .inl .s1)
    (S := Function.update (fun _ => []) .inp (s.map Sym.b)) (by simp) h
  rw [g, hS, dec_map _ hr]

theorem TM_valid (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ) :
    g (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)) = outB n q k m p a2 B d0 := by
  set s := bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)
  obtain ⟨S1, h1, a1, a2', a3⟩ := setup_run s
  obtain ⟨tR, htR, S2, h2, b1⟩ := R_run n q k m p a2 B d0 S1 a1 a3
  have hle : tR ≤ cc * s.length * s.length := by
    have := htR; rw [sq] at this; rw [Nat.mul_assoc]; exact this
  have hclk : S1 .clk = rep tR ++ rep (cc * s.length * s.length - tR) := by
    rw [a2']; simp only [rep]; rw [← List.replicate_add, Nat.add_sub_cancel' hle]
  have hl := clock_lift sr sd R_rd R_pu tR .dA S1 (.done S2) (rep tR) (rep (cc * s.length * s.length - tR))
    h2 (by simp)
  rw [← hclk, Function.update_eq_self] at hl
  have h := h1.trans hl
  have hS : TM.haltAt (init s) = Function.update S2 .clk (rep (cc * s.length * s.length - tR)) :=
    haltAt_eq h
  rw [g, hS, Function.update_of_ne (by decide), b1, filterMap_dec]

end InpB

open InpB in
theorem inputXdB' : ∃ (K Q Δ : Type) (_ : Fintype K) (_ : DecidableEq K) (_ : Fintype Q) (_ : Fintype Δ)
    (_ : DecidableEq Δ) (T : Spec K Q Δ) (q₀ : Q) (emb : Bool → Δ) (_ : Function.Injective emb) (k₀ k₁ : K)
    (g : List Bool → List Bool) (a d : ℕ), T.Computes q₀ emb k₀ k₁ g a d ∧
      ∀ (n q k m p : ℕ) (a2 : ℚ) (B : Matrix (Fin n) (Fin n) ℚ) (d0 : ℚ),
        g (bEnc (ReaderLat4B.encGap [n, k, m, p, q] [a2, d0] B)) =
          QL.bitsOf (((n, q, k, m, p, a2) : ℕ × ℕ × ℕ × ℕ × ℕ × ℚ), (B : QL.RatMatrix n n), d0) := by
  refine ⟨Stk, SuSt ⊕ (St × Bool), InpB.Sym, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, TM, .inl .s1, InpB.Sym.b, fun x y h => by cases h; rfl, .inp, .out, g, 2 * cc + 5, 2,
    TM_computes, ?_⟩
  intro n q k m p a2 B d0
  rw [TM_valid, bitsOf_eqB]

#print axioms inputXdB'

end Machine4
