import Closure.TransA
import Closure.StackMachines2

/-!
# O105: reader B's translators `TransB` and `OutB`, proved

* `OutB` (frozen graph code → reader B's): `nameBits n ++ M ↦ 1^{size n} 0 (bits n) ++ M`.
  A finite-state transducer parses the frozen header and marks each header bit as one tick plus
  one payload bit; `unaryHeader` writes the ticks in unary in front.
* `TransB` (reader B's formula code → frozen): reader B writes each variable as
  `1^k 0 b₁…b_k` and the sign after it; the frozen code wants the sign first, a binary literal
  count (3) before every clause and a binary clause count in front. Pipeline:
  `chFun ∘ reverse ∘ runT δR finR ∘ reverse ∘ runC δL finL`:
  `δL` (one-counter transducer, left to right) parses the unary lengths and writes each literal as
  its data bits followed by its sign; `δR` (finite-state, right to left) moves the sign in front
  and adds the clause headers and one tick per clause; `countHeader` writes the clause count.

Results: `outB_proved : OutB`, `transB_proved : TransB`, hence
`closure_B_reading_main_closed`: reader B's main reading follows from the frozen theorem with no
named bridge left.
-/

open OAI.LargeIndependentSets StackMachine StackMachines IndepSetsClosure TM2Compose TransAProof

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TransBProof

/-! ## OutB -/

/-- Phases: 0 = header, expect `true` (bit follows) or `false` (end); 1 = header bit; 2 = body. -/
def δO : Fin 3 → Bool → Fin 3 × List Bool
  | 0, true => (1, [])
  | 0, false => (2, [])
  | 1, b => (0, [true, true, false, b])
  | 2, b => (2, [false, b])

def finO : Fin 3 → List Bool := fun _ => []

theorem bound_δO : ∀ q b, (δO q b).2.length ≤ 4 := by decide
theorem bound_finO : ∀ q, (finO q).length ≤ 4 := by decide

theorem runO_body : ∀ M : List Bool, runT δO finO 2 M = P M
  | [] => rfl
  | b :: M => by simp [runT, δO, runO_body M, P]

theorem runO_hdr : ∀ (bs M : List Bool),
    runT δO finO 0 (frame bs ++ M) = (bs.flatMap fun b => [true, true, false, b]) ++ P M
  | [], M => by simp [frame, runT, δO, runO_body]
  | b :: bs, M => by simp [frame, runT, δO, runO_hdr bs M]

theorem ticks_hdr (bs r : List Bool) :
    ticks ((bs.flatMap fun b => [true, true, false, b]) ++ r) = bs.length + ticks r := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [ticks, ih]; omega

theorem payload_hdr (bs r : List Bool) :
    payload ((bs.flatMap fun b => [true, true, false, b]) ++ r) = bs ++ payload r := by
  induction bs with
  | nil => simp
  | cons b bs ih => simp [payload, ih]

theorem ticks_P0 (x : List Bool) : ticks (P x) = 0 := by simpa using ticks_P x []
theorem payload_P0 (x : List Bool) : payload (P x) = x := by simpa using payload_P x []

def matrix (G : Graph) : List Bool :=
  (List.finRange G.vertices).flatMap fun u => (List.finRange G.vertices).map (G.adj u)

theorem encode_toNB (G : Graph) : (toNB G).encode = ReaderB.encNat G.vertices ++ matrix G := by
  simp only [ReaderB.NGraph.encode, toNB, matrix, List.ofFn_eq_map, List.flatten, List.flatMap]

theorem outB_word (G : Graph) : (uFun ∘ runT δO finO 0) (graphBits G) = (toNB G).encode := by
  simp only [Function.comp, graphBits, nameBits, runO_hdr, uFun, ticks_hdr, ticks_P0,
    payload_hdr, payload_P0, encode_toNB, ReaderB.encNat]
  rw [Nat.add_zero, ← Nat.size_eq_bits_len]
  simp [matrix]

/-- **`OutB` is proved.** -/
theorem outB_proved : OutB :=
  ⟨TM2Transducer.ofWord (Poly'.compPoly (transducer δO finO 0 4 bound_δO bound_finO) unaryHeader)
    outB_word⟩

/-! ## TransB, left pass: a one-counter transducer -/

inductive LQ | cl | ones (i : Fin 3) | bits (i : Fin 3) | done
  deriving DecidableEq, Fintype

def nextL (i : Fin 3) : LQ := if i = 2 then .cl else .ones (i + 1)

def δL : LQ → Bool → Bool → LQ × List Bool × Op
  | .cl, true, _ => (.ones 0, [], .keep)
  | .cl, false, _ => (.done, [], .keep)
  | .ones i, true, _ => (.ones i, [], .inc)
  | .ones i, false, _ => (.bits i, [], .keep)
  | .bits i, b, false => (.bits i, [false, b], .dec)
  | .bits i, b, true => (nextL i, [true, b], .keep)
  | .done, _, _ => (.done, [], .keep)

def finL : LQ → List Bool := fun _ => []

theorem bound_δL : ∀ q b z, (δL q b z).2.1.length ≤ 2 := by decide
theorem bound_finL : ∀ q, (finL q).length ≤ 2 := by decide

def runLNF : LQ → ℕ → List Bool → List Bool
  | _, _, [] => []
  | q, n, b :: bs => (δL q b (n == 0)).2.1 ++ runLNF (δL q b (n == 0)).1 ((δL q b (n == 0)).2.2.apply n) bs

def afterL : LQ → ℕ → List Bool → LQ × ℕ
  | q, n, [] => (q, n)
  | q, n, b :: bs => afterL (δL q b (n == 0)).1 ((δL q b (n == 0)).2.2.apply n) bs

theorem runC_eq : ∀ (q : LQ) (n : ℕ) (w : List Bool),
    runC δL finL q n w = runLNF q n w ++ finL (afterL q n w).1
  | q, n, [] => by simp [runC, runLNF, afterL]
  | q, n, b :: bs => by simp [runC, runLNF, afterL, runC_eq _ _ bs]

theorem runLNF_append : ∀ (q : LQ) (n : ℕ) (a b : List Bool),
    runLNF q n (a ++ b) = runLNF q n a ++ runLNF (afterL q n a).1 (afterL q n a).2 b
  | q, n, [], b => rfl
  | q, n, x :: a, b => by simp [runLNF, afterL, runLNF_append _ _ a b]

theorem afterL_append : ∀ (q : LQ) (n : ℕ) (a b : List Bool),
    afterL q n (a ++ b) = afterL (afterL q n a).1 (afterL q n a).2 b
  | q, n, [], b => rfl
  | q, n, x :: a, b => by simp [afterL, afterL_append _ _ a b]

theorem ones_run (i : Fin 3) : ∀ (k n : ℕ),
    runLNF (.ones i) n (List.replicate k true) = [] ∧
      afterL (.ones i) n (List.replicate k true) = (.ones i, n + k)
  | 0, n => by simp [runLNF, afterL]
  | k + 1, n => by
    obtain ⟨h1, h2⟩ := ones_run i k (n + 1)
    simp only [List.replicate_succ, runLNF, afterL, δL, Op.apply, h1, h2]
    simp; omega

theorem bits_run (i : Fin 3) : ∀ ds : List Bool,
    runLNF (.bits i) ds.length ds = P ds ∧ afterL (.bits i) ds.length ds = (.bits i, 0)
  | [] => by simp [runLNF, afterL, P]
  | d :: ds => by
    obtain ⟨h1, h2⟩ := bits_run i ds
    simp only [List.length_cons, runLNF, afterL, δL, Op.apply, Nat.add_one_ne_zero,
      beq_iff_eq, decide_false, Nat.add_sub_cancel, h1, h2]
    simp [P]
    exact ⟨h1, h2⟩

/-- A literal after the left pass: its data bits, then `true, neg`. -/
def litOut (l : ReaderB.Lit) : List Bool := P (Nat.bits l.var) ++ [true, l.neg]

theorem lit_runL (i : Fin 3) (l : ReaderB.Lit) :
    runLNF (.ones i) 0 (ReaderB.encLit l) = litOut l ∧
      afterL (.ones i) 0 (ReaderB.encLit l) = (nextL i, 0) := by
  have e : ReaderB.encLit l = List.replicate (Nat.size l.var) true ++ [false] ++
      Nat.bits l.var ++ [l.neg] := by simp [ReaderB.encLit, ReaderB.encNat]
  obtain ⟨o1, o2⟩ := ones_run i (Nat.size l.var) 0
  obtain ⟨b1, b2⟩ := bits_run i (Nat.bits l.var)
  rw [← Nat.size_eq_bits_len] at o1 o2 e
  have s1 : runLNF (.ones i) (Nat.bits l.var).length [false] = [] ∧
      afterL (.ones i) (Nat.bits l.var).length [false] = (.bits i, (Nat.bits l.var).length) := by
    simp [runLNF, afterL, δL, Op.apply]
  have hA : afterL (.ones i) 0 (List.replicate (Nat.bits l.var).length true ++ [false] ++
      Nat.bits l.var) = (.bits i, 0) := by
    rw [afterL_append, afterL_append, o2, Nat.zero_add, s1.2, b2]
  have hR : runLNF (.ones i) 0 (List.replicate (Nat.bits l.var).length true ++ [false] ++
      Nat.bits l.var) = P (Nat.bits l.var) := by
    rw [runLNF_append, runLNF_append, afterL_append, o1, o2, Nat.zero_add, s1.1, s1.2, b1]
    simp
  rw [e, runLNF_append _ _ (List.replicate _ true ++ [false] ++ Nat.bits l.var) [l.neg],
    afterL_append _ _ (List.replicate _ true ++ [false] ++ Nat.bits l.var) [l.neg], hA, hR]
  refine ⟨?_, ?_⟩ <;> simp [runLNF, afterL, δL, Op.apply, litOut]

def clauseOut (c : ReaderB.Lit × ReaderB.Lit × ReaderB.Lit) : List Bool :=
  litOut c.1 ++ litOut c.2.1 ++ litOut c.2.2

theorem clause_runL (c : ReaderB.Lit × ReaderB.Lit × ReaderB.Lit) :
    runLNF .cl 0 (true :: (ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++ ReaderB.encLit c.2.2)) =
        clauseOut c ∧
      afterL .cl 0 (true :: (ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++ ReaderB.encLit c.2.2)) =
        (.cl, 0) := by
  obtain ⟨a1, a2⟩ := lit_runL 0 c.1
  obtain ⟨b1, b2⟩ := lit_runL 1 c.2.1
  obtain ⟨c1, c2⟩ := lit_runL 2 c.2.2
  have e : true :: (ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++ ReaderB.encLit c.2.2) =
      [true] ++ ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++ ReaderB.encLit c.2.2 := by simp
  rw [e]
  simp only [runLNF_append, afterL_append]
  have s : runLNF .cl 0 [true] = [] ∧ afterL .cl 0 [true] = (.ones 0, 0) := by
    simp [runLNF, afterL, δL, Op.apply]
  simp only [s.1, s.2, a1, a2]
  simp only [nextL, show (0 : Fin 3) ≠ 2 by decide, ite_false, show (0 : Fin 3) + 1 = 1 from rfl,
    b1, b2, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) + 1 = 2 from rfl, c1, c2, ite_true]
  simp [clauseOut]

theorem formula_runL (φ : ReaderB.Formula) :
    runC δL finL .cl 0 (ReaderB.encodeFormula φ) = φ.flatMap clauseOut := by
    rw [runC_eq]
    have key : ∀ ψ : ReaderB.Formula,
        runLNF .cl 0 (ψ.flatMap fun c => true :: (ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++
          ReaderB.encLit c.2.2)) = ψ.flatMap clauseOut ∧
        afterL .cl 0 (ψ.flatMap fun c => true :: (ReaderB.encLit c.1 ++ ReaderB.encLit c.2.1 ++
          ReaderB.encLit c.2.2)) = (.cl, 0) := by
      intro ψ
      induction ψ with
      | nil => simp [runLNF, afterL]
      | cons c ψ ih =>
        obtain ⟨h1, h2⟩ := clause_runL c
        rw [List.flatMap_cons, runLNF_append, afterL_append, h1, h2, ih.1, ih.2]
        simp
    rw [ReaderB.encodeFormula, runLNF_append, afterL_append, (key φ).1, (key φ).2]
    simp [runLNF, afterL, δL, finL]

/-! ## TransB, right pass: a finite-state transducer on the reversed left output -/

/-- State: pending first bit of a pair, held sign bit (frozen `positive`), literal count. -/
abbrev St := Option Bool × Option Bool × Fin 4

def closeB (c : Fin 4) : List Bool := if c = 3 then hdrR 3 ++ [true, true] else []
def nextC (c : Fin 4) : Fin 4 := if c = 3 then 1 else c + 1

def δR : St → Bool → St × List Bool
  | (none, h, c), b => ((some b, h, c), [])
  | (some x, h, c), true => ((none, some (!x), nextC c), pairOut h ++ closeB c ++ [false, false])
  | (some x, h, c), false => ((none, h, c), F x)

def finR : St → List Bool
  | (_, h, c) => pairOut h ++ closeB c

def qR : St := (none, none, 0)

theorem bound_δR : ∀ q b, (δR q b).2.length ≤ 16 := by decide
theorem bound_finR : ∀ q, (finR q).length ≤ 16 := by decide

def runNF : St → List Bool → List Bool
  | _, [] => []
  | q, b :: bs => (δR q b).2 ++ runNF (δR q b).1 bs

def after : St → List Bool → St
  | q, [] => q
  | q, b :: bs => after (δR q b).1 bs

theorem runT_eq : ∀ (q : St) (w : List Bool), runT δR finR q w = runNF q w ++ finR (after q w)
  | q, [] => by simp [runT, runNF, after]
  | q, b :: bs => by simp [runT, runNF, after, runT_eq _ bs]

theorem runNF_append : ∀ (q : St) (a b : List Bool),
    runNF q (a ++ b) = runNF q a ++ runNF (after q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [runNF, after, runNF_append _ a b]

theorem after_append : ∀ (q : St) (a b : List Bool), after q (a ++ b) = after (after q a) b
  | q, [], b => rfl
  | q, x :: a, b => by simp [after, after_append _ a b]

theorem data_run (h : Option Bool) (c : Fin 4) : ∀ ds : List Bool,
    runNF (none, h, c) (R ds) = ds.flatMap F ∧ after (none, h, c) (R ds) = (none, h, c)
  | [] => by simp [R, runNF, after]
  | d :: ds => by
    obtain ⟨h1, h2⟩ := data_run h c ds
    simp only [R, List.flatMap_cons] at h1 h2 ⊢
    simp [runNF, after, δR, h1, h2]

/-- The frozen literal of a reader-B literal. -/
def fb (l : ReaderB.Lit) : Literal := ⟨l.var, !l.neg⟩

theorem litOut_reverse (l : ReaderB.Lit) :
    (litOut l).reverse = [l.neg, true] ++ R (Nat.bits l.var).reverse := by
  simp [litOut, P_reverse]

theorem lit_runR (l : ReaderB.Lit) (h : Option Bool) (c : Fin 4) :
    runNF (none, h, c) (litOut l).reverse =
        pairOut h ++ closeB c ++ [false, false] ++ (Nat.bits l.var).reverse.flatMap F ∧
      after (none, h, c) (litOut l).reverse = (none, some (!l.neg), nextC c) := by
  obtain ⟨d1, d2⟩ := data_run (some (!l.neg)) (nextC c) (Nat.bits l.var).reverse
  rw [litOut_reverse, runNF_append, after_append]
  have s : runNF (none, h, c) [l.neg, true] = pairOut h ++ closeB c ++ [false, false] ∧
      after (none, h, c) [l.neg, true] = (none, some (!l.neg), nextC c) := by
    simp [runNF, after, δR]
  rw [s.1, s.2, d1, d2]
  simp

theorem litBits_R (l : ReaderB.Lit) :
    R (literalBits (fb l)).reverse =
      [false, false] ++ (Nat.bits l.var).reverse.flatMap F ++ pairOut (some (!l.neg)) := by
  simp only [literalBits, fb, nameBits, List.reverse_cons, frame_reverse]
  simp [R, F, pairOut, List.flatMap_assoc]
  all_goals rfl

/-- Expected right-pass output per clause. -/
def EB (c : ReaderB.Lit × ReaderB.Lit × ReaderB.Lit) : List Bool :=
  R (clauseBits [fb c.1, fb c.2.1, fb c.2.2]).reverse ++ [true, true]

theorem hdr3 : R (nameBits 3).reverse = hdrR 3 := (hdrR_eq 3 (by norm_num)).symm

theorem clause_runR (cl : ReaderB.Lit × ReaderB.Lit × ReaderB.Lit) (h : Option Bool) (c : Fin 4)
    (hc : c = 0 ∨ c = 3) :
    runNF (none, h, c) (clauseOut cl).reverse ++ finR (after (none, h, c) (clauseOut cl).reverse) =
        finR (none, h, c) ++ EB cl ∧
      after (none, h, c) (clauseOut cl).reverse = (none, some (!cl.1.neg), 3) := by
  obtain ⟨l1, l2, l3⟩ := cl
  have e : (clauseOut (l1, l2, l3)).reverse =
      (litOut l3).reverse ++ (litOut l2).reverse ++ (litOut l1).reverse := by
    simp [clauseOut, List.reverse_append]
  rw [e]
  obtain ⟨a1, a2⟩ := lit_runR l3 h c
  obtain ⟨b1, b2⟩ := lit_runR l2 (some (!l3.neg)) (nextC c)
  obtain ⟨c1, c2⟩ := lit_runR l1 (some (!l2.neg)) (nextC (nextC c))
  simp only [runNF_append, after_append, a1, a2, b1, b2, c1, c2]
  have hn : nextC (nextC (nextC c)) = 3 ∧ closeB (nextC c) = [] ∧ closeB (nextC (nextC c)) = [] := by
    rcases hc with rfl | rfl <;> decide
  rw [hn.1, hn.2.1, hn.2.2]
  refine ⟨?_, rfl⟩
  simp only [EB, clauseBits, List.reverse_append, R_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.reverse_reverse, litBits_R, hdr3, finR, closeB, ite_true]
  simp
  all_goals exact hdr3.symm

theorem formula_runR : ∀ (ψ : List (ReaderB.Lit × ReaderB.Lit × ReaderB.Lit)) (h : Option Bool)
    (c : Fin 4), (c = 0 ∨ c = 3) →
    runNF (none, h, c) (ψ.flatMap fun cl => (clauseOut cl).reverse) ++
        finR (after (none, h, c) (ψ.flatMap fun cl => (clauseOut cl).reverse)) =
      finR (none, h, c) ++ ψ.flatMap EB
  | [], h, c, _ => by simp [runNF, after]
  | cl :: ψ, h, c, hc => by
    obtain ⟨e1, e2⟩ := clause_runR cl h c hc
    have ih := formula_runR ψ (some (!cl.1.neg)) 3 (Or.inr rfl)
    rw [List.flatMap_cons, runNF_append, after_append, e2, List.append_assoc, ih,
      ← List.append_assoc, ← e2, e1]
    simp

theorem EB_reverse (cl : ReaderB.Lit × ReaderB.Lit × ReaderB.Lit) :
    (EB cl).reverse = [true, true] ++ P (clauseBits [fb cl.1, fb cl.2.1, fb cl.2.2]) := by
  simp only [EB, List.reverse_append, ← P_reverse, List.reverse_reverse]
  rfl

theorem ch_clausesB : ∀ φ : ReaderB.Formula,
    ticks (φ.flatMap fun cl => (EB cl).reverse) = φ.length ∧
      payload (φ.flatMap fun cl => (EB cl).reverse) =
        φ.flatMap fun cl => clauseBits [fb cl.1, fb cl.2.1, fb cl.2.2]
  | [] => by simp [ticks, payload]
  | cl :: φ => by
    obtain ⟨h1, h2⟩ := ch_clausesB φ
    rw [List.flatMap_cons, EB_reverse, List.append_assoc, ticks_tick, ticks_P, payload_tick,
      payload_P, h1, h2]
    simp

/-- The word-level translator. -/
def TB : List Bool → List Bool :=
  chFun ∘ List.reverse ∘ runT δR finR qR ∘ List.reverse ∘ runC δL finL .cl 0

theorem TB_spec (φ : ReaderB.Formula) : TB (ReaderB.encodeFormula φ) = formulaBits (toFB φ) := by
  have hrev1 : (φ.flatMap clauseOut).reverse = φ.reverse.flatMap fun cl => (clauseOut cl).reverse := by
    rw [List.reverse_flatMap]; rfl
  have hrun : runT δR finR qR (φ.flatMap clauseOut).reverse = φ.reverse.flatMap EB := by
    rw [hrev1, runT_eq]
    have := formula_runR φ.reverse none 0 (Or.inl rfl)
    rw [show finR (none, none, 0) = [] from rfl, List.nil_append] at this
    exact this
  have hrev : (φ.reverse.flatMap EB).reverse = φ.flatMap fun cl => (EB cl).reverse := by
    rw [List.reverse_flatMap, List.reverse_reverse]; rfl
  obtain ⟨h1, h2⟩ := ch_clausesB φ
  simp only [TB, Function.comp, formula_runL, hrun, hrev, chFun, h1, h2, frameL_eq]
  simp only [formulaBits, toFB, List.length_map, List.flatMap_map]
  rfl

/-- **`TransB` is proved.** -/
theorem transB_proved : TransB :=
  ⟨TM2Transducer.ofWord (Poly'.compPoly (Poly'.compPoly (Poly'.compPoly (Poly'.compPoly
    (counterTransducer δL finL .cl 2 bound_δL bound_finL) StackMachines.reverse)
    (transducer δR finR qR 16 bound_δR bound_finR)) StackMachines.reverse) countHeader) TB_spec⟩

end TransBProof

open TransBProof in
/-- **Reader B's main reading, closed with no named bridge left** (modulo the frozen
`mainTheoremReal`, whose `sorry` the replay replaces with OpenAI's proof). -/
theorem IndepSetsClosure.closure_B_reading_main_closed : type_of% @ReaderB.reading_main :=
  closure_B_reading_main transB_proved outB_proved

#print axioms TransBProof.outB_proved
#print axioms TransBProof.transB_proved
#print axioms IndepSetsClosure.closure_B_reading_main_closed
