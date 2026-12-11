import Closure.GatesB
import PaperDefs.Common.Programs
import QL.Close.Short.FP
import QL.Close.Short.ToPoly
import QL.Data.Basic.Loop
import QL.Data.Basic.List
import QL.Data.Index.List
import QL.Data.Index.Strings
import QL.Data.Number.Nat
import QL.Data.Number.Int
import QL.Data.Number.Rat
import QL.Num.Bits.Basic
import Rev4.Tau
import Rev4.Compose
import QL.Consistency.Turing.Basic

/-!
# A5 paper 3, closure gap G6 for reader B: the entries of every admissible gate set are `Computed`
(run 2026-12-11T1628Z, auditor)

Run 2026-12-11T1028Z proved that every admissible gate set of blind reader B (`ReaderLat3B.GateSet.Admissible`) is a
frozen `QL.GateSet` (`GatesB.toFrozen`) with `basic`, `inverse` and `universal`; the fourth field of the frozen
`Standard`, `computed`, was left open: reader B gives, for each gate and each pair of basis lists, its own
polynomial-time `TM2` machine (input `j` as `j` ones, output reader A/B's `encRat a ++ encRat b`) computing a
`2^(-j)` approximation, while the frozen `Computed` asks for ONE function of `(gate, x, y, 1^j)` that is
`QL.FP`. Here: `GatesBC.computed`.

Route. Per entry `e`: reader B's machine, preceded by a transducer counting the `true`s of the input (so the composed
machine halts in polynomial time on EVERY input string, as `TM2.PolyTimeStr` asks, since it only ever runs reader B's
machine on a string of ones) and followed by a transducer writing Anthropic's prefix code
(`Rev4.TauM.transducer`, composed by `TM2Compose.Poly'.compPoly`), is the `TM2` machine of Anthropic's kernel-checked
`QL.fp_iff_turing`: `FP unary` of reader B's string. Decoders of reader B's self-delimited
binary (each bit doubled, then `false, true`; written after writer D's `Cor83.ParamsDec` for reader A's) read the two
rationals back (`QL.Poly`). The finitely many entries are joined by a case split on `(gate, x.toNat, y.toNat)`
(`Poly.ite'`), each case moved into the frozen family's context by `Poly.le`/`Poly.le_given`.
-/

namespace GatesBC

open ReaderLat3B QL Rev4.TauM

/-! ## 1. Two transducers -/

/-- Counting: one `true` out per `true` in. -/
def cntδ : Unit → Bool → Unit × List Bool := fun _ b => ((), if b then [true] else [])

def cntFin : Unit → List Bool := fun _ => []

theorem runT_cnt : ∀ w : List Bool, runT cntδ cntFin () w = List.replicate (w.count true) true
  | [] => rfl
  | b :: w => by
    cases b <;> simp [runT, cntδ, runT_cnt w, List.replicate_succ]

/-- Anthropic's prefix code of a bit list after a leading `true`: state `false` = nothing read yet. -/
def codeδ : Bool → Bool → Bool × List Bool
  | false, b => (true, true :: true :: bitCode b)
  | true, b => (true, true :: bitCode b)

def codeFin : Bool → List Bool
  | false => [true, false]
  | true => [false]

theorem runT_code_mid : ∀ w : List Bool, runT codeδ codeFin true w = code w
  | [] => rfl
  | b :: w => by simp [runT, codeδ, runT_code_mid w, code]

theorem runT_code (w : List Bool) : runT codeδ codeFin false w = true :: code w := by
  cases w with
  | nil => rfl
  | cons b w => simp [runT, codeδ, runT_code_mid w, code]

/-! ## 2. Changing the declared encodings of a `TM2` computation (the machine is the same) -/

/-- Output encoding into the function. -/
def outFold {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : Turing.TM2ComputableInPolyTime ea eb f) :
    Turing.TM2ComputableInPolyTime ea (id : List Bool → List Bool) (eb ∘ f) :=
  { toTM2ComputableAux := h.toTM2ComputableAux, time := h.time, outputsFun := h.outputsFun }

/-- Output encoding out of the function. -/
def outUnfold {α β : Type} {ea : α → List Bool} {eb : β → List Bool} {f : α → β}
    (h : Turing.TM2ComputableInPolyTime ea (id : List Bool → List Bool) (eb ∘ f)) :
    Turing.TM2ComputableInPolyTime ea eb f :=
  { toTM2ComputableAux := h.toTM2ComputableAux, time := h.time, outputsFun := h.outputsFun }

/-- The counting machine, declared as computing `count true` with `ℕ` written in unary. -/
noncomputable def cntTM :
    Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (fun k : ℕ => List.replicate k true)
      (fun w : List Bool => w.count true) :=
  outUnfold (eb := fun k : ℕ => List.replicate k true) (f := fun w : List Bool => w.count true)
    (by
      have e : runT cntδ cntFin () = (fun k : ℕ => List.replicate k true) ∘ (fun w : List Bool => w.count true) :=
        funext runT_cnt
      exact e ▸ transducer cntδ cntFin () 1 (fun q b => by cases b <;> simp [cntδ]) (fun q => by simp [cntFin]))

theorem codeTM : Nonempty (Turing.TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool)
    (fun w : List Bool => true :: code w)) := by
  have e : runT codeδ codeFin false = fun w : List Bool => true :: code w := funext runT_code
  exact ⟨e ▸ transducer codeδ codeFin false 5 (fun q b => by cases q <;> cases b <;> simp [codeδ, bitCode])
    (fun q => by cases q <;> simp [codeFin])⟩

/-! ## 3. One entry: reader B's machine gives `FP unary` of its approximations -/

/-- Reader B's string of a pair of rationals. -/
def encPair (r : ℚ × ℚ) : List Bool := encRat r.1 ++ encRat r.2

theorem count_unary (n : ℕ) : (QL.bitsOf (QL.unary n)).count true = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : QL.bitsOf (QL.unary (n + 1)) = true :: false :: QL.bitsOf (QL.unary n) := by
      simp [QL.unary, List.replicate_succ, QL.bitsOf, QL.enc, QL.BinaryTree.list, QL.BinaryTree.prefixCode]
    rw [h, List.count_cons, List.count_cons, ih]; simp

theorem fp_entry (ap : ℕ → ℚ × ℚ)
    (hm : Nonempty (Turing.TM2ComputableInPolyTime (fun j : ℕ => List.replicate j true) encPair ap)) :
    QL.FP QL.unary fun j => encPair (ap j) := by
  obtain ⟨B⟩ := hm
  obtain ⟨T⟩ := codeTM
  have A := TM2Compose.Poly'.compPoly cntTM B
  have AB := outFold A
  have G := TM2Compose.Poly'.compPoly AB T
  refine QL.fp_iff_turing.2 ⟨_, ⟨G⟩, fun j => ?_⟩
  show true :: QL.bitsOf (encPair (ap j)) <+: true :: code (encPair (ap ((QL.bitsOf (QL.unary j)).count true)))
  rw [count_unary, show QL.bitsOf (encPair (ap j)) = code (encPair (ap j)) from prefixCode_enc_list _]

/-! ## 4. Reading the two rationals back (reader B's encoding: each bit doubled, then `false, true`) -/

/-- Reader B's self-delimited bits. -/
def encB (l : List Bool) : List Bool := l.flatMap (fun b => [b, b]) ++ [false, true]

/-- One step of the reader of `encB`: state = (bits read, reversed; what is left; finished). A pair of equal bits is a
bit, a pair of different bits ends the prefix. -/
def stepB (x : List Bool × List Bool × Bool) : List Bool × List Bool × Bool :=
  bif x.2.2 then x else
  bif xor (x.2.1.headD false) (x.2.1.tail.headD false) then (x.1, x.2.1.drop 2, true)
  else (x.2.1.headD false :: x.1, x.2.1.drop 2, false)

theorem stepB_run (l rest acc : List Bool) :
    stepB^[l.length + 1] (acc, encB l ++ rest, false) = (l.reverse ++ acc, rest, true) := by
  induction l generalizing acc with
  | nil => simp [encB, stepB]
  | cons b l ih =>
    rw [Function.iterate_succ_apply]
    have : stepB (acc, encB (b :: l) ++ rest, false) = (b :: acc, encB l ++ rest, false) := by
      simp [stepB, encB]
    rw [this, List.length_cons, ih]
    simp

theorem stepB_done (a r : List Bool) : stepB (a, r, true) = (a, r, true) := rfl

/-- The reader, run for as many steps as the string is long. -/
def rdB (s : List Bool) : List Bool × List Bool × Bool := stepB^[s.length] ([], s, false)

theorem rdB_encB (l rest : List Bool) : rdB (encB l ++ rest) = (l.reverse, rest, true) := by
  have hlen : (encB l ++ rest).length = ((encB l ++ rest).length - (l.length + 1)) + (l.length + 1) := by
    simp [encB]
    omega
  unfold rdB
  rw [hlen, Function.iterate_add_apply, stepB_run, List.append_nil]
  exact Function.iterate_fixed (stepB_done _ _) _

section
variable {Γ : Ctx}

theorem poly_stepB : Poly (Γ.ext (fun _ => List Bool × List Bool × Bool) fun _ _ => True) fun p => stepB p.2.1 := by
  unfold stepB
  poly

theorem poly_rdB {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => rdB (s i) := by
  refine Poly.iterate_add (f := fun _ => stepB) hs.un_length
    ((QL.Poly.const ([] : List Bool)).mk (hs.mk (QL.Poly.const (false : Bool)))) poly_stepB (PBd.const 4)
    fun _ x => ?_
  obtain ⟨a, r, d⟩ := x
  cases d
  · cases h : xor (r.headD false) (r.tail.headD false)
    · simp only [stepB, h, Bool.cond_false, leafCount_pair, leafCount_cons]
      have := leafCount_le_of_sublist (List.drop_sublist 2 r)
      have := leafCount_bool_le (r.headD false)
      omega
    · simp only [stepB, h, Bool.cond_false, Bool.cond_true, leafCount_pair]
      have := leafCount_le_of_sublist (List.drop_sublist 2 r)
      have := leafCount_bool_le true
      omega
  · simp [stepB]

end

/-- The number of `encB` bits at the front. -/
def decNatB (s : List Bool) : ℕ := natOfBits (rdB s).1.reverse

/-- The rational number `encRat` wrote at the front: sign bit, `encB` of `|num|`, `encB` of `den`. -/
def decRatB (s : List Bool) : ℚ :=
  mkRat (bif s.headD false then -((natOfBits (rdB s.tail).1.reverse : ℕ) : ℤ)
      else ((natOfBits (rdB s.tail).1.reverse : ℕ) : ℤ))
    (decNatB (rdB s.tail).2.1)

/-- The string after the first `encRat`. -/
def skipRatB (s : List Bool) : List Bool := (rdB (rdB s.tail).2.1).2.1

theorem decNatB_append (a : ℕ) (rest : List Bool) : decNatB (encNat a ++ rest) = a := by
  unfold decNatB
  rw [show encNat a = encB (Nat.bits a) from rfl, rdB_encB, List.reverse_reverse, natOfBits_bits]

theorem decRatB_append (r : ℚ) (rest : List Bool) : decRatB (encRat r ++ rest) = r := by
  have h := rdB_encB (Nat.bits r.num.natAbs) (encNat r.den ++ rest)
  have hnum : (bif decide (r.num < 0) then -((r.num.natAbs : ℕ) : ℤ) else ((r.num.natAbs : ℕ) : ℤ)) = r.num := by
    by_cases hr : r.num < 0
    · simp [hr, abs_of_neg hr]
    · simp [hr, abs_of_nonneg (not_lt.1 hr)]
  unfold decRatB
  rw [show encRat r ++ rest = decide (r.num < 0) :: (encB (Nat.bits r.num.natAbs) ++ (encNat r.den ++ rest)) by
    simp [encRat, encInt, encB, encNat]]
  rw [List.headD_cons, List.tail_cons, h]
  dsimp only
  rw [List.reverse_reverse, natOfBits_bits, decNatB_append, hnum]
  exact Rat.mkRat_self r

theorem skipRatB_append (r : ℚ) (rest : List Bool) : skipRatB (encRat r ++ rest) = rest := by
  have h := rdB_encB (Nat.bits r.num.natAbs) (encNat r.den ++ rest)
  have h2 := rdB_encB (Nat.bits r.den) rest
  unfold skipRatB
  rw [show encRat r ++ rest = decide (r.num < 0) :: (encB (Nat.bits r.num.natAbs) ++ (encNat r.den ++ rest)) by
    simp [encRat, encInt, encB, encNat]]
  rw [List.tail_cons, h]
  dsimp only
  rw [show encNat r.den = encB (Nat.bits r.den) from rfl, h2]

theorem poly_decRatB {Γ : Ctx} {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => decRatB (s i) := by
  have hr := poly_rdB hs.list_tail
  have hl : Poly Γ fun i => (rdB (s i).tail).1.reverse := hr.fst.list_reverse
  have hn : Poly Γ fun i => ((natOfBits (rdB (s i).tail).1.reverse : ℕ) : ℤ) := hl.nat_ofBits.int_natCast
  exact ((hs.list_headD (QL.Poly.const false)).cond_bool hn.int_neg.weakenSub hn.weakenSub).rat_mkRat
    ((poly_rdB hr.snd.fst).fst.list_reverse.nat_ofBits)

theorem poly_skipRatB {Γ : Ctx} {s : Γ.ι → List Bool} (hs : Poly Γ s) : Poly Γ fun i => skipRatB (s i) :=
  (poly_rdB (poly_rdB hs.list_tail).snd.fst).snd.fst

theorem poly_entry {ap : ℕ → ℚ × ℚ} (h : QL.FP QL.unary fun j => encPair (ap j)) :
    Poly (.given QL.unary) ap := by
  have hs := h.poly
  refine ((poly_decRatB hs).mk (poly_decRatB (poly_skipRatB hs))).congr fun j => ?_
  show (decRatB (encPair (ap j)), decRatB (skipRatB (encPair (ap j)))) = ap j
  have := decRatB_append (ap j).2 []
  rw [List.append_nil] at this
  simp only [encPair, decRatB_append, skipRatB_append, this]

/-! ## 5. The frozen `Computed` -/

theorem computed (GS : ReaderLat3B.GateSet) (h : GS.Admissible) : (GatesB.toFrozen GS h).Computed := by
  classical
  set 𝒢 := GatesB.toFrozen GS h with h𝒢
  have hc := h.2.2.2.2.2.2.2
  -- the entries
  let E := Σ g : Fin 𝒢.card, BitVec (𝒢.arity g) × BitVec (𝒢.arity g)
  let gOf (e : E) : GS.G := (Fintype.equivFin GS.G).symm e.1
  have hX : ∀ e : E, (List.ofFn (GatesB.bits e.2.1)).length = GS.arity (gOf e) := fun e => List.length_ofFn
  have hY : ∀ e : E, (List.ofFn (GatesB.bits e.2.2)).length = GS.arity (gOf e) := fun e => List.length_ofFn
  choose ap hap hm using fun e : E =>
    hc (gOf e) (List.ofFn (GatesB.bits e.2.2)) (List.ofFn (GatesB.bits e.2.1)) (hY e) (hX e)
  refine ⟨fun p => ap p.1 p.2, ?_, fun g x y j => ?_⟩
  · -- polynomial time
    set X : E × ℕ → Fin 𝒢.card × ℕ × ℕ × List Unit :=
      fun i => (i.1.1, i.1.2.1.toNat, i.1.2.2.toNat, QL.unary i.2) with hXdef
    have hu : Poly (.given X) fun i => QL.unary i.2 := (Poly.given (x := X)).snd.snd.snd
    have hlift : ∀ e : E, Poly (.given X) fun i => ap e i.2 := fun e =>
      (poly_entry (fp_entry (ap e) (hm e))).le (Poly.le_given hu)
    have heq : ∀ e : E, Poly (.given X) fun i => i.1 = e := by
      intro e
      refine (((Poly.given (x := X)).fst.eq (QL.Poly.const e.1)).and' (((Poly.given (x := X)).snd.fst.eq (QL.Poly.const e.2.1.toNat)).and'
        ((Poly.given (x := X)).snd.snd.fst.eq (QL.Poly.const e.2.2.toNat)))).congr_iff fun i => ?_
      obtain ⟨⟨g, x, y⟩, j⟩ := i
      obtain ⟨g', x', y'⟩ := e
      show (g = g' ∧ x.toNat = x'.toNat ∧ y.toNat = y'.toNat) ↔ (⟨g, x, y⟩ : E) = ⟨g', x', y'⟩
      constructor
      · rintro ⟨rfl, h1, h2⟩
        rw [BitVec.eq_of_toNat_eq h1, BitVec.eq_of_toNat_eq h2]
      · intro he
        cases he
        exact ⟨rfl, rfl, rfl⟩
    let F (L : List E) (i : E × ℕ) : ℚ × ℚ := L.foldr (fun e acc => if i.1 = e then ap e i.2 else acc) (0, 0)
    have hF : ∀ L : List E, Poly (.given X) (F L) := by
      intro L
      induction L with
      | nil => exact QL.Poly.const _
      | cons e L ih => exact (heq e).ite' (hlift e) ih
    have hFeq : ∀ (L : List E) (i : E × ℕ), i.1 ∈ L → F L i = ap i.1 i.2 := by
      intro L i hi
      induction L with
      | nil => simp at hi
      | cons e L ih =>
        simp only [F, List.foldr_cons]
        by_cases he : i.1 = e
        · rw [if_pos he, he]
        · rw [if_neg he]
          exact ih ((List.mem_cons.1 hi).resolve_left he)
    exact ((hF (Finset.univ : Finset E).toList).congr fun i =>
      hFeq _ i (Finset.mem_toList.2 (Finset.mem_univ _))).fp
  · -- the error
    have e1 := hap ⟨g, x, y⟩ j
    have hmat : 𝒢.mat g x y = GS.mat ((Fintype.equivFin GS.G).symm g) (List.ofFn (GatesB.bits x))
        (List.ofFn (GatesB.bits y)) := rfl
    have hz : (⟨((ap ⟨g, x, y⟩ j).1 : ℝ), ((ap ⟨g, x, y⟩ j).2 : ℝ)⟩ : ℂ) =
        (((ap ⟨g, x, y⟩ j).1 : ℚ) : ℂ) + (((ap ⟨g, x, y⟩ j).2 : ℚ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp
    have h2 : (2 : ℝ) ^ (-(j : ℝ)) = 2⁻¹ ^ j := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
    show ‖𝒢.mat g x y - ⟨((ap ⟨g, x, y⟩ j).1 : ℝ), ((ap ⟨g, x, y⟩ j).2 : ℝ)⟩‖ ≤ 2⁻¹ ^ j
    rw [hz, hmat, ← h2, ← sub_sub]
    exact e1

/-- **Every admissible gate set of reader B is a frozen `Standard` gate set** (`basic`, `inverse`, `universal`: run
2026-12-11T1028Z's `GatesB`; `computed`: above). -/
theorem standard (GS : ReaderLat3B.GateSet) (h : GS.Admissible) : (GatesB.toFrozen GS h).Standard :=
  ⟨GatesB.basic GS h, GatesB.inverse GS h, GatesB.universal GS h, computed GS h⟩

end GatesBC

#print axioms GatesBC.computed
#print axioms GatesBC.standard
