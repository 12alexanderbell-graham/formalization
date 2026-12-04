import Readings.ugames
import ComparatorChallenges.OptimalMaxCut

/-!
# Closure (writer 1): `OptimalMaxCut` (`OAI.OptimalMaxCut.main`) against readings A, B, C

## Audit of the frozen statement `main` (no weakness found)
* 3SAT language standard: `decodeFormula_encFormula`, `binary3SAT_encFormula`, `not_binary3SAT_of_decode_none`.
* `alphaGW` is the paper's minimum: `gw_isLeast`/`alphaGW_attained` (attained at some `ρ₀ ∈ [-1, 0]`; on
  `[0, 1)` the ratio is at least one, `one_le_gw`), `alphaGW_pos`, `alphaGW_le` (at most eight ninths, from
  `ρ = -1/2`), `alphaGW_lt_one`: the range `alphaGW < α ≤ 1` is nonempty and non-degenerate.
* `maxCut` has no junk value (`maxCut_spec`); any gap reduction has `0 < α` (`gap_alpha_pos`).
* The per-input scale cannot trivialize the gap: `GapReduction.decides` (one fixed rational `β` such that
  any `c` with `α·maxCut ≤ c ≤ maxCut`, e.g. the value of an α-approximate cut, decides binary 3SAT via
  `β·scale ≤ c`). So "an α-approximation decides the frozen language" holds at the level of values.
* `ScaledGraph.bits` is injective (`ScaledGraph.bits_injective`); its size is the adjacency table plus
  binary `n` and `Q` (the paper's explicit output; `Q` has polynomially many bits by the time bound).
* Quantifier order: `yesBound`, `noBound`, map, machine, polynomial fixed per `α` before the input.
* Uncovered paper claims: thm:gap (weighted graphs, `t`, `B(t)`): no frozen statement, and scope document
  102 does not say the Lean omits it: UNDISCLOSED. The sentence "would imply P = NP" is a consequence of the
  frozen reduction only modulo Cook–Levin (not stated in the frozen file; not disclosed either).

## Reading theorems
* `ReaderB.reading_gw_min_exists`: CLOSED (`closure_B_reading_gw_min_exists`).
* α_GW links: `closure_A_alphaGW` (rfl), `closure_C_GWconst`, `closure_B_IsGW_iff` (B's hypothesis
  `IsGW a` forces `a = alphaGW`).
* `ReaderA/B/C.reading_maxcut_main` ("an α-approximation in polynomial time implies P = NP"): implied at the
  level of the claim (frozen reduction + `GapReduction.decides`). OPEN modulo two bridges: (i)
  `BridgeX_cookLevin` (stated below: binary 3SAT in reader X's P gives X's `P = NP`; Cook–Levin plus
  `P ⊆ NP`, absent from Mathlib), (ii) the composition: `w ↦ decide (β·scale ≤ cut value)` is polynomial
  time in X's model (frozen machine, translation of the adjacency table to X's graph encoding, X's
  algorithm, evaluation of the returned cut), plus the routine correspondence of X's `maxCut`/`cutSize`
  with the frozen ones on the translated graph. Not refuted (both are true facts about the models; X's
  P/NP definitions are the standard ones with injective pairings).
* `ReaderA/B/C.reading_maxcut_gap`: no frozen statement (undisclosed, above).
-/

namespace ClosureMaxCut

open OAI OAI.OptimalMaxCut
open OAI.MaxCutGames.BinaryFormula
open OAI.MaxCutGames.BinaryEncoding

/-! ## Audit 1: the frozen 3SAT language is the standard one -/

def encLit (l : Literal) : List Bool := l.positive :: frame l.name.bits

def encClause (cl : Clause) : List Bool := encLit cl[0] ++ encLit cl[1] ++ encLit cl[2]

def encClauses : List Clause → List Bool
  | [] => [false]
  | c :: cs => true :: (encClause c ++ encClauses cs)

def encFormula (φ : Formula) : List Bool := encClauses φ.clauses

theorem parseFrame_frame (bits rest : List Bool) :
    parseFrame (frame bits ++ rest) = some (bits, rest) := by
  induction bits with
  | nil => simp [frame, parseFrame]
  | cons b bits ih => simp [frame, parseFrame, ih]

theorem bitsValue_bits (n : ℕ) : bitsValue n.bits = n := by
  induction n using Nat.binaryRec' with
  | zero => simp [bitsValue]
  | bit b n h ih => rw [Nat.bits_append_bit _ _ h]; simp [bitsValue, ih]

theorem parseName_nameBits (n : ℕ) (rest : List Bool) :
    parseName (nameBits n ++ rest) = some (n, rest) := by
  simp [nameBits, parseName, parseFrame_frame, bitsValue_bits]

theorem parseLiteral_enc (l : Literal) (rest : List Bool) :
    parseLiteral (encLit l ++ rest) = some (l, rest) := by
  have := parseName_nameBits l.name rest
  simp only [nameBits] at this
  simp [encLit, parseLiteral, this]

theorem vec3_eta (cl : Clause) : (#v[cl[0], cl[1], cl[2]] : Clause) = cl := by
  apply Vector.ext
  intro i hi
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

theorem parseClause_enc (cl : Clause) (rest : List Bool) :
    parseClause (encClause cl ++ rest) = some (cl, rest) := by
  simp [encClause, parseClause, List.append_assoc, parseLiteral_enc, vec3_eta]

theorem encClauses_length (cs : List Clause) : cs.length + 1 ≤ (encClauses cs).length := by
  induction cs with
  | nil => simp [encClauses]
  | cons c cs ih => simp [encClauses]; omega

theorem parseClauses_enc (cs : List Clause) (rest : List Bool) (fuel : ℕ) (h : cs.length < fuel) :
    parseClauses fuel (encClauses cs ++ rest) = some (cs, rest) := by
  induction cs generalizing fuel with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp [encClauses, parseClauses]
  | cons c cs ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at h; omega⟩
    simp only [List.length_cons] at h
    simp [encClauses, parseClauses, List.append_assoc, parseClause_enc, ih f (by omega)]

/-- **Audit 1a.** `decodeFormula` inverts `encFormula` on every formula. -/
theorem decodeFormula_encFormula (φ : Formula) : decodeFormula (encFormula φ) = some φ := by
  have h := parseClauses_enc φ.clauses [] ((encClauses φ.clauses).length + 1)
    (by have := encClauses_length φ.clauses; omega)
  simp only [List.append_nil] at h
  unfold decodeFormula encFormula
  rw [h]
  rfl

/-- **Audit 1b.** On encoded formulas the frozen language is satisfiability. -/
theorem binary3SAT_encFormula (φ : Formula) : binary3SAT (encFormula φ) ↔ φ.Satisfiable := by
  simp [binary3SAT, decodeFormula_encFormula]

/-- **Audit 1c.** Garbage words are NO instances. -/
theorem not_binary3SAT_of_decode_none (w : List Bool) (h : decodeFormula w = none) :
    ¬ binary3SAT w := by
  rintro ⟨φ, hφ, -⟩; simp [h] at hφ

/-! ## Audit 2: `alphaGW` is the paper's α_GW (a minimum that exists), `0 < alphaGW < 1` -/

/-- The Goemans–Williamson ratio of the frozen statement. -/
noncomputable def gw (ρ : ℝ) : ℝ := 2 * Real.arccos ρ / (Real.pi * (1 - ρ))

theorem alphaGW_eq : alphaGW = sInf (gw '' Set.Ico (-1 : ℝ) 1) := rfl

/-- On `[0, 1)` the ratio is at least one (`cos x ≥ 1 - 2x/π` on `[0, π/2]`, Jordan). -/
theorem one_le_gw {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : 1 ≤ gw ρ := by
  set x := Real.arccos ρ with hx
  have hx0 : 0 ≤ x := Real.arccos_nonneg ρ
  have hx1 : x ≤ Real.pi / 2 := Real.arccos_le_pi_div_two.2 h0
  have hcos : Real.cos x = ρ := Real.cos_arccos (by linarith) h1.le
  have hj := Real.mul_le_sin (x := Real.pi / 2 - x) (by linarith) (by linarith)
  rw [Real.sin_pi_div_two_sub, hcos] at hj
  have hpi := Real.pi_pos
  have key : Real.pi * (1 - ρ) ≤ 2 * x := by
    have : 2 / Real.pi * (Real.pi / 2 - x) = 1 - 2 * x / Real.pi := by field_simp
    rw [this] at hj
    have : 2 * x / Real.pi * Real.pi = 2 * x := by field_simp
    nlinarith
  rw [gw, le_div_iff₀ (by apply mul_pos hpi; linarith)]
  linarith

theorem arccos_neg_half : Real.arccos (-(1 / 2)) = 2 * Real.pi / 3 := by
  rw [Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  ring

theorem gw_neg_half : gw (-(1 / 2)) = 8 / 9 := by
  rw [gw, arccos_neg_half]
  have := Real.pi_pos
  field_simp
  ring

/-- **Audit 2a.** The minimum in eq:gw-constant exists: `alphaGW` is attained at some
`ρ₀ ∈ [-1, 0]` and is the least element of the ratio set. -/
theorem gw_isLeast : ∃ ρ₀ ∈ Set.Icc (-1 : ℝ) 0, IsLeast (gw '' Set.Ico (-1 : ℝ) 1) (gw ρ₀) := by
  have hcont : ContinuousOn gw (Set.Icc (-1 : ℝ) 0) := by
    apply ContinuousOn.div
    · exact (continuous_const.mul Real.continuous_arccos).continuousOn
    · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn
    · intro ρ hρ
      exact ne_of_gt (mul_pos Real.pi_pos (by linarith [hρ.2]))
  obtain ⟨ρ₀, hρ₀, hmin⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_isMinOn
    ⟨-1, by norm_num⟩ hcont
  refine ⟨ρ₀, hρ₀, ⟨ρ₀, ⟨hρ₀.1, by linarith [hρ₀.2]⟩, rfl⟩, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  by_cases h : ρ ≤ 0
  · exact hmin ⟨hρ.1, h⟩
  · have h1 := one_le_gw (le_of_lt (not_le.1 h)) hρ.2
    have h2 : gw ρ₀ ≤ gw (-(1 / 2)) := hmin ⟨by norm_num, by norm_num⟩
    rw [gw_neg_half] at h2
    linarith

theorem alphaGW_attained : ∃ ρ₀ ∈ Set.Icc (-1 : ℝ) 0, alphaGW = gw ρ₀ ∧
    ∀ ρ, -1 ≤ ρ → ρ < 1 → alphaGW ≤ gw ρ := by
  obtain ⟨ρ₀, hρ₀, hl⟩ := gw_isLeast
  refine ⟨ρ₀, hρ₀, by rw [alphaGW_eq, hl.csInf_eq], fun ρ h1 h2 => ?_⟩
  rw [alphaGW_eq, hl.csInf_eq]
  exact hl.2 ⟨ρ, ⟨h1, h2⟩, rfl⟩

/-- **Audit 2b.** `0 < alphaGW ≤ 8/9 < 1`: the threshold is non-degenerate. -/
theorem alphaGW_pos : 0 < alphaGW := by
  obtain ⟨ρ₀, hρ₀, he, -⟩ := alphaGW_attained
  rw [he, gw]
  apply div_pos
  · exact mul_pos two_pos (Real.arccos_pos.2 (by linarith [hρ₀.2]))
  · exact mul_pos Real.pi_pos (by linarith [hρ₀.2])

theorem alphaGW_le : alphaGW ≤ 8 / 9 := by
  obtain ⟨ρ₀, -, -, hle⟩ := alphaGW_attained
  have := hle (-(1 / 2)) (by norm_num) (by norm_num)
  rwa [gw_neg_half] at this

theorem alphaGW_lt_one : alphaGW < 1 := by linarith [alphaGW_le]

/-! ## Audit 3: `maxCut` has no junk value; the scaled gap really gives hardness -/

/-- **Audit 3a.** `maxCut` is the maximum cut: attained and an upper bound. -/
theorem maxCut_spec (G : Graph) :
    (∃ cut, G.maxCut = G.cutSize cut) ∧ ∀ cut, G.cutSize cut ≤ G.maxCut := by
  constructor
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup (Finset.univ.image G.cutSize)
      (Finset.univ_nonempty.image _) id
    obtain ⟨cut, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨cut, he⟩
  · intro cut
    exact Finset.le_sup (f := id) (Finset.mem_image_of_mem _ (Finset.mem_univ cut))

/-- Any gap reduction has `0 < α` (from `noBound ≥ 0`, `yesBound > 0`, `noBound < α yesBound`). -/
theorem gap_alpha_pos {α : ℝ} (R : GapReduction α) : 0 < α := by
  have h1 : (0 : ℝ) < R.yesBound := by exact_mod_cast R.yes_pos
  have h2 : (0 : ℝ) ≤ R.noBound := by exact_mod_cast R.no_nonneg
  have := R.gap
  by_contra h
  rw [not_lt] at h
  nlinarith

/-- **Audit 3b.** The per-input scale cannot trivialize the gap: for every frozen gap reduction there
is ONE fixed rational threshold `β` such that, on every input, any number `c` between `α · maxCut`
and `maxCut` (for instance the size of the cut returned by an `α`-approximation algorithm) decides
the frozen 3SAT language by the test `β · scale ≤ c`. So an `α`-approximation algorithm, composed with
the reduction, decides binary 3SAT. -/
theorem GapReduction.decides {α : ℝ} (R : GapReduction α) :
    ∃ β : ℚ, ∀ (input : List Bool) (c : ℝ),
      α * ((R.construct input).graph.maxCut : ℝ) ≤ c → c ≤ ((R.construct input).graph.maxCut : ℝ) →
      (binary3SAT input ↔ (β : ℝ) * ((R.construct input).scale : ℝ) ≤ c) := by
  obtain ⟨β, hβ1, hβ2⟩ := exists_rat_btwn R.gap
  refine ⟨β, fun input c hc1 hc2 => ?_⟩
  have hQ : (0 : ℝ) < ((R.construct input).scale : ℝ) := by exact_mod_cast (R.construct input).scale_pos
  have hα := gap_alpha_pos R
  constructor
  · intro hin
    have h := R.completeness input hin
    rw [le_div_iff₀ hQ] at h
    have : (β : ℝ) * (R.construct input).scale ≤ α * (R.yesBound * (R.construct input).scale) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hβ2.le hQ.le
    nlinarith
  · intro hle
    by_contra hin
    have h := R.soundness input hin
    rw [div_le_iff₀ hQ] at h
    have : (R.noBound : ℝ) * (R.construct input).scale < β * (R.construct input).scale :=
      mul_lt_mul_of_pos_right hβ1 hQ
    linarith

/-! ## Audit 4: `ScaledGraph.bits` is injective (the machine output determines `construct`) -/

theorem table_inj {n : ℕ} (a b : Fin n → Fin n → Bool) (l : List (Fin n))
    (h : l.flatMap (fun u => (List.finRange n).map (a u)) =
      l.flatMap (fun u => (List.finRange n).map (b u))) : ∀ u ∈ l, a u = b u := by
  induction l with
  | nil => simp
  | cons u l ih =>
    simp only [List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · funext v; exact (List.map_inj_left.1 h1) v (List.mem_finRange v)
    · exact ih h2 x hx

/-- **Audit 4.** The frozen output encoding of a scaled graph is injective. -/
theorem ScaledGraph.bits_injective : Function.Injective ScaledGraph.bits := by
  rintro ⟨⟨n, a, sa, la⟩, Q, hQ⟩ ⟨⟨m, b, sb, lb⟩, P, hP⟩ h
  simp only [ScaledGraph.bits, List.append_assoc] at h
  have e1 := congrArg parseName h
  rw [parseName_nameBits, parseName_nameBits] at e1
  simp only [Option.some.injEq, Prod.mk.injEq] at e1
  obtain ⟨rfl, h1⟩ := e1
  have e2 := congrArg parseName h1
  rw [parseName_nameBits, parseName_nameBits] at e2
  simp only [Option.some.injEq, Prod.mk.injEq] at e2
  obtain ⟨rfl, h2⟩ := e2
  have : a = b := funext fun u => table_inj a b _ h2 u (List.mem_finRange u)
  subst this
  rfl

/-! ## Reader links for α_GW -/

/-- Reader A's `alphaGW` is the frozen one (same expression). -/
theorem closure_A_alphaGW : ReaderA.alphaGW = OptimalMaxCut.alphaGW := rfl

/-- Reader C's `GWconst` is the frozen `alphaGW`. -/
theorem closure_C_GWconst : ReaderC.GWconst = OptimalMaxCut.alphaGW := by
  rw [alphaGW_eq, ReaderC.GWconst]
  congr 1
  ext r
  constructor
  · rintro ⟨ρ, h1, h2, rfl⟩; exact ⟨ρ, ⟨h1, h2⟩, rfl⟩
  · rintro ⟨ρ, ⟨h1, h2⟩, rfl⟩; exact ⟨ρ, h1, h2, rfl⟩

/-- Reader B's `IsGW a` holds exactly for the frozen `alphaGW`. -/
theorem closure_B_IsGW_iff (a : ℝ) : ReaderB.IsGW a ↔ a = OptimalMaxCut.alphaGW := by
  obtain ⟨ρ₀, hρ₀, he, hle⟩ := alphaGW_attained
  constructor
  · rintro ⟨⟨ρ, h1, h2, rfl⟩, hmin⟩
    apply le_antisymm
    · have := hmin ρ₀ hρ₀.1 (by linarith [hρ₀.2]); rw [he]; exact this
    · exact hle ρ h1 h2
  · rintro rfl
    exact ⟨⟨ρ₀, hρ₀.1, by linarith [hρ₀.2], he.symm⟩, hle⟩

/-- **Closed.** Reader B's `reading_gw_min_exists`. -/
theorem closure_B_reading_gw_min_exists : type_of% @ReaderB.reading_gw_min_exists :=
  ⟨_, (closure_B_IsGW_iff _).2 rfl⟩

/-- **Bridge A-cook-levin** (named, not assumed): binary 3SAT in reader A's P gives reader A's
`P = NP` (Cook–Levin under A's encodings, plus `P ⊆ NP`; not in Mathlib). -/
def BridgeA_cookLevin : Prop := ReaderA.InP {w | OptimalMaxCut.binary3SAT w} → ReaderA.PEqNP

/-- **Bridge B-cook-levin**. -/
def BridgeB_cookLevin : Prop := ReaderB.InP OptimalMaxCut.binary3SAT → ReaderB.PEqNP

/-- **Bridge C-cook-levin**. -/
def BridgeC_cookLevin : Prop := ReaderC.InP {w | OptimalMaxCut.binary3SAT w} → ReaderC.PEqNP

end ClosureMaxCut

#print axioms ClosureMaxCut.decodeFormula_encFormula
#print axioms ClosureMaxCut.binary3SAT_encFormula
#print axioms ClosureMaxCut.not_binary3SAT_of_decode_none
#print axioms ClosureMaxCut.one_le_gw
#print axioms ClosureMaxCut.gw_isLeast
#print axioms ClosureMaxCut.alphaGW_attained
#print axioms ClosureMaxCut.alphaGW_pos
#print axioms ClosureMaxCut.alphaGW_le
#print axioms ClosureMaxCut.alphaGW_lt_one
#print axioms ClosureMaxCut.maxCut_spec
#print axioms ClosureMaxCut.gap_alpha_pos
#print axioms ClosureMaxCut.GapReduction.decides
#print axioms ClosureMaxCut.ScaledGraph.bits_injective
#print axioms ClosureMaxCut.closure_A_alphaGW
#print axioms ClosureMaxCut.closure_C_GWconst
#print axioms ClosureMaxCut.closure_B_IsGW_iff
#print axioms ClosureMaxCut.closure_B_reading_gw_min_exists
