import Readings.indepsets
import ComparatorChallenges.IndependentSets
import Closure.TM2Compose
import Closure.TM2Transducer

/-!
# Closure of family `indepsets` (target O, O105, challenge `IndependentSets`, scope document 106)

Frozen theorem used: `OAI.LargeIndependentSets.mainTheoremReal` (the only one): for every real
`0 < δ < 1/3`, `Nonempty (RealGraphReduction δ)`: a function `reduce : List Bool → Graph` computed by
a TM2 machine in polynomial time (`TM2ComputableInPolyTime id graphBits reduce`, finite alphabets,
output = `nameBits n ++` the full adjacency matrix), with a polynomial output bound, completeness
(satisfiable `formulaBits φ` ↦ three-colorable) and soundness (unsatisfiable ↦ `α < δ n`).

The readers chose their own formula and graph encodings, so every reading needs "translate the
reader's encoding, run the frozen machine, translate back". The composition of polynomial-time TM2
computations, absent from Mathlib (blocker O51), is proved in `Closure.TM2Compose`
(`TM2Compose.Poly'.compPoly`, standard axioms). What remains are the concrete encoding
translators, stated below as named Props (`TransA`, `StripA`, `TransB`, `OutB`, `TransC`, `OutC`):
each says one explicit word-to-word conversion is computable in polynomial time.

## Links, reader theorem → status

Reader A (`ReaderA`)
* `reading_thm_main` — closed MODULO `TransA`, `StripA` (`closure_A_reading_thm_main`).
* `reading_intro_color_class` — (c) no frozen statement (a background fact of the introduction);
  PROVED here outright (`closure_A_reading_intro_color_class`: a color class of a proper
  3-coloring is independent and has ≥ n/3 vertices).
* `reading_abstract_distinguish_np_hard`, `reading_abstract_coloring_np_hard` — (c) no frozen
  statement: "every NP language reduces" needs the Cook–Levin theorem (not in Mathlib, not claimed
  by the paper, cited). The frozen statement is the reduction from 3SAT, which is what the paper
  proves; the step to NP-hardness is classical. Undisclosed in scope document 106 but not a
  result of the paper (judgment link, recorded).

Reader B (`ReaderB`)
* `reading_main` — closed MODULO `TransB`, `OutB` (`closure_B_reading_main`).
* `reading_abstract_distinguish`, `reading_abstract_coloring` — (c) as reader A's (Cook–Levin).

Reader C (`ReaderC`) (renders NP-hardness as the reduction from 3SAT)
* `reading_theorem_gap_reduction` — closed MODULO `TransC`, `OutC`.
* `reading_consequence_distinguishing_np_hard` — closed MODULO `TransC`, `OutC` (an unsatisfiable
  output has α < δn < n/3, so it is not three-colorable: the iff).
* `reading_consequence_c_coloring_np_hard` — closed MODULO `TransC`, `OutC` (frozen theorem at
  δ = 1/(c+1): an unsatisfiable output has α < n/(c+1), so no proper c-coloring).

## Audit of the frozen statement (proved here)
* `frozen_delta_pos_needed`: for δ ≤ 0 there is no `RealGraphReduction δ` (the one-clause formula
  with the empty clause is unsatisfiable and α ≥ 0): the hypothesis `0 < δ` is necessary.
* `frozen_unsat_not_three_colorable`: for δ ≤ 1/3 the soundness output is never three-colorable,
  so completeness and soundness separate the two cases (the statement is not vacuous in that
  direction: a reduction must decide 3SAT).
* `independenceNumber_spec`: the frozen `independenceNumber` is the maximum size of an
  independent set (attained; no junk value).
-/

open OAI.LargeIndependentSets TM2Compose Turing

namespace IndepSetsClosure

/-! ## 1. Independent sets, colorings, pigeonhole -/

theorem indep_card_le (G : Graph) (S : Finset (Fin G.vertices)) (h : G.Independent S) :
    S.card ≤ G.independenceNumber := by
  unfold Graph.independenceNumber
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.subset_univ _), h⟩)

theorem exists_indep_eq (G : Graph) :
    ∃ S : Finset (Fin G.vertices), G.Independent S ∧ S.card = G.independenceNumber := by
  unfold Graph.independenceNumber
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup
    ((Finset.univ : Finset (Fin G.vertices)).powerset.filter G.Independent)
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp [Graph.Independent]⟩⟩
    Finset.card
  exact ⟨S, (Finset.mem_filter.1 hS).2, he.symm⟩

/-- The frozen `independenceNumber` is the maximum size of an independent set. -/
theorem independenceNumber_spec (G : Graph) :
    (∃ S : Finset (Fin G.vertices), G.Independent S ∧ S.card = G.independenceNumber) ∧
      ∀ S : Finset (Fin G.vertices), G.Independent S → S.card ≤ G.independenceNumber :=
  ⟨exists_indep_eq G, indep_card_le G⟩

/-- Pigeonhole: some color class of `col : Fin n → Fin k` has at least `n / k` elements. -/
theorem exists_big_fiber {n k : ℕ} (hk : 0 < k) (col : Fin n → Fin k) :
    ∃ j : Fin k, n ≤ k * ((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)).card := by
  by_contra h
  simp only [not_exists, not_le] at h
  have hsum : ∑ j : Fin k, ((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)).card = n := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun v _ => Finset.mem_univ (col v))]
    simp
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have := Finset.sum_lt_sum_of_nonempty hne
    (f := fun j => k * ((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)).card)
    (g := fun _ => n) (fun j _ => h j)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  rw [Nat.mul_comm] at this
  exact lt_irrefl _ this

/-- A proper `k`-coloring (frozen adjacency) gives an independent set of size ≥ n/k. -/
theorem colorable_indep (G : Graph) {k : ℕ} (hk : 0 < k) (col : Fin G.vertices → Fin k)
    (hcol : ∀ u v, G.adj u v = true → col u ≠ col v) :
    (G.vertices : ℝ) ≤ k * G.independenceNumber := by
  obtain ⟨j, hj⟩ := exists_big_fiber hk col
  have hind : G.Independent ((Finset.univ : Finset (Fin G.vertices)).filter (fun v => col v = j)) := by
    intro u hu v hv _
    have hu' := (Finset.mem_filter.1 hu).2
    have hv' := (Finset.mem_filter.1 hv).2
    cases hadj : G.adj u v
    · rfl
    · exact absurd (hu'.trans hv'.symm) (hcol u v hadj)
  have := indep_card_le G _ hind
  have h2 : (G.vertices : ℝ) ≤ k * (((Finset.univ : Finset (Fin G.vertices)).filter
      (fun v => col v = j)).card : ℝ) := by exact_mod_cast hj
  calc (G.vertices : ℝ) ≤ _ := h2
    _ ≤ k * G.independenceNumber := by gcongr

/-! ## 2. Audit of the frozen statement -/

/-- The unsatisfiable one-clause formula (the empty clause). -/
def emptyClauseFormula : Formula := ⟨[[]], by simp⟩

theorem emptyClauseFormula_unsat : ¬ emptyClauseFormula.Satisfiable := by
  rintro ⟨a, h⟩
  obtain ⟨l, hl, -⟩ := h [] (by simp [emptyClauseFormula])
  simp at hl

theorem frozen_delta_pos_needed (δ : ℝ) (hδ : δ ≤ 0) : IsEmpty (RealGraphReduction δ) := by
  constructor
  intro R
  have h := R.soundness emptyClauseFormula emptyClauseFormula_unsat
  have h1 : (0 : ℝ) ≤ (R.reduce (formulaBits emptyClauseFormula)).independenceNumber := by positivity
  have h2 : (0 : ℝ) ≤ (R.reduce (formulaBits emptyClauseFormula)).vertices := by positivity
  nlinarith

theorem frozen_unsat_not_three_colorable (δ : ℝ) (hδ : δ ≤ 1 / 3) (G : Graph)
    (h : (G.independenceNumber : ℝ) < δ * G.vertices) : ¬ G.ThreeColorable := by
  rintro ⟨col, hcol⟩
  have := colorable_indep G (by norm_num) col hcol
  have hn : (0 : ℝ) < G.vertices := by exact_mod_cast G.nonempty
  push_cast at this
  nlinarith

/-! ## 3. Formula and graph translations (pure mathematics) -/

/-- Reader A's formula as a frozen formula. -/
def toFA (φ : ReaderA.Formula) : Formula :=
  ⟨φ.map (fun C => C.lits.map (fun l => (⟨l.var, l.pos⟩ : Literal))), by
    intro C hC
    simp only [List.mem_map] at hC
    obtain ⟨C', -, rfl⟩ := hC
    simpa using C'.length_le⟩

theorem toFA_sat (φ : ReaderA.Formula) : (toFA φ).Satisfiable ↔ ReaderA.Satisfiable φ := by
  simp [Formula.Satisfiable, ReaderA.Satisfiable, toFA]

/-- Reader B's formula as a frozen formula (`neg = true` ↦ `positive = false`). -/
def toFB (φ : ReaderB.Formula) : Formula :=
  ⟨φ.map (fun c => [(⟨c.1.var, !c.1.neg⟩ : Literal), ⟨c.2.1.var, !c.2.1.neg⟩,
    ⟨c.2.2.var, !c.2.2.neg⟩]), by
    intro C hC
    simp only [List.mem_map] at hC
    obtain ⟨c, -, rfl⟩ := hC
    simp⟩

theorem lit_eval_B (a : ℕ → Bool) (l : ReaderB.Lit) : l.eval a = true ↔ a l.var = !l.neg := by
  cases h : a l.var <;> cases hn : l.neg <;> simp [ReaderB.Lit.eval, h, hn]

theorem toFB_sat (φ : ReaderB.Formula) : (toFB φ).Satisfiable ↔ ReaderB.Satisfiable φ := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun c hc => ?_⟩
    obtain ⟨l, hl, hv⟩ := h _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> simp_all [lit_eval_B]
  · rintro ⟨a, h⟩
    refine ⟨a, fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC
    have := h c hc
    simp only [Bool.or_eq_true] at this
    rcases this with (h1 | h1) | h1
    · exact ⟨⟨c.1.var, !c.1.neg⟩, by simp, (lit_eval_B a _).1 h1⟩
    · exact ⟨⟨c.2.1.var, !c.2.1.neg⟩, by simp, (lit_eval_B a _).1 h1⟩
    · exact ⟨⟨c.2.2.var, !c.2.2.neg⟩, by simp, (lit_eval_B a _).1 h1⟩

/-- Reader C's formula as a frozen formula. -/
def toFC (φ : ReaderC.CNF3) : Formula :=
  ⟨φ.clauses.map (fun c => c.map (fun l => (⟨l.1, l.2⟩ : Literal))), by
    intro C hC
    simp only [List.mem_map] at hC
    obtain ⟨c, hc, rfl⟩ := hC
    simp [φ.clause_len c hc]⟩

theorem evalLit_C (σ : ℕ → Bool) (l : ReaderC.Lit) : ReaderC.evalLit σ l = true ↔ σ l.1 = l.2 := by
  obtain ⟨v, b⟩ := l
  cases b <;> cases h : σ v <;> simp [ReaderC.evalLit, h]

theorem toFC_sat (φ : ReaderC.CNF3) : (toFC φ).Satisfiable ↔ ReaderC.Satisfiable φ := by
  constructor
  · rintro ⟨a, h⟩
    refine ⟨a, fun c hc => ?_⟩
    obtain ⟨l, hl, hv⟩ := h _ (List.mem_map.2 ⟨c, hc, rfl⟩)
    obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
    exact ⟨l', hl', (evalLit_C a l').2 hv⟩
  · rintro ⟨a, h⟩
    refine ⟨a, fun C hC => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hC
    obtain ⟨l, hl, hv⟩ := h c hc
    exact ⟨⟨l.1, l.2⟩, List.mem_map.2 ⟨l, hl, rfl⟩, (evalLit_C a l).1 hv⟩

/-- The frozen graph as a Mathlib simple graph. -/
def toSG (G : Graph) : SimpleGraph (Fin G.vertices) where
  Adj u v := G.adj u v = true
  symm := ⟨fun u v h => by simpa [G.symm v u] using h⟩
  loopless := ⟨fun u h => by simp [G.loopless u] at h⟩

theorem toSG_colorable3 (G : Graph) : G.ThreeColorable → (toSG G).Colorable 3 := by
  rintro ⟨col, hcol⟩
  exact ⟨SimpleGraph.Coloring.mk col fun {u v} h => hcol u v h⟩

theorem toSG_indepNum_le (G : Graph) : (toSG G).indepNum ≤ G.independenceNumber := by
  obtain ⟨s, hs⟩ := (toSG G).exists_isNIndepSet_indepNum
  rw [← hs.card_eq]
  apply indep_card_le
  intro u hu v hv huv
  have := hs.isIndepSet (Finset.mem_coe.2 hu) (Finset.mem_coe.2 hv) huv
  simpa [toSG] using this

/-- Reader A's explicit graph output from a frozen graph: the adjacency matrix only. -/
def matrixBits (G : Graph) : List Bool :=
  (List.finRange G.vertices).flatMap (fun u => (List.finRange G.vertices).map (G.adj u))

theorem encodeGraph_toSG (G : Graph) : ReaderA.encodeGraph (toSG G) = matrixBits G := by
  classical
  unfold ReaderA.encodeGraph matrixBits
  congr 1; funext u; congr 1; funext v
  cases h : G.adj u v <;> simp [toSG, h]

/-- Reader B's graph. -/
def toNB (G : Graph) : ReaderB.NGraph := ⟨G.vertices, G.nonempty, G.adj, G.symm, G.loopless⟩

/-- Reader C's graph. -/
def toNC (G : Graph) : ReaderC.Graph := ⟨G.vertices, G.adj, G.nonempty, G.symm, G.loopless⟩

/-! ## 4. Named missing bridges: the encoding translators (word-to-word, polynomial time) -/

/-- Reader A's formula code to the frozen `formulaBits`, by a polynomial-time TM2 machine. -/
def TransA : Prop :=
  ∃ T : List Bool → List Bool,
    Nonempty (TM2ComputableInPolyTime (id : List Bool → List Bool) (id : List Bool → List Bool) T) ∧
      ∀ φ : ReaderA.Formula, T (ReaderA.encodeFormula φ) = formulaBits (toFA φ)

/-- Strip the vertex-count header of the frozen output (reader A outputs the matrix only). -/
def StripA : Prop :=
  Nonempty (TM2ComputableInPolyTime graphBits (id : List Bool → List Bool) matrixBits)

/-- Reader B's formula code to the frozen `formulaBits`. -/
def TransB : Prop :=
  Nonempty (TM2ComputableInPolyTime ReaderB.encodeFormula (id : List Bool → List Bool)
    (fun φ => formulaBits (toFB φ)))

/-- The frozen output code to reader B's (`encNat` header instead of `nameBits`). -/
def OutB : Prop :=
  Nonempty (TM2ComputableInPolyTime graphBits ReaderB.NGraph.encode toNB)

/-- Reader C's formula code to the frozen `formulaBits`. -/
def TransC : Prop :=
  Nonempty (TM2ComputableInPolyTime ReaderC.encCNF (id : List Bool → List Bool)
    (fun φ => formulaBits (toFC φ)))

/-- The frozen output code to reader C's (Elias-gamma header instead of `nameBits`). -/
def OutC : Prop :=
  Nonempty (TM2ComputableInPolyTime graphBits ReaderC.encGraph toNC)

/-! ## 5. A polynomial output bound from a polynomial-time computation -/

theorem poly_output_bound {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {f : α → β}
    (h : TM2ComputableInPolyTime ea eb f) :
    ∃ p : Polynomial ℕ, ∀ a, (eb (f a)).length ≤ p.eval (ea a).length := by
  refine ⟨Polynomial.X + Polynomial.C (pushConst h.tm) * h.time, fun a => ?_⟩
  have := output_length_le h.tm _ _ _ (h.outputsFun a)
  simp only [List.length_map] at this
  simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Nat.mul_comm] at this
  exact this

/-! ## 6. The readings, modulo the translators -/

theorem closure_A_reading_thm_main (hT : TransA) (hS : StripA) :
    type_of% @ReaderA.reading_thm_main := by
  intro δ hδ0 hδ1
  obtain ⟨R⟩ := mainTheoremReal δ hδ0 hδ1
  obtain ⟨T, ⟨hTm⟩, hTφ⟩ := hT
  obtain ⟨hSm⟩ := hS
  let M := Poly'.compPoly (Poly'.compPoly hTm R.computation) hSm
  refine ⟨matrixBits ∘ R.reduce ∘ T, ⟨M⟩, ?_, fun φ => ?_⟩
  · obtain ⟨p, hp⟩ := poly_output_bound M
    exact ⟨p, fun φ => hp _⟩
  · refine ⟨(R.reduce (formulaBits (toFA φ))).vertices, toSG (R.reduce (formulaBits (toFA φ))),
      (R.reduce _).nonempty, ?_, fun hs => ?_, fun hns => ?_⟩
    · simp [Function.comp, hTφ, encodeGraph_toSG]
    · exact toSG_colorable3 _ (R.completeness _ ((toFA_sat φ).2 hs))
    · have h := R.soundness _ (fun h' => hns ((toFA_sat φ).1 h'))
      have := toSG_indepNum_le (R.reduce (formulaBits (toFA φ)))
      calc ((toSG _).indepNum : ℝ) ≤ (R.reduce (formulaBits (toFA φ))).independenceNumber := by
            exact_mod_cast this
        _ < _ := h

theorem closure_A_reading_intro_color_class : type_of% @ReaderA.reading_intro_color_class := by
  intro n hn G hG
  obtain ⟨col⟩ := hG
  obtain ⟨j, hj⟩ := exists_big_fiber (by norm_num : 0 < 3) col
  have hind : G.IsIndepSet (((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)) :
      Set (Fin n)) := by
    intro u hu v hv _ hadj
    have hu' := (Finset.mem_filter.1 (Finset.mem_coe.1 hu)).2
    have hv' := (Finset.mem_filter.1 (Finset.mem_coe.1 hv)).2
    exact col.valid hadj (hu'.trans hv'.symm)
  have := hind.card_le_indepNum
  have h2 : (n : ℝ) ≤ 3 * (((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)).card : ℝ) := by
    exact_mod_cast hj
  have h3 : (((Finset.univ : Finset (Fin n)).filter (fun v => col v = j)).card : ℝ) ≤ G.indepNum := by
    exact_mod_cast this
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 3)]
  linarith

theorem closure_B_reading_main (hT : TransB) (hO : OutB) : type_of% @ReaderB.reading_main := by
  intro δ h0 h1
  obtain ⟨R⟩ := mainTheoremReal δ h0 h1
  obtain ⟨hTm⟩ := hT
  obtain ⟨hOm⟩ := hO
  let M := Poly'.compPoly (Poly'.compPoly hTm R.computation) hOm
  refine ⟨toNB ∘ R.reduce ∘ (fun φ => formulaBits (toFB φ)), ⟨M⟩, ?_, fun φ => ⟨fun hs => ?_,
    fun hns => ?_⟩⟩
  · obtain ⟨p, hp⟩ := poly_output_bound M
    exact ⟨p, fun φ => hp _⟩
  · obtain ⟨col, hcol⟩ := R.completeness _ ((toFB_sat φ).2 hs)
    exact ⟨SimpleGraph.Coloring.mk col fun {u v} h => hcol u v h⟩
  · have h := R.soundness _ (fun h' => hns ((toFB_sat φ).1 h'))
    have := toSG_indepNum_le (R.reduce (formulaBits (toFB φ)))
    show ((toNB (R.reduce _)).toSimpleGraph.indepNum : ℝ) < δ * (R.reduce _).vertices
    have e : (toNB (R.reduce (formulaBits (toFB φ)))).toSimpleGraph =
        toSG (R.reduce (formulaBits (toFB φ))) := rfl
    rw [e]
    calc ((toSG _).indepNum : ℝ) ≤ (R.reduce (formulaBits (toFB φ))).independenceNumber := by
          exact_mod_cast this
      _ < _ := h

theorem isAlpha_le (G : Graph) (a : ℕ) (h : (toNC G).IsAlpha a) : a ≤ G.independenceNumber := by
  obtain ⟨⟨S, hS, rfl⟩, -⟩ := h
  exact indep_card_le G S fun u hu v hv _ => hS u hu v hv

theorem closure_C_reading_theorem_gap_reduction (hT : TransC) (hO : OutC) :
    type_of% @ReaderC.reading_theorem_gap_reduction := by
  intro δ h0 h1
  obtain ⟨R⟩ := mainTheoremReal δ h0 h1
  obtain ⟨hTm⟩ := hT
  obtain ⟨hOm⟩ := hO
  refine ⟨toNC ∘ R.reduce ∘ (fun φ => formulaBits (toFC φ)),
    ⟨Poly'.compPoly (Poly'.compPoly hTm R.computation) hOm⟩, fun φ => ⟨fun hs => ?_, fun hns a ha => ?_⟩⟩
  · exact R.completeness _ ((toFC_sat φ).2 hs)
  · have h := R.soundness _ (fun h' => hns ((toFC_sat φ).1 h'))
    have := isAlpha_le _ a ha
    calc (a : ℝ) ≤ (R.reduce (formulaBits (toFC φ))).independenceNumber := by exact_mod_cast this
      _ < _ := h

theorem closure_C_reading_consequence_distinguishing_np_hard (hT : TransC) (hO : OutC) :
    type_of% @ReaderC.reading_consequence_distinguishing_np_hard := by
  intro δ h0 h1
  obtain ⟨R⟩ := mainTheoremReal δ h0 h1
  obtain ⟨hTm⟩ := hT
  obtain ⟨hOm⟩ := hO
  refine ⟨toNC ∘ R.reduce ∘ (fun φ => formulaBits (toFC φ)),
    ⟨Poly'.compPoly (Poly'.compPoly hTm R.computation) hOm⟩, fun φ => ⟨⟨fun hs => ?_, fun hc => ?_⟩,
      fun hns a ha => ?_⟩⟩
  · exact R.completeness _ ((toFC_sat φ).2 hs)
  · by_contra hns
    have h := R.soundness _ (fun h' => hns ((toFC_sat φ).1 h'))
    exact frozen_unsat_not_three_colorable δ h1.le _ h hc
  · have h := R.soundness _ (fun h' => hns ((toFC_sat φ).1 h'))
    have := isAlpha_le _ a ha
    calc (a : ℝ) ≤ (R.reduce (formulaBits (toFC φ))).independenceNumber := by exact_mod_cast this
      _ < _ := h

theorem closure_C_reading_consequence_c_coloring_np_hard (hT : TransC) (hO : OutC) :
    type_of% @ReaderC.reading_consequence_c_coloring_np_hard := by
  intro c hc
  have hc' : (3 : ℝ) ≤ c := by exact_mod_cast hc
  have h0 : (0 : ℝ) < 1 / (c + 1) := by positivity
  have h1 : (1 : ℝ) / (c + 1) < 1 / 3 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨R⟩ := mainTheoremReal _ h0 h1
  obtain ⟨hTm⟩ := hT
  obtain ⟨hOm⟩ := hO
  refine ⟨toNC ∘ R.reduce ∘ (fun φ => formulaBits (toFC φ)),
    ⟨Poly'.compPoly (Poly'.compPoly hTm R.computation) hOm⟩, fun φ => ⟨fun hs => ?_, ⟨fun hs => ?_,
      fun hcol => ?_⟩⟩⟩
  · exact R.completeness _ ((toFC_sat φ).2 hs)
  · obtain ⟨col, hcol⟩ := R.completeness _ ((toFC_sat φ).2 hs)
    refine ⟨fun v => Fin.castLE hc (col v), fun i j hij => ?_⟩
    have := hcol i j hij
    intro he
    exact this (Fin.castLE_injective hc he)
  · by_contra hns
    have h := R.soundness _ (fun h' => hns ((toFC_sat φ).1 h'))
    obtain ⟨col, hcol⟩ := hcol
    have hcpos : 0 < c := by omega
    have := colorable_indep (R.reduce (formulaBits (toFC φ))) hcpos col hcol
    have hn : (0 : ℝ) < (R.reduce (formulaBits (toFC φ))).vertices := by
      exact_mod_cast (R.reduce _).nonempty
    set α := ((R.reduce (formulaBits (toFC φ))).independenceNumber : ℝ)
    set n := ((R.reduce (formulaBits (toFC φ))).vertices : ℝ)
    have hα : α * (c + 1) < n := by
      have := h; rw [one_div, inv_mul_eq_div, lt_div_iff₀ (by positivity)] at this; exact this
    nlinarith

/-! ## 4b. `StripA` proved: a three-state transducer drops the `nameBits` header -/

/-- States: 0 = in the header (expect a flag), 1 = skip the payload bit, 2 = copy. -/
def stripδ : Fin 3 → Bool → Fin 3 × Option Bool
  | 0, true => (1, none)
  | 0, false => (2, none)
  | 1, _ => (0, none)
  | 2, b => (2, some b)

theorem strip_copy : ∀ w : List Bool, TM2Transducer.run stripδ 2 w = w
  | [] => rfl
  | b :: w => by
    show (stripδ 2 b).2.toList ++ TM2Transducer.run stripδ (stripδ 2 b).1 w = b :: w
    simp [stripδ, strip_copy w]

theorem strip_frame : ∀ (l w : List Bool), TM2Transducer.run stripδ 0 (frame l ++ w) = w
  | [], w => by
    show (stripδ 0 false).2.toList ++ TM2Transducer.run stripδ (stripδ 0 false).1 w = w
    simp [stripδ, strip_copy]
  | b :: l, w => by
    show (stripδ 0 true).2.toList ++ TM2Transducer.run stripδ (stripδ 0 true).1
      (b :: (frame l ++ w)) = w
    simp only [stripδ, Option.toList_none, List.nil_append]
    show (stripδ 1 b).2.toList ++ TM2Transducer.run stripδ (stripδ 1 b).1 (frame l ++ w) = w
    simp only [stripδ, Option.toList_none, List.nil_append]
    exact strip_frame l w

theorem stripA_proved : StripA :=
  ⟨TM2Transducer.ofWord (TM2Transducer.computable stripδ 0) fun G => by
    simp only [graphBits, nameBits, id]
    exact strip_frame _ _⟩

/-- Reader A's main reading now rests on `TransA` alone. -/
theorem closure_A_reading_thm_main' (hT : TransA) : type_of% @ReaderA.reading_thm_main :=
  closure_A_reading_thm_main hT stripA_proved

end IndepSetsClosure

#print axioms IndepSetsClosure.independenceNumber_spec
#print axioms IndepSetsClosure.frozen_delta_pos_needed
#print axioms IndepSetsClosure.frozen_unsat_not_three_colorable
#print axioms IndepSetsClosure.closure_A_reading_thm_main
#print axioms IndepSetsClosure.closure_A_reading_intro_color_class
#print axioms IndepSetsClosure.stripA_proved
#print axioms IndepSetsClosure.closure_A_reading_thm_main'
#print axioms IndepSetsClosure.closure_B_reading_main
#print axioms IndepSetsClosure.closure_C_reading_theorem_gap_reduction
#print axioms IndepSetsClosure.closure_C_reading_consequence_distinguishing_np_hard
#print axioms IndepSetsClosure.closure_C_reading_consequence_c_coloring_np_hard
