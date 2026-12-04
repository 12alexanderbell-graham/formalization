import ComparatorChallenges.OptimalMaxCut
import ComparatorChallenges.VertexCover

/-!
# O155: the frozen 3SAT languages of `OptimalMaxCut` and `VertexCover` are the same language (run 2026-12-04T2028Z)

A copy of run 2026-12-04T1228Z's `SameSAT.lean` with the Unique Games challenge's copy of the formula types and
decoder replaced by the vertex-cover challenge's (`OAI.UniqueGames.*`). `binary3SAT_iff_vc`: OpenAI's two decoders and
satisfiability predicates accept exactly the same words, so Cook–Levin stated for `OptimalMaxCut.binary3SAT`
(`ClosureMaxCut.BridgeB_cookLevin`) applies to the vertex-cover challenge's `ThreeSAT`.
-/

namespace SameSATVC

open OAI

/-- Literal of the Max-Cut copy to the Unique Games copy. -/
def litMap (l : MaxCutGames.BinaryFormula.Literal) : UniqueGames.BinaryFormula.Literal :=
  ⟨l.name, l.positive⟩

def clauseMap (c : MaxCutGames.BinaryFormula.Clause) : UniqueGames.BinaryFormula.Clause :=
  c.map litMap

def formulaMap (φ : MaxCutGames.BinaryFormula.Formula) : UniqueGames.BinaryFormula.Formula :=
  ⟨φ.clauses.map clauseMap⟩

theorem bitsValue_eq : ∀ w : List Bool,
    MaxCutGames.BinaryEncoding.bitsValue w = UniqueGames.BinaryEncoding.bitsValue w
  | [] => rfl
  | b :: w => by
    simp [MaxCutGames.BinaryEncoding.bitsValue, UniqueGames.BinaryEncoding.bitsValue, bitsValue_eq w]

theorem parseFrame_eq : ∀ w : List Bool,
    MaxCutGames.BinaryEncoding.parseFrame w = UniqueGames.BinaryEncoding.parseFrame w
  | [] => rfl
  | [true] => rfl
  | false :: _ => rfl
  | true :: b :: w => by
    simp [MaxCutGames.BinaryEncoding.parseFrame, UniqueGames.BinaryEncoding.parseFrame, parseFrame_eq w]

theorem parseName_eq (w : List Bool) :
    MaxCutGames.BinaryEncoding.parseName w = UniqueGames.BinaryEncoding.parseName w := by
  simp [MaxCutGames.BinaryEncoding.parseName, UniqueGames.BinaryEncoding.parseName, parseFrame_eq,
    bitsValue_eq]

theorem parseLiteral_eq (w : List Bool) :
    (MaxCutGames.BinaryEncoding.parseLiteral w).map (fun p => (litMap p.1, p.2)) =
      UniqueGames.BinaryEncoding.parseLiteral w := by
  cases w with
  | nil => rfl
  | cons s w =>
    simp only [MaxCutGames.BinaryEncoding.parseLiteral, UniqueGames.BinaryEncoding.parseLiteral,
      parseName_eq]
    cases UniqueGames.BinaryEncoding.parseName w <;> rfl

theorem parseClause_eq (w : List Bool) :
    (MaxCutGames.BinaryEncoding.parseClause w).map (fun p => (clauseMap p.1, p.2)) =
      UniqueGames.BinaryEncoding.parseClause w := by
  simp only [MaxCutGames.BinaryEncoding.parseClause, UniqueGames.BinaryEncoding.parseClause,
    ← parseLiteral_eq]
  cases MaxCutGames.BinaryEncoding.parseLiteral w with
  | none => rfl
  | some p1 =>
    obtain ⟨a, w1⟩ := p1
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    cases MaxCutGames.BinaryEncoding.parseLiteral w1 with
    | none => rfl
    | some p2 =>
      obtain ⟨b, w2⟩ := p2
      simp only [Option.map_some, Option.bind_some]
      cases MaxCutGames.BinaryEncoding.parseLiteral w2 with
      | none => rfl
      | some p3 =>
        obtain ⟨c, w3⟩ := p3
        simp [clauseMap]

theorem parseClauses_eq : ∀ (fuel : ℕ) (w : List Bool),
    (MaxCutGames.BinaryEncoding.parseClauses fuel w).map (fun p => (p.1.map clauseMap, p.2)) =
      UniqueGames.BinaryEncoding.parseClauses fuel w
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | _ + 1, false :: _ => rfl
  | fuel + 1, true :: w => by
    simp only [MaxCutGames.BinaryEncoding.parseClauses, UniqueGames.BinaryEncoding.parseClauses,
      ← parseClause_eq]
    cases MaxCutGames.BinaryEncoding.parseClause w with
    | none => rfl
    | some p =>
      obtain ⟨cl, w1⟩ := p
      simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, ← parseClauses_eq fuel w1]
      cases MaxCutGames.BinaryEncoding.parseClauses fuel w1 with
      | none => rfl
      | some q => obtain ⟨cls, w2⟩ := q; rfl

theorem decodeFormula_eq (w : List Bool) :
    (MaxCutGames.BinaryEncoding.decodeFormula w).map formulaMap =
      UniqueGames.BinaryEncoding.decodeFormula w := by
  simp only [MaxCutGames.BinaryEncoding.decodeFormula, UniqueGames.BinaryEncoding.decodeFormula,
    ← parseClauses_eq]
  cases MaxCutGames.BinaryEncoding.parseClauses (w.length + 1) w with
  | none => rfl
  | some p =>
    obtain ⟨cls, r⟩ := p
    by_cases hr : r = [] <;> simp [hr, formulaMap]

theorem satisfiable_map (φ : MaxCutGames.BinaryFormula.Formula) :
    (formulaMap φ).Satisfiable ↔ φ.Satisfiable := by
  have hc : ∀ (cl : MaxCutGames.BinaryFormula.Clause) (a : ℕ → Bool),
      (clauseMap cl).eval a = cl.eval a := by
    intro cl a
    simp [clauseMap, litMap, UniqueGames.BinaryFormula.Clause.eval,
      MaxCutGames.BinaryFormula.Clause.eval, UniqueGames.BinaryFormula.Literal.eval,
      MaxCutGames.BinaryFormula.Literal.eval]
  simp only [UniqueGames.BinaryFormula.Formula.Satisfiable,
    MaxCutGames.BinaryFormula.Formula.Satisfiable, formulaMap, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂, hc]

/-- **The Max-Cut challenge's 3SAT and the vertex-cover challenge's `ThreeSAT` are the same language.** -/
theorem binary3SAT_iff_vc (w : List Bool) :
    OptimalMaxCut.binary3SAT w ↔ VertexCover.ThreeSAT w := by
  unfold OptimalMaxCut.binary3SAT VertexCover.ThreeSAT
  rw [← decodeFormula_eq]
  constructor
  · rintro ⟨φ, hφ, hs⟩
    exact ⟨formulaMap φ, by rw [hφ]; rfl, (satisfiable_map φ).2 hs⟩
  · rintro ⟨ψ, hψ, hs⟩
    cases h : MaxCutGames.BinaryEncoding.decodeFormula w with
    | none => rw [h] at hψ; cases hψ
    | some φ =>
      rw [h] at hψ
      cases Option.some.inj hψ
      exact ⟨φ, rfl, (satisfiable_map φ).1 hs⟩

end SameSATVC

#print axioms SameSATVC.binary3SAT_iff_vc
