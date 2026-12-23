# Referee brief: ShaAV reader disagreements (run 2026-12-23T0627Z)

You are a referee. You see ONLY: the source text (the reading brief `runs/2026-12-23T0427Z/O/shaav/BRIEF.md`, which
states the claim and the textbook definitions the readers were given), the three blind readings
(`runs/2026-12-23T0427Z/O/shaav/{A,B,C}/reading.lean`) and the Lean facts proved about them listed below. Do NOT open
any other file of the repository, any outside library, or the web.

Two disagreements between the readers:

1. **Galois action on points.** Readers A and B define `σ • P = Spec(σ) ≫ P` (A: `act`, `Points.map A (galAlgHom k σ)`;
   B: `act`, `ptMap A σ`). Reader C defines `actPt σ p = Spec(σ⁻¹) ≫ p` and its comment calls this "a left action".
   Lean facts (proved at the pin, standard axioms, `runs/2026-12-23T0627Z/O/shaav/closure/ShaAVReaderC.lean`):
   `actPt_mul : actPt (σ * τ) x = actPt τ (actPt σ x)` (a right action), and `cocycle_commute`: every cocycle of reader
   C (`f(στ) = f(σ) · actPt σ (f τ)`) takes values `x = f τ` with `actPt ρ (actPt σ x) = actPt σ (actPt ρ x)` for all
   ρ, σ. Readers A's and B's actions satisfy `act (σ τ) = act σ ∘ act τ` (reader A's `act_mul`).
2. **Universe.** Reader A quantifies over `k : Type u` for every universe `u`; readers B and C over `k : Type`.

Answer, for each disagreement, in this exact form, then a short justification (at most 15 lines each):
`VERDICT 1: reader C FAITHFUL | reader C DEFECT (Translation) | AMBIGUOUS SOURCE`
`VERDICT 2: reader A's universe-polymorphic form and the Type-0 form are BOTH FAITHFUL | only one is faithful (say which) | AMBIGUOUS SOURCE`
For 1, decide whether, with the source's definitions (H¹(Gal(F̄/F), A(F̄)) with the Galois action on points), reader C's
cocycles, coboundaries and Ш are the textbook ones; say whether a nonzero textbook coboundary can fail reader C's
cocycle law. For 2, say whether "every number field" in the source is about isomorphism classes (so that one universe
suffices mathematically) and whether a Lean statement for `k : Type` only covers the claim as a formal statement.
Write your answer to `runs/2026-12-23T0627Z/O/shaav/referee/REFEREE.md`. No git commands.
