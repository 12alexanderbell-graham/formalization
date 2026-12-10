import OAI.Geometry.SmoothPoincare
open scoped Manifold ContDiff

/-- My own statement of "there is an exotic smooth 4-sphere", written with explicit Mathlib names,
no OAI definitions. -/
theorem my_exotic : ∃ (X : Type) (_ : TopologicalSpace X)
    (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) X),
    CompactSpace X ∧ T2Space X ∧ SecondCountableTopology X ∧
    IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((⊤ : ℕ∞) : WithTop ℕ∞) X ∧
    Nonempty (X ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ∧
    IsEmpty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) X
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ((⊤ : ℕ∞) : WithTop ℕ∞)) := by
  obtain ⟨X, t, c, hm, ⟨e⟩, hd⟩ := OAI.Yamabe.exotic_four_sphere_exists
  exact ⟨X, t, c, e.symm.compactSpace, e.symm.t2Space, e.secondCountableTopology, hm, ⟨e⟩,
    ⟨fun d => hd ⟨d⟩⟩⟩

/-- My own statement of the negated smooth Poincaré conjecture for closed manifolds (Type 0). -/
theorem my_spc4_false : ¬ ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) ((⊤ : ℕ∞) : WithTop ℕ∞) M],
    ContinuousMap.HomotopyEquiv M (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) →
    Nonempty (Diffeomorph (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4))) M
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) ((⊤ : ℕ∞) : WithTop ℕ∞)) := by
  intro h
  obtain ⟨X, t, c, hc, h2, hs, hm, ⟨e⟩, hd⟩ := my_exotic
  obtain ⟨d⟩ := h X e.toHomotopyEquiv
  exact hd.false d

#print axioms my_exotic
#print axioms my_spc4_false
#print axioms OAI.Geometry.SmoothPoincare.smooth_dimension_four_false

open Lean in
/-- Independent axiom walk: does NOT use the precomputed exportedAxiomsExt; walks every type and
value in the private-level environment, iteratively. -/
def walk (env : Environment) (root : Name) : IO Unit := do
  let mut seen : NameSet := {}
  let mut work : Array Name := #[root]
  let mut axs : NameSet := {}
  let mut nThm := 0
  let mut nOAI := 0
  let mut missing : Array Name := #[]
  let mut opaques : Array Name := #[]
  while h : work.size > 0 do
    let c := work.back
    work := work.pop
    if seen.contains c then continue
    seen := seen.insert c
    match env.find? c with
    | none => missing := missing.push c
    | some ci =>
      if (`OAI).isPrefixOf c then nOAI := nOAI + 1
      let mut es : Array Expr := #[ci.type]
      match ci with
      | .axiomInfo _ => axs := axs.insert c
      | .thmInfo v => es := es.push v.value; nThm := nThm + 1
      | .defnInfo v => es := es.push v.value
      | .opaqueInfo v => es := es.push v.value; opaques := opaques.push c
      | .inductInfo v => work := work ++ v.ctors.toArray
      | .ctorInfo v => work := work.push v.induct
      | .recInfo v => work := work.push v.getMajorInduct
      | .quotInfo _ => pure ()
      for e in es do
        for d in e.getUsedConstants do
          unless seen.contains d do work := work.push d
  IO.println s!"{root}: {seen.size} constants reached ({nOAI} OAI.*, {nThm} theorems), missing {missing.size}: {missing.toList.take 5}"
  IO.println s!"axioms: {axs.toList}"
  IO.println s!"opaque constants reached: {opaques.toList.filter (fun n => (`OAI).isPrefixOf n)}"

open Lean Elab Command in
#eval show CommandElabM Unit from do
  let env := (← getEnv).setExporting false
  walk env ``OAI.Geometry.SmoothPoincare.smooth_dimension_four_false
