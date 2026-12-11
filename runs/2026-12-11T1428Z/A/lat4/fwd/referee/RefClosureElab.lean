import Fwd4.FwdDefs

/-! Referee witness (run 2026-12-11T1428Z): the closure term `fun P told => P.exists_tests told` used in
`ClosureCor14aA.lean` / `ClosureCheck.lean` does not elaborate against `QL.Fwd4ExistsTests`, independently of whether
the copied type is exact: the binder `told` is matched with the implicit `{u}` (Lean inserts implicit lambdas only
before the first explicit binder). Here `h` stands for `exists_tests` with exactly the copied type. -/

-- expected: works
example (h : QL.Fwd4ExistsTests) : QL.Fwd4ExistsTests := fun P => h P
-- expected: works
example (h : QL.Fwd4ExistsTests) : QL.Fwd4ExistsTests := fun {_ι _α} _ P {_u _x} told => h P told
-- expected: FAILS (error: argument `told` has type `ι → ℕ`, expected `QL.FP ?x ?u`) (the shape used in the closure modules)
example (h : QL.Fwd4ExistsTests) : QL.Fwd4ExistsTests := fun P told => h P told
