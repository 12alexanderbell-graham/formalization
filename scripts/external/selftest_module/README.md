# compare_decls.lean control for Lean `module` challenges (run 2026-12-16T0027Z, annex LIV)

`cd scripts/external/selftest_module && lake build Chal ChalBad Sol` then
`lake env lean --run ../compare_decls.lean Chal Sol t` must print `COMPARE OK` (the challenge's `theorem t` is
exported to the public .olean as an axiom; the solution proves it), and
`lake env lean --run ../compare_decls.lean ChalBad Sol t` must print `COMPARE FAILED` (`VALUE differs: P`).
Before the fix the first printed `KIND differs: t (axiom vs theorem)` / `COMPARE FAILED: 1` (checked 01:45Z).
