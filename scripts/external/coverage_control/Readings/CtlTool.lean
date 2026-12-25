/- Control for the tool marker `#closure_coverage … | M` (run 2026-12-25T1027Z): another line's reading, imported by a
closure only to state its objects. T1: a claim left open; T2: a claim closed by `Closure.CtlTool`. With the marker
neither is counted (expected.txt unchanged); without it both are (expected_notool.txt). -/
namespace RTool
theorem T1 : ∀ n : Nat, n + 1 ≠ 0 := sorry
theorem T2 : ∀ n : Nat, n * 0 + n * 0 = 0 := sorry
end RTool
