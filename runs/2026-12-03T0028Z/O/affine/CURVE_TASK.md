# Task (run 2026-12-03T0028Z, target O, family O121 `affine`): prove `ClosureAffine.CurveBridge`

Context: run 2026-12-02T2228Z closed O121's readings A and B (4 reading theorems) only modulo the Prop
`ClosureAffine.CurveBridge` (file `runs/2026-12-02T2228Z/O/affine/closure/Closure.lean`, lines 300-343: read its
module doc and that block). Frozen definitions (read only): `/home/claude/ext/openai-math/lean/ComparatorChallenges/AffineBernstein.lean`
(`graphPathLength`, `graphEDist`, `EuclideanGraphComplete`). Reader A's `gSpeed`: `runs/2026-12-02T2228Z/O/affine/closure/Readings.lean`
line 47. Nothing else under /home/claude/ext; no web; no reviews.

Goal: a sorry-free, axiom-free (standard axioms only) proof of `CurveBridge`, or of the weakest variant the closure
actually needs (you may change `complete_of_readerA`'s route, e.g. prove a lemma that directly gives a finite-length
C¹ curve on (0,1) in Ω tending to y). Then the four theorems
`closure_A_readingMain`, `closure_A_readingInParticular`, and reader B's two, with NO hypothesis, as
`theorem affine_A_readingMain : type_of% @ReaderA.readingMain := ClosureAffine.closure_A_readingMain_of_bridge curveBridge`
etc. (check the exact names in Closure.lean). Mathematical route (module doc): subsequence with graphEDist(x_k, x_{k+1}) < 2^{-k};
for each k a C¹-on-Icc path γ_k in Ω from x_k to x_{k+1} with graphPathLength < 2^{-k}; reparametrize by a C^∞ monotone
step φ : [0,1] → [0,1] with φ' = 0 at 0 and 1 (Mathlib: `Real.smoothTransition`, or a polynomial 3t²−2t³ — C¹ is
enough, and the polynomial is easiest); place piece k on [1−2^{-k}, 1−2^{-k-1}]; show the glued γ is C¹ on (0,1)
(locally only two pieces meet, derivatives vanish at junctions), stays in Ω, has lintegral of gSpeed over (0,1) ≤ Σ 2^{-k}
(change of variables for a monotone C¹ reparametrization: `MeasureTheory.lintegral_comp_mul_deriv` / `integral_comp_mul_deriv`
or the image-measure lemmas), and tends to y as t → 1⁻ (pieces shrink: every point of piece k is within the piece's
length of x_k, as Euclidean distance ≤ graph length). Simplifications you may use: Ω is convex and open; you may first
replace each γ_k by a path that is C¹ on an open interval containing [0,1] if that eases gluing; prove a finite
two-piece gluing lemma first and then use local finiteness.

Files: write `runs/2026-12-03T0028Z/O/affine/CurveBridge.lean` (first line `import Closure.Affine`; namespace
`ClosureAffineCurve`; end with `#print axioms` of every theorem). Compile with
  cd /home/claude/formalization && source ~/.elan/env
  scripts/external/compile_closure.sh /home/claude/ext/openai-math/lean /home/claude/formalization/.lake/cl_affine \
    Readings.affine=runs/2026-12-02T2228Z/O/affine/closure/Readings.lean AffineBernstein \
    Closure.Affine=runs/2026-12-02T2228Z/O/affine/closure/Closure.lean -- runs/2026-12-03T0028Z/O/affine/CurveBridge.lean
(first compile builds Closure.Affine, ~10 min; afterwards iterate faster with
  LEAN_PATH=$(lake env printenv LEAN_PATH):/home/claude/formalization/.lake/cl_affine lean -DautoImplicit=false <file>).
Use your own scratch folder /tmp/claude-0/-home-claude-formalization/2725f18f-bb02-5614-95d9-ee885d33536f/scratchpad/curve
for any helper file. The machine has 2 cores and 7 GB shared with other jobs: never run more than one `lean` at a time.
The replay later compiles your file at OpenAI's Mathlib pin d13f23b (older than ours by weeks): avoid lemmas renamed or
added in the last month where an older name works, and avoid `grind`-heavy proofs. Do not commit; do not touch other files.
Time box: about 120 minutes. If you cannot finish, leave the file compiling with the remaining gap as a named Prop
(smaller than CurveBridge, stated exactly), and report.

Reply (short): what is proved (theorem names, axioms printed), what is not, the exact remaining gap if any.
