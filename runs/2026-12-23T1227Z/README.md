# Run 2026-12-23T1227Z

Scheduled. Lock holder from 12:35Z (no `LOCK` at start; `EXTERNAL_LOCK`: none).

**THE RESULT:** the goal in full (PROMPT instruction 10): a working system that lets scientists trust AI-produced science
without outside verification, demonstrated end to end. This run: part 2 and part 3 (the system on AI science it did not
produce, OpenAI's 2026-12-19 release, row O176): the comparison layer the TateDivisorsSurface and FunctionFieldBSD
closures need is located in OpenAI's own library and its first missing piece on Mathlib's side is a Lean proof; and the
auditor's O70 closures pass on CI against OpenAI's own challenge.

**What a scientist can now trust without checking, that they could not before:** that every blind reading claim of
OpenAI's O70 result (subpolynomial dimension reduction in L_p) follows from OpenAI's frozen Lean statement plus Ball's
theorem, checked at OpenAI's pin against OpenAI's own challenge file (`COVERAGE 11/11`, CI 51332719250, standard
axioms); and that étale cohomology computed on a universe-lifted copy of the small étale site (reader B's) is, degree by
degree and naturally in the sheaf, Mathlib's étale cohomology on the small étale site (`SheafHTransport.hEquivU`).

**Weakest unchecked step:** `ExtTransport.lean` is compiled locally at the O-tatediv pin only (no CI line uses it yet).
Beyond it, every remaining piece of reader B's Tate closure (Pic, μ and its boundary, towers, Galois action, surface
hypotheses) is a plan in `O/tate/library/LIBRARY.md`, not a Lean fact; and the judgment that OpenAI's
Frobenius-invariant form implies the readers' Galois-invariant form is this session's reading.

Environment: repository reachable (no `add_repo` tool; the clone's local `main` was 50 commits divergent and stale:
`git reset --hard origin/main` locally, nothing remote rewritten). `start_run.sh` with `nohup`; elan installed (Lean
4.35.0); a Lean 4.34.1 / Mathlib d13f23b environment at `/home/claude/ext/pin` from a two-line lakefile
(`lake update && lake exe cache get`, about 5 minutes); O-tatediv build fetched (`fetch_build.sh`, 90 s). CI: one
coverage dispatch (O-lpdim, 51332719250).

## Bottleneck

STATE step 1-2: the O176 closures (FunctionFieldBSD, TateDivisorsSurface) were filed as resting on "a comparison of
étale cohomology with the readers' objects", not in Mathlib, search OpenAI's library first. Yes (the comparison exists in
the library) turns a multi-run development into object-by-object identifications; no names the missing theory.

## What we did

1. **Auditor 1027Z's proposals applied** (lock holder's duty): O-lpdim manifest line with the three Ball modules,
   `check_manifest.py` OK, coverage dispatch 51332719250: **`COVERAGE 11/11 reading claims closed`**, every module
   standard axioms (job 158584198150); `provable_queue.py` patch (OPEN 18 → 17, `MordellWeilQuot` now listed proved);
   Ball's theorem registered in `validation/TOOLS_EXTRA.txt`; row O70 updated.
2. **OpenAI's TateDivisorsSurface statement** (`O/tate/library/`, prints from the build only): `Mu.SurfaceDivisor`,
   surjectivity onto the invariants of the geometric Frobenius, `krullDim ≤ 2`, Pic = line bundles mod principal.
3. **The comparison layer**: `EtID.toH : AbSh.H A n ≃+ Sheaf.H ((EtID.E X).obj A) n`, standard axioms, in
   `OAI.NumberTheory.Transcendence.Et.CohomologyComparison`, with naturality lemmas; found by asking which modules
   reference Mathlib's `Sheaf.H` (the new `scripts/external/bridge_users.py`). The same query: no module references
   `groupCohomology` or `continuousCohomology` (the FunctionFieldBSD Ш link must be built).
4. **First closure piece, a general tool** (`O/tate/transport/ExtTransport.lean`, Mathlib only, about 40 minutes):
   `ExtTransport.extEquiv` (Ext along an equivalence of abelian categories, equal to `Ext.mapExactFunctor`),
   `SheafHTransport.hEquiv` and `hEquiv_map` (Sheaf.H along an equivalence of sites with a terminal object, natural in
   the sheaf; the constant sheaf is carried to the constant sheaf by uniqueness of left adjoints), `hEquiv_comp_extClass` (natural for connecting maps: composition with the `Ext¹` class of a short exact sequence), `hEquivU`/`hEquivU_map`
   (reader B's `ULiftHom.{u+1} Y.Etale` site to `Y.smallEtaleTopology`). Compile record `compile_check.txt`: exit 0,
   standard axioms, Lean 4.34.1 / Mathlib d13f23b.

5. **The frozen comparator printed** (`O/tate/library/PrintComparator*.txt`): `Surface` is stated in Mathlib's vocabulary
   (`Sheaf.H` on `X.smallEtaleTopology`, a 𝔾_m pinned by its sections, `picIso : P.Pic X ≃+ H¹(𝔾_m)`, `HZ` an inverse limit),
   so reader B is closed from it, not from `Mu.SurfaceDivisor`, and the Pic piece disappears (plan in `LIBRARY.md`).

## Measure

O70 on CI at OpenAI's pin: `COVERAGE 11/11` (the first CI coverage that includes reader C's existence theorem and reader A's D = 1 limit; before, both were closed locally only, against a reconstructed stub). O176 TateDivisorsSurface reader B: closure pieces
proved in Lean 0/6 → 1/6 (site and universe of cohomology), plus the transport half of the boundary piece (`hEquiv_comp_extClass`); after the comparator was printed the plan has 4 pieces (`O/tate/library/LIBRARY.md`, last section); reading claims closed: unchanged (0). Named bridges listed
OPEN by `provable_queue.py`: 18 → 17 (a counting defect fixed, not a new proof).
