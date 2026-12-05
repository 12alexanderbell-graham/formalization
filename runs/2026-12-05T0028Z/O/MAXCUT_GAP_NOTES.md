# O155 `reading_maxcut_gap` (readers A, B, C): can it be closed from theorems proved in OpenAI's library?

Fork J, run 2026-12-05T0028Z, read-only investigation. Paths below are relative to `/home/claude/ext/oai/lean/OAI/Computability/MaxCut/`.

## Verdict
Yes, for every rational t ∈ (0,1) and every ε > 0; the paper's bound ε < (t − B(t))/4 is never used. The analytic content is proved generically in t inside the library. What is missing is engineering, not mathematics: one edge-count lemma, a choice of parameters (a copy of `exists_grid_gap_parameters` with t free), normalisation by padding loops, and an output converter machine for each reader.

## What the library proves for EVERY t (not only the t that `exists_main_gap_parameters` picks)
- Soundness, weighted: `exists_weighted_soundness` (Estimates/Dictator.lean:221). For every rational t ∈ (0,1) and every ξ > 0 there is a δ > 0 such that every δ-sound game G has `weightedMax (G.weights t) ≤ (1 + 2/π·arcsin t)/2 + ξ`. Here `2/π·arcsin t` is `borellCurve`, which is the readers' `Bfun` (Estimates/Degree.lean:357).
- Completeness, weighted: `weightedMax_complete` (Dictator.lean:209), `(1+t)/2 − 2(1 − sat) ≤ weightedMax (G.weights t)`, for every t ∈ [−1,1].
- Rounding to the grid: `gridWeights_error` (Estimates/Sample.lean, before `gridOutput`) and `gridOutput_error` (|maxCut/scale − weightedMax gridWeights| ≤ 2/(K+1)). `gridOutput_complete` (Sample.lean) gives `(1+t)/2 − 2(1−sat) − 3/(K+1) ≤ maxCut/scale`. All of these hold for every t and K.
- Game adapters: `InstanceAdapter.complete` and `InstanceAdapter.sound` (Dictator.lean:464, 470), from the UG reduction to the long-code game.
- UG reduction: `MaxCutGames.theorem11` (Games/Theorem.lean:23). This is proved in the library (`Theorem.exists_binaryGapReduction`), not a frozen stub. Its 3SAT language equals the UG challenge's: `SameSAT.binary3SAT_iff_language` (runs/2026-12-04T1228Z/O/ugames/SameSAT.lean:120).
- Machine: `exists_encoded_gridComputer q t ht K` (Main.lean:30) and `exists_gridComputer` (Arithmetic/GridComputer.lean:13). They give a polynomial TM2 from `gameBits` to `ScaledGraph.bits (gridGraph g t ht K)` for every t ∈ [−1,1] and K. It composes with the UG machine through `MachineSequential.composeBits`, as in `main` (Main.lean:60–70).
- `exists_grid_gap_parameters` (Sample.lean:74) does this assembly for ONE t, the one chosen by `exists_main_gap_parameters` (Degree.lean:492) to beat α. Its proof (Sample.lean:87–115) is the template: with t fixed by the reading, the same proof goes through using `exists_weighted_soundness t`.

## What is NOT in the library (the gaps)
1. **Total weight 1.** The library's object is a `ScaledGraph`: an unweighted simple graph plus a scale `p^12` (Model.lean:118; Estimates/Vec.lean:446). The scale is not the edge count. The weighted precursor `aggregate` deletes loops and only has total weight ≤ 1 (`aggregate_total`, Dictator.lean:164). The sample law does produce loops (the two queries coincide when the same edge is drawn twice and the cube points are antipodal, Encoding/BitPairWeightQ.lean:104), so the total is generally < 1.
2. **No machine prints rational weights.** All three readers encode normalised rationals (`encQ` / `encRat` use `num`/`den`), so a machine printing arbitrary weights would need gcd. Avoid this by giving every edge the weight `1/M` (numerator 1, already reduced).
3. **No edge-count bound.** Nothing bounds the number of edges E of the blow-up graph against `scale = p^12`.

## Minimal new work for a closure (per reader X ∈ {A, B, C})
- **Edge-count lemma (new, about 60 lines):** `E ≤ scale·(1 + 2/K)`. Proof: `pairCutCount_discrepancy` (Vec.lean:562) with σ ≡ true, τ ≡ false gives each cluster pair's count ≤ p^12·(w + 2(1/p + 1/p²)). Sum over the pairs, then use `totalWeight ≤ 1` (`aggregate_total`; the grid weights are aggregates too) and `selected_prime_error` (Vec.lean, after `deterministicOutput`).
- **Normalisation (new, semantic):** set M = max(scale, E). Every edge gets weight 1/M, and M − E extra loops of weight 1/M are added. Loops are allowed by all three readers: B's `WGraph` counts i ≤ j in `total`, and A's and C's edge lists allow loops and repeats. For B the loops go on M − E new isolated vertices, because B has one weight per pair. Then the reader's maxCut is exactly `maxCut/M`, since padding loops are never cut.
  - YES: `maxCut/M ≥ (maxCut/scale)/(1 + 2/K) ≥ (1+t)/2 − ε`.
  - NO: `maxCut/M ≤ maxCut/scale ≤ (1+B(t))/2 + ξ + 2/(K+1) ≤ (1+B(t))/2 + ε`.
  - Parameters: ξ = ε/3, ε_UG ≤ ε/12 (with min 1/4), δ = min(δ_sound, 1/4), K large.
- **Output converter machine (new, the bulk; about 1–2 runs, like the DFVS converter):** from `ScaledGraph.bits` (OpenAI's `nameBits n`, `nameBits scale`, then n² adjacency bits) to the reader's `encWGraph`. It must:
  - count E (half the number of true off-diagonal adjacency entries; `ub`-style binary counter);
  - compute M = max(scale, E) and M − E (binary compare and subtract on stacks);
  - write the reader's header: B's n + M − E; A's n; C's n and edge count M;
  - per pair or edge, copy encNat/encNum M into the weight `encQ(1/M)` (zero weights for B's non-edges);
  - write M − E padding loops (unary loop on a counter).
  
  It is polynomial because scale ≤ (2(K(N+1)²+1))^12 (`deterministicOutput_scale_bound`), which is polynomial in the input for fixed q and K. Its specification needs only valid words (typed `computableT`, as this run's `inA`/`inC`) if composed via `ofWord` on the frozen side; it must halt on every word if it sits after the frozen machine with `id` encodings. Follow `ConvVC`'s pattern: halting on every word, function defined as the output.
- **Input bridges:** B's `InB.T` exists; this run's `UGA.inA` and `UGC.inC` give A and C. Their target is the UG challenge's formula word; transfer to `MaxCutGames`' language by `SameSAT`, or by re-proving `toFrozen` for the MaxCutGames namespace (same `frame` parse).
- **Glue:** Sat ↔ language; the reader's maxCut equals `cutSize`-max/M; the arithmetic above.
- **Replay:** target an internal theorem, e.g. `OAI.OptimalMaxCut.main` or the module `OAI.Computability.MaxCut.Main` with `MaxCutGames.theorem11`. The axiom gate then checks that the library lemmas cited (`exists_weighted_soundness`, `gridOutput_complete`, `exists_encoded_gridComputer`, `pairCutCount_discrepancy`) carry only the standard axioms.

## Note for the record
Run 0628Z said thm:gap has "no frozen statement (undisclosed)" (ClosureOptimalMaxCut.lean:35). That stands for the frozen challenge, but the library does prove the analytic core of thm:gap for every t. What it lacks is the normalisation to total weight 1 and a printer of weighted graphs. The coverage gap is therefore in the statement and the encoding, not in the mathematics.
