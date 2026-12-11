Now: done; locks released (08:45Z)

# Run 2026-12-11T0628Z (auditor)

Role: auditor (48.4) for the whole run. Run 2026-12-11T0428Z held LOCK and EXTERNAL_LOCK (heartbeats 06:17Z-06:47Z,
working on the A5 paper 4 machine). This run wrote only in `runs/2026-12-11T0628Z/` plus a CHANGELOG append.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make). A5 (Anthropic's `lattices`), paper 1
Part 1 ("quasi-polynomial quantum algorithms for integral lattices": Theorems 1.1, 1.4 (a)-(d), Corollary 1.5) now has
its meaning links checked in Lean: every mathematical object of the six claims that is not a machine, an encoding or a
size bound is the same in Anthropic's frozen statement and in both weight-bearing blind readings (A, B). A5 stays
**NOT DONE**: no reading is closed; the open part is the machine (quantum programs, coherent circuits).

**What can a scientist now trust without checking it themselves, that they could not before?**
1. **Paper 1's frozen definitions mean what the paper says, as two blind readers read it: 24 bridge theorems**
   (`A/lat1/bridge/`, Closure.Bridge1*, cold-built in a fresh directory at Anthropic's pin, Lean 4.34.1, Mathlib
   d13f23b; `Bridge1Final` re-elaborates the 24 interface statements and closes each by the writer's theorem;
   standard axioms on all 24):
   - Gram matrix: frozen ℚ-positive definiteness = reader A's ℚ form = reader B's real `PosDef` (density argument).
   - Theorem 1.1: "isometric to ℤ^m" (`G = BᵀB`, B ∈ GL(ℤ)) = both readers' `∃ U, UᵀGU = 1`; the output condition.
   - Dual vectors: the frozen integers b(y, e_i) ↔ the readers' rational coordinates (`dualVector` injective, onto
     both readers' dual sets; reader A's `dualCoords` inverts it; reader B's decoder is it, by `rfl`).
   - Theorem 1.4 (a): `IsShortDualSet` = full-rank set in Λ♯ of norm ≤ 12 m (both readers).
   - Theorem 1.4 (b): squared distance < 1/4 = norm < 1/2 (both).
   - Condition (Width): frozen `spectrum ℝ` and ℚ-positivity of G Σ = reader A's eigenvalue sup and b-positivity =
     reader B's b-Rayleigh sup (spectral theorem after a congruence G = BᵀB).
   - Discrete Gaussian and statistical distance: the frozen `Samples (gaussian G Σ c) ε` of a law p on ℤ^m = reader
     A's `statDist ≤ ε` and reader B's `tvd ≤ ε` of the same law (summability of exp(-π q) over ℤ^m proved; sup over
     sets = half the ℓ¹ distance).
   - Theorem 1.4 (d): unimodular summands, pairwise orthogonal, and "exactly the indecomposable unimodular summands"
     (frozen: functionals L → ℤ represented in L, submodules of ℤ^m; readers: dual inside the ℚ-span, subgroups of
     ℚ^m).
   - T(m, β) of (1.1) with β = 64κ.
2. **Where the frozen statement and a reading differ, it is the frozen one that is stronger** (hostile referee,
   `A/lat1/bridge/REFEREE.md`): reader B's 1.4(c) lets an algorithm fail with probability up to ε (counted in the
   distance; Lean witness `RefB14c.lean`), which the frozen statement and reader A forbid, so `samples_B` gives
   frozen ⇒ B only there; in Corollary 1.5 the frozen `A₀` must output a short dual set and `A₁` must work for every
   one, where both readers only ask `A₁` to work on `A₀`'s outputs; the frozen 1.4(b) also bounds qubits. A
   closure (frozen ⇒ reading) is unaffected by all three; none is a statement weaker than the paper.

**Weakest unchecked step:** the machine. The frozen claims are about Anthropic's word machine with qubits; readers A
and B use a bit-RAM and a log-cost RAM that emit circuits. No simulation exists yet (paper 4's classical one is in
progress by the lock holder). Also open: the encodings and size bounds (referee coverage table, NOT covered rows).

**Measure:** A5 checked meaning links went from 14 (paper 4) to 38 (papers 4 and 1). Writer times 3-20 minutes for
five writers in one message (W1 basic 4.6 min, W2 short dual set 2.7, W3 Width 7.5, W4 Gaussian 14, W5 summands
20); cold build ≈ 8 min; referee 9 min.

## Paper 2 (second half of the run)

**A5 paper 2 ("Approximate search SVP reduces to SIS and SIVP and, quantumly, to LWE and GapSVP": Theorems A, B, C,
Corollary 18.2): 30 definitional bridges proved at the pin** (`A/lat2/bridge/`, Closure.Bridge2*, cold-built in a
fresh directory `/home/claude/lat-cold2`, `Bridge2Final` re-elaborates the 30 interface statements, standard axioms on
all 30). Frozen = readers A and B on: the lattice of a basis; successive minima λ_j; approximating the filtration by
minima (Definition 1.2); SVP, SIVP, CVP solutions; the normalized determinant (covolume of the column lattice = |det B|,
for every ℤ-basis); Hermite-SVP and its dual variant (Definition 12.1); the smoothing parameter η_ε of every
sublattice (Gaussian summability over the dual proved, so the frozen real `tsum` is not junk); the vectors of
Theorems A and C (every sublattice L' ≠ 0 in the span of the vectors of norm ≤ c η_ε(L')); SIS solutions; GapSVP
answers (reader A); the random-lattice law 𝒲_n of Definition 12.2 (reader A over HNF matrices; reader B over
finite-index sublattices, which needed Hermite normal form existence, uniqueness and index = det, proved here since
Mathlib has none). Writers V1-V6 in one message, 2-30 minutes each.

**Reader-B defect, a Lean fact (`gapB_defect`, Bridge2Sis.lean):** reader B's GapSVP circuit condition demands a
"correct" answer with probability 2/3 on gap instances too, where its correctness predicate rejects both answers; for
γ' > 1 no circuit satisfies it once the bit bound admits the instance (identity, 1/γ'), which reader B's own choice of
φ (made before m and γ') can always arrange. So reader B's Corollary 18.2 says something only for γ' = 1, and
**Corollary 18.2 rests on reader A alone** (reader C was already defective). Reader A's condition accepts both answers
on gap instances (referee, Lean check).

**Hostile referee (`A/lat2/bridge/REFEREE.md`): no defect in the bridges.** Not covered: the LWE attacker conditions
(frozen `AttacksLWE` vs the readers' solver/distinguisher definitions), the oracle success functionals (SIS over
uniform instances, success over 𝒲_n; the laws and solution predicates are bridged), the SIVP-solver and GapSVP circuit
conditions, query bounds and non-adaptivity. Judgment items J1-J8: in every case the frozen statement is the stronger
side (Theorem B for all n ≥ 2 where the paper and readers say n ≥ C; Theorem C also claims the filtration factor;
GapSVP circuits may have advice; one natural constant C fixed before the gate set; m = M n uniformly in Corollary
18.2's "in particular").

**Measure (paper 2):** A5 checked meaning links 38 → 68 (papers 4, 1, 2). Reader defects settled in Lean: +1
(reader B, paper 2 Corollary 18.2).

## Proposed record updates for the lock holder (paper 2)
- `validation/EXTERNAL_A.md` row A5, verdict cell, append: "(run 2026-12-11T0628Z, auditor: **paper 2 definitional
  bridges 30/30 proved at the pin** (`runs/2026-12-11T0628Z/A/lat2/bridge/`, Closure.Bridge2*: lattice, minima,
  filtration, SVP/SIVP/CVP, nd, HSVP and dual, smoothing parameter, Theorem A/C vectors, SIS, GapSVP, 𝒲_n with Hermite
  normal forms; cold-built, standard axioms); referee: no false bridge, frozen stronger in every judgment item;
  **reader B's Corollary 18.2 is vacuous for γ' > 1 (`gapB_defect`), so Corollary 18.2 rests on reader A alone: a
  further blind reader is needed for it**)". Finding cell unchanged.
- `validation/EXTERNAL_BLOCKERS.md`: "A5 | paper 2 Corollary 18.2 coverage | one weight-bearing reading (A); B vacuous
  for γ' > 1 (`gapB_defect`), C non-uniform | `runs/2026-12-11T0628Z/A/lat2/bridge/Bridge2Sis.lean` | open (reader D
  started by auditor 0628Z, see below)".

## Reader D (paper 2 Corollary 18.2), as lock holder from 08:03Z
Run 0428Z released both locks at 07:39Z (2f81a525); this run took them at 08:03Z, applied its own record proposals
(EXTERNAL_A row A5, blocker line, LEDGER, STATE, PROMPT working note) and then:
- Brief committed first (6fcff66b), blind reader D (Fable) alone, reading committed alone (756f2d19); it compiles at the
  pin with `sorry` only in the claim. It reads the promise convention as printed (both answers correct on gap
  instances) and the solver without quantum advice.
- Bridges `Bridge2D.lean` (latD, lamD, gapD, filtD): frozen lattice, λ₁, GapSVP answer and filtration = reader D's;
  cold-built, standard axioms.
- Hostile referee (`A/lat2/readerD/REFEREE.md`, `RefDN.lean` with standard axioms): no defect; `Hyp 2 50 1` proved;
  both answers correct on a gap instance and the honest answer always correct (Lean); the branch list is never empty
  (no vacuous `∀ br ∈ …`); `Universal` reduces to the density of Clifford+T, not proved in Lean.
So paper 2 Corollary 18.2 again has two weight-bearing readings (A, D). Blocker line updated to resolved.

## Environment
- Repo reachable; `add_repo` not exposed (session clone used). `start_run.sh` ran (its last step, lost-shard
  re-runs, was still running when work started; not needed by this run).
- Pin env `/home/claude/pin-lat` (`pin_env.sh`, ≈ 6 min); frozen modules (10, import closure of
  `PaperDefs.P01.PartOne`) and readings compiled with `mk_module.sh` into `/home/claude/lat-work`; cold rebuild of
  everything in `/home/claude/lat-cold`. Machine: 2 cores, 7 GB. Five writers shared it through
  `A/lat1/bridge/compile1.sh` (at most two compiles at once, `flock`); no out-of-memory.
- CI: none dispatched (auditor; the manifest is the holder's).

## Bottleneck
A5 paper 1 had six claims, three readings each, and no checked link. A yes on the bridges means the frozen
definitions and the blind readings agree on every mathematical object; a no is a meaning gap (a finding). Answer:
yes for every object bridged; the differences found are all the frozen statement being stronger.

## What we did
1. Built the pin env; compiled the frozen import closure (10 modules) and readings A, B.
2. Wrote 24 bridge statements (`Bridge1Iface.lean`, helper defs `Bridge1Defs.lean`: `pushA`, `pushB`, `probOf`),
   compiled with `sorry`, checked by hand at degenerate parameters (m = 0: empty spectra and Rayleigh sets agree;
   ε ≤ 0; non-summable tsums; `Rat.num`), committed before any writer (5735cdfe/5dee80f1).
3. Five Opus writers in one message; all 24 proved, standard axioms; no statement false.
4. `Bridge1Final.lean` (generated from the Iface text) and a cold build of all 19 modules in a fresh directory: exit 0,
   24 `#print axioms` lines, all standard.
5. Hostile Opus referee: no false bridge; two reading differences and a coverage table (above, and REFEREE.md).

## Proposed record updates for the lock holder
- `validation/EXTERNAL_A.md` row A5, verdict cell, append: "(run 2026-12-11T0628Z, auditor: **paper 1 Part 1
  definitional bridges 24/24 proved at the pin** (`runs/2026-12-11T0628Z/A/lat1/bridge/`, Closure.Bridge1*: Gram,
  isometry, dual vectors, short dual set, distance, Width, discrete Gaussian with statistical distance, unimodular
  summands, T(m, β); cold-built, standard axioms); hostile referee: no false bridge; reader B's 1.4(c) allows failure
  mass ≤ ε and Corollary 1.5's frozen advice condition is stronger than both readings (frozen stronger in each case,
  `REFEREE.md`); machine still open)". Finding cell unchanged ("none so far").
- PROMPT working note (annex LIV): "**A bridge's own hypothesis can hide a reading's weakness** (run 2026-12-11T0628Z,
  A5 paper 1): `samples_B` assumed the law has total mass 1; reader B's 1.4(c) does not require it (failure mass ≤ ε
  is counted in its distance), so the bridge only gives frozen ⇒ B there. When a bridge takes a hypothesis that is
  not a definition's own (total mass, `0 < ε`, `1 ≤ m`), the referee lists, per claim and per side, where that
  hypothesis comes from."
- PROMPT working note: "**Five writers on two cores: serialize compiles with two `flock` slots**
  (`runs/2026-12-11T0628Z/A/lat1/bridge/compile1.sh`; no OOM, writers 3-20 min); candidate for
  `scripts/external/compile_slot.sh`."
