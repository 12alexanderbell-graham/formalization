Now: done; lock released at the end of the run. O123 DONE (statement level) on CI (O-hypercone 49947600235: match, standard axioms, nanoda, leanchecker 4/4, COVERAGE 28/28). Build-watchdog root cause found and fixed; O-fourexp, O-padicschanuel, O-schdiff re-dispatched with the fix (49943768481, 49943790136, 49943812126, running at the end).

# Run 2026-12-17T0027Z (scheduled)

Role: lock holder from 00:35Z (no lock held at start; 2227Z released). Environment: repository reachable (add_repo
not offered; the clone was a detached head at origin/main and local `main` a stale branch, renamed
`local-main-stale-backup`, not pushed); elan installed by `start_run.sh` (Lean 4.35.0); OpenAI's release at
d8a83e95f, sparse (`/home/claude/ext/oai`); pin environment `/home/claude/pin` (Lean 4.34.1, Mathlib d13f23b) built
this run; 2 cores, 7 GB. CI: external.yml read and dispatched through the API.

**THE RESULT:** parts 2 and 3 (the system on major AI science it did not make; the gates that judge it). The last
seven open readings of OpenAI's nonspectrahedral hyperbolicity cone (O123), Corollary 1.2 and the abstract's
degree-16 polynomial, which an adjudication had filed as "not closable" because the paper's proof needs Gårding's
convexity theorem, are now kernel-checked consequences of OpenAI's frozen theorem; and the replay infrastructure no
longer hangs for four hours after its memory watchdog kills a process.

**What can a scientist now trust without checking it themselves, that they could not before?** The headline of
OpenAI's abstract as written: "a homogeneous polynomial of degree 16 in 23 real variables whose hyperbolicity cone
has no representation by a finite homogeneous real symmetric linear matrix inequality", and Corollary 1.2 (q = p/det X
is hyperbolic, q(e) = 1, Λ₊(q, e) = Λ₊(p, e), not spectrahedral), in each of three independent blind readers' words,
follows by a kernel-checked proof with standard axioms from the degree-20 theorem OpenAI's Lean proves. OpenAI's Lean
states only the degree-20 polynomial. On CI: O-hypercone 49947600235 PASSED, COVERAGE 28/28, leanchecker 4/4.

**Weakest unchecked step:** the readers' statements are judgment (three models agreeing, not a proof that the words
mean them). Here the readings differ in how "q extends p/det X" is said (pointwise quotient where det X ≠ 0, A and C;
`q · det X = p` everywhere, B) and in the root and cone notions (real roots, `roots` multiset, complex roots with
`re ≥ 0`); all are closed, so the residual judgment is only whether some fourth reading would differ.

## What we did
1. **O123, `SameCone`** (`runs/2026-12-17T0027Z/O/hypercone/SameCone.lean`, module `Closure.HyperconeSameCone`, on
   line O-hypercone). `HyperbolicClosure.SameCone` (∀ q with p = det X · q, Λ₊(q, e) = Λ₊(p, e)) was the one fact
   behind the seven open readings; the 2026-12-12T0228Z adjudication called it not closable (the paper's proof uses
   Gårding's convexity of hyperbolicity cones). Proved by a different route, written directly in one sitting:
   - `qMatrix_psd`: Q(y) ⪰ 0 by principal minors (det Q(y) is the cyclic cubic a²c + b²a + c²b − 3abc in the yᵢ²;
     three inequality lemmas copied from OpenAI's `FormPositive.lean`, which cannot be imported next to the frozen
     challenge); `exists_qMatrix_eq`: Q(y) = RᵀR (spectral theorem).
   - `phi_eq_sum`: Φ_y(M) = Σᵢ Gᵢ M Gᵢᵀ for symmetric M, Gᵢ = Σⱼ Rᵢⱼ Kⱼ (the paper's Kⱼ).
   - `Hm`, `det_sub_Hm`, `restrictLine_q_eq_charpoly`: for x = (X, Z, y), the real symmetric 16×16 matrix
     H(x) = [[I₃⊗X, −B], [−Bᵀ, Z]] has det(tI − H) = det(tI − X)³ det((tI − Z) − Φ_y((tI − X)⁻¹)) (Schur), which is
     q(te − x) off det(tI − X) = 0; polynomials equal on an infinite set are equal, so t ↦ q(te − x) is the
     characteristic polynomial of H(x).
   - `psd_of_mem_hypCone`: X not ⪰ 0 ⟹ H(x) not ⪰ 0 (test vector (u, 0, 0, 0)) ⟹ a negative eigenvalue ⟹ a negative
     root of q(te − x) ⟹ x ∉ Λ₊(q, e). `sameCone` follows with p = det X · q. `sameCone` uses standard axioms only and
     no frozen theorem (local `#print axioms`).
   - Closures: `closure_A_cor_1_2`, `closure_A_abstract` (transport along `Idx ≃ Fin 23`), `closure_B_cor12_same_cone`,
     `closure_B_cor12_not_spectrahedral`, `closure_B_abstract`, `closure_C_cor1_2`, `closure_C_abstract` (reader C's
     function-level notions through `wA : VS → Idx → ℝ`).
   - Checked numerically first (numpy: Σ Q_jk K_j M K_kᵀ = Φ_y(M); det(tI − H) = q(te − x) at three t), then compiled
     at the pin. CI 49947600235 PASSED: match, standard axioms (73 declarations, 0 non-standard), nanoda, leanchecker
     4/4, COVERAGE 28/28. Row O123 is DONE (statement level).
2. **Annex LIV, root cause: the build watchdog died silently.** The three replays of 49873516608 (O-fourexp,
   O-padicschanuel, O-schdiff) each fell silent right after their last watchdog kill (20:03Z, 19:51Z, 20:55Z) and
   timed out at 320 minutes with "closure build: not built". `replay.sh` runs under `set -euo pipefail`; in
   `build_watchdog`, `paused=$(for q in …; do [ -d /proc/$q ] && echo $q; done)` returns 1 when the LAST pid of the
   paused list is gone (the killed pid was never removed from the list), which ended the background watchdog; the
   lean processes it had SIGSTOPped were never resumed and Lake waited on them until the step timeout. Fixed: guarded
   loop tests, the killed pid leaves the paused list, an EXIT trap resumes paused processes however the watchdog ends.
   `build_watchdog_test.sh` (runs before every replay) now runs the watchdog under `set -euo pipefail`: a paused process
   that vanishes must leave the watchdog alive, and TERM must leave nothing stopped; the old `replay.sh` fails the first
   case (checked), the new one passes both. Re-dispatched with the fix: O-fourexp 49943768481, O-padicschanuel
   49943790136, O-schdiff 49943812126 (LC_SHARDS=24, each in its own run; they start from the 1.5-2 GB builds the timed-out
   jobs packed).
3. O-hypercone 49930430055 (run 2227Z's dispatch): leanchecker 4/4 PASSED, recorded in the O123 row.
4. `EXTERNAL_REPLAY_STATUS.md` regenerated from all 379 CI runs (the committed page had read 200, truncated, and showed 201 lines NONE): PASSED 328, PARTIAL 1 (T2-zeta23), FAILED 9 (S-cycleclique, O-sunflower, O-planarpacking, O-vc-harda, O-schanuel, O-fourexp, O-cfourexp, O-padicschanuel, O-schdiff). O-cfourexp re-dispatched with the fixed watchdog (49953503560).

## CI read this run
- O-hypercone 49930430055: leanchecker 4/4 PASSED. 49947600235: PASSED, COVERAGE 28/28, leanchecker 4/4.
- 49873516608 (O-fourexp, O-padicschanuel, O-schdiff): every replay timed out at 320 min after the watchdog died (above);
  builds packed as artifacts (1.54, 1.98, 1.88 GB).
- O-schanuel 49898947592 (run 2027Z's swap-first watchdog, without this run's fix): kills at 21:08Z (watchdog survived: the
  killed pid was not last in its list) and 22:56Z, then silent until the 320-min timeout at 02:02Z, "closure build: not built":
  the same bug, a fourth instance. Re-dispatched with the fix: 49956887005.

## Not done / next
STATE.md "Exact next step".
