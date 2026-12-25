#!/usr/bin/env bash
# External replay of one outside Lean result (standing instruction 11; run 2026-11-26T1529Z).
# General: works on any Lake project whose solution closure needs only Mathlib (and Lean core).
#
# Why: outside libraries are often far too large to build whole (OpenAI's math release: 34 top-level
# areas, ~25M lines, 40+ git dependencies, its own README warns against building it at once). A
# result needs only the import closure of its headline module. This script extracts that closure into
# a minimal Lake project pinned to the outside project's own toolchain and Mathlib revision (Mathlib
# from the prebuilt cache), builds it, and runs the program's judges on it:
#   1. Compare (scripts/external/compare_decls.lean): every declaration of the challenge module must exist
#      in the solution environment with the same kind, universes, type and (for definitions) value;
#      the target theorems' statements are thereby identical; read from the challenge .olean, so only
#      one environment is loaded. Same question as leanprover/comparator, without its sandbox.
#      (Until run 2026-11-26T1529Z this step copied the challenge into `namespace Chal` and proved it by
#      the solution theorem: unsound for `structure`s, which become new types — T1 replay failure,
#      diagnosed in a chat session.)
#   2. Axioms of each target theorem in the solution environment: only propext, Classical.choice,
#      Quot.sound accepted (checked by compare_decls).
#   3. leanchecker: the toolchain kernel replays every declaration of every copied module.
#   4. nanoda (independent type checker, Rust): checks the export of the target theorems and all their
#      dependencies (Mathlib included) when NANODA=1 and the tools are present.
#   5. scan_escapes.py over the closure (advisory).
#
# Usage:
#   scripts/external/replay.sh <outside lean root> <work dir> <solution module> <challenge module> <theorem> [<theorem>...]
# Environment: NANODA=1 to run step 4 (needs cargo); L4E_DIR / NANODA_DIR to reuse built tools.
#   KERNEL_SKIP=1 (with KERNEL_SKIP_MODULES, KERNEL_SKIP_MEM_MB): one-kernel replay of a validation/kernel_heavy.txt line;
#   see setup_lean_gate. Ends "PASSED-NANODA-ONLY", never "PASSED". Tests: runs/2026-12-17T0827Z/kskip/.
#   EXTRA="Lib.Mod=path/to/file.lean ..." adds the program's own files (blind readings, closures,
#   definition pins) as modules of the replay project; they are built, their `#print axioms` lines
#   checked and their libraries replayed by leanchecker too. A closure imports the challenge module and
#   the reading by these module names.
# Exit status non-zero on any failed judge. A closure that needs packages other than Mathlib stops at
# step 0 with the list of packages: that is a blocker to record, not a pass.
set -euo pipefail
OLDPWD_SRC=$(pwd); SRC=$(cd "$1" && pwd); WORK=$2; SOL=$3; CHAL=$4; shift 4; THMS=("$@")
# EXTRA tokens of the form @Module name further modules of the OUTSIDE project to copy and build with the
# closure (e.g. a family's second comparator challenge, so one closure can combine two frozen statements:
# target O family O4, run 2026-11-27T0628Z). They are frozen statements, never compared on this line.
OUTSIDE_MODS=""; _EX=""
for e in ${EXTRA:-}; do case "$e" in @*) OUTSIDE_MODS="$OUTSIDE_MODS ${e#@}" ;; *) _EX="$_EX $e" ;; esac; done
EXTRA="${_EX# }"
# Run 2026-12-10T0228Z (annex LIV): a closure that imports an outside-library module outside the solution's import
# closure (O101's `OAI.Analysis.MarkovType.ClassicalRenorming`) failed the build ("no such file": only the solution's
# closure is copied), unless the manifest line also named it as `@Module`. The program files' own imports now decide:
# every imported module that exists in the outside source tree is copied and built like an `@Module`.
# Run 2026-12-11T1028Z (annex LIV): this check looked only at the project root, so a closure importing a module kept
# under a `[[lean_lib]]` srcDir (Anthropic's `QLStatement.P04.Turing` is proof/QLStatement/P04/Turing.lean) was not
# copied unless the solution's closure happened to contain it: replay 48760885190 (A-lat-papers2to4) failed with
# "Machine4/DefsT.lean: bad import 'QLStatement.P04.Turing'". Look under every srcDir too, as step 0 does.
SRC_ROOTS="$SRC"
for sd in $( { sed -nE 's/^[[:space:]]*srcDir[[:space:]]*=[[:space:]]*"([^"]+)".*/\1/p' "$SRC/lakefile.toml" 2>/dev/null;
               sed -nE 's/.*srcDir[[:space:]]*:=[[:space:]]*"([^"]+)".*/\1/p' "$SRC/lakefile.lean" 2>/dev/null; } | sort -u); do
  SRC_ROOTS="$SRC_ROOTS $SRC/$sd"
done
for e in ${EXTRA:-}; do
  f="${e#*=}"; [ -f "$OLDPWD_SRC/$f" ] && f="$OLDPWD_SRC/$f"; [ -f "$f" ] || continue
  for m in $(sed -nE 's/^[[:space:]]*import[[:space:]]+([A-Za-z0-9_.]+).*/\1/p' "$f"); do
    for r in $SRC_ROOTS; do
      if [ -f "$r/${m//.//}.lean" ]; then
        case " $OUTSIDE_MODS " in *" $m "*) ;; *) OUTSIDE_MODS="$OUTSIDE_MODS $m" ;; esac; break
      fi
    done
  done
done
HERE=$(cd "$(dirname "$0")" && pwd)
export PATH="$HOME/.elan/bin:$PATH"
mkdir -p "$WORK"; WORK=$(cd "$WORK" && pwd)
TOOLCHAIN=$(cat "$SRC/lean-toolchain")
MATHLIB_REV=$(python3 -c "import json,sys; m=json.load(open(sys.argv[1])); print([p['rev'] for p in m['packages'] if p['name']=='mathlib'][0])" "$SRC/lake-manifest.json")
echo "== external replay: $SOL / $CHAL; toolchain $TOOLCHAIN; mathlib $MATHLIB_REV"
# Run 2026-12-16T0627Z (annex LIV; gate written by auditor run 2026-12-16T0228Z, `runs/2026-12-16T0228Z/pin/`): every
# judge below runs inside the outside project's toolchain and Mathlib, and Lake checks out any commit the upstream URL
# serves (fork pull-request heads included), so a modified `FermatLastTheorem` or `riemannZeta` would pass compare,
# closures and both kernels. Provenance first: official toolchain, Mathlib rev on upstream master (or off it by
# `lean-toolchain` only). Could-not-check fails too (a gate that cannot look must not pass). Leanchecker shards
# (LC_SHARD) skip it: their run's replay job checked the same pinned source.
if [ -z "${LC_SHARD:-}" ] && [ "${PIN_CHECK:-1}" = 1 ]; then
  pin_rc=0; bash "$HERE/mathlib_pin_check.sh" "$SRC" || pin_rc=$?   # (set -e: capture, do not exit here)
  case $pin_rc in
    0) ;;
    1) echo "FAIL: pin provenance (toolchain or Mathlib rev is not upstream; see the PIN CHECK lines above)"; exit 1 ;;
    *) echo "FAIL: pin provenance could not be checked (exit $pin_rc; network?)"; exit 1 ;;
  esac
fi

# 0. closure and its outside packages
# shellcheck disable=SC2086
python3 - "$SRC" "$WORK" "$SOL" "$CHAL" $OUTSIDE_MODS <<'PY'
import os, re, shutil, sys
src, dst, *mods = sys.argv[1:]
seen, ext, where = set(), set(), {}
# Modules resolve under the project root and under its lakefile's top-level `srcDir` (target R's
# editions keep their library in src/ and Challenge.lean at the root; run 2026-11-27T0628Z).
roots = [src]
lt = os.path.join(src, 'lakefile.toml')
if os.path.exists(lt):
    head = re.split(r'^\[', open(lt, encoding='utf-8').read(), maxsplit=1, flags=re.M)[0]
    sd = re.search(r'^srcDir\s*=\s*"([^"]+)"', head, flags=re.M)
    if sd: roots.append(os.path.join(src, sd.group(1)))
    # Run 2026-12-10T1228Z (annex LIV): every `[[lean_lib]]` may have its own srcDir. Anthropic's eth project keeps
    # its libraries in proof/<lib>/ (CountedRoute, NamesInOrder, Wrap, ...); with only the top-level srcDir read,
    # those roots were taken for packages: "BLOCKER: closure needs packages not found" (run 48555018190, A-eth).
    for sd in re.findall(r'^srcDir\s*=\s*"([^"]+)"', open(lt, encoding='utf-8').read(), flags=re.M):
        if os.path.join(src, sd) not in roots: roots.append(os.path.join(src, sd))
ll = os.path.join(src, 'lakefile.lean')
if os.path.exists(ll):
    for sd in re.findall(r'srcDir\s*:=\s*"([^"]+)"', open(ll, encoding='utf-8').read()):
        if os.path.join(src, sd) not in roots: roots.append(os.path.join(src, sd))
def go(m):
    if m in seen: return
    cands = [os.path.join(r, m.replace('.', '/') + '.lean') for r in roots]
    cands = [c for c in cands if os.path.exists(c)]
    if not cands:
        ext.add(m.split('.')[0]); return
    p = where[m] = cands[0]
    seen.add(m)
    for x in header_imports(open(p, encoding='utf-8').read()): go(x)
# Run 2026-12-20T0227Z (annex LIV): every line of a file that began with `import` was read as an import, so a
# docstring line "import of our choice frame access --" in OpenAI's BSD closure (25d68c071) became six "packages"
# and the replay stopped at step 0 (BLOCKER ['--', 'access', 'choice', 'frame', 'of', 'our'], run 50570988468).
# Imports are only in the header: read up to the first command, skipping comments (nested block comments too).
def header_imports(txt):
    # drop comments (block comments nest; doc comments are block comments), keep line structure
    buf, i, n, depth = [], 0, len(txt), 0
    while i < n:
        if txt.startswith('/-', i): depth += 1; i += 2; continue
        if depth and txt.startswith('-/', i): depth -= 1; i += 2; continue
        if depth: buf.append('\n' if txt[i] == '\n' else ' '); i += 1; continue
        if txt.startswith('--', i):
            k = txt.find('\n', i); i = n if k < 0 else k; continue
        buf.append(txt[i]); i += 1
    out = []
    for line in ''.join(buf).splitlines():
        t = line.strip()
        if not t or t in ('module', 'prelude'): continue
        mm = re.match(r'(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?(.*)', t)
        if not mm: break
        out += mm.group(1).split()
    return out
for m in mods: go(m)
bad = sorted(ext - {'Mathlib', 'Lean', 'Init', 'Std', 'Lake', 'Batteries', 'Aesop', 'Qq', 'Plausible', 'ProofWidgets', 'LeanSearchClient', 'ImportGraph'})  # Mathlib and its own dependencies
# Outside packages other than Mathlib (run 2026-11-27T0628Z, target O: OpenAI's quasi-RH closure imports
# PrimeNumberTheoremAnd and RellichKondrachov): each module root is matched to a package of the outside
# project's own lake-manifest.json (name compared without case, '-', '_', '«»'), and required at the
# manifest's pinned revision, so Lake builds exactly the imported modules from that source. Unmatched
# roots stay a BLOCKER.
import json
norm = lambda x: re.sub(r'[-_«»]', '', x).lower()
reqs, unmatched = [], []
try:
    pk = json.load(open(os.path.join(src, 'lake-manifest.json')))['packages']
except Exception:
    pk = []
for root in bad:
    hit = [p for p in pk if norm(p['name']) == norm(root) and p.get('url')]
    if hit:
        p = hit[0]
        reqs.append((p['name'].strip('«»'), p['url'], p['rev'], p.get('subDir') or ''))
    else:
        unmatched.append(root)
# A package may ship a library whose name differs from the package's (run 2026-12-02T0028Z: OpenAI's
# `OstmannComplete` imports `BernoulliRegular`, a `[[lean_lib]]` of package AINTLIB; matching by package
# name alone reported a BLOCKER, run 46020260308). For roots still unmatched, read each manifest package's
# lakefile at its pinned revision (blobless clone, only the lakefile fetched) and match its declared
# `lean_lib` names.
if unmatched:
    import subprocess
    scan = os.path.join(dst, '_pkgscan'); os.makedirs(scan, exist_ok=True)
    for p in pk:
        if not unmatched: break
        if not p.get('url') or norm(p['name']) == 'mathlib': continue
        d = os.path.join(scan, p['name'].strip('«»'))
        if not os.path.isdir(d):
            if subprocess.run(['git', 'clone', '-q', '--filter=blob:none', '--no-checkout', p['url'], d],
                              capture_output=True).returncode != 0: continue
        libs = set()
        for lf in ('lakefile.toml', 'lakefile.lean'):
            sub = (p.get('subDir') or '').strip('/')
            path = f"{sub}/{lf}" if sub else lf
            r = subprocess.run(['git', '-C', d, 'show', f"{p['rev']}:{path}"], capture_output=True, text=True)
            if r.returncode == 0:
                libs |= set(re.findall(r'\[\[lean_lib\]\]\s*name\s*=\s*"([^"]+)"', r.stdout))
                libs |= set(re.findall(r'lean_lib\s+«?([A-Za-z0-9_]+)»?', r.stdout))
        for root in list(unmatched):
            if root in libs:
                print(f'outside library {root} found as a lean_lib of package {p["name"]}')
                reqs.append((p['name'].strip('«»'), p['url'], p['rev'], p.get('subDir') or ''))
                unmatched.remove(root)
if unmatched:
    print('BLOCKER: closure needs packages not found in the outside manifest:', unmatched); sys.exit(3)
reqs = list(dict.fromkeys(reqs))
with open(os.path.join(dst, 'extra_requires.txt'), 'w') as fh:
    for r in reqs:
        fh.write('\t'.join(r) + '\n')
if reqs:
    print('outside packages required at their manifest revisions:', [r[0] for r in reqs])
for m in seen:
    rel = m.replace('.', '/') + '.lean'
    os.makedirs(os.path.dirname(os.path.join(dst, rel)), exist_ok=True)
    shutil.copy(where[m], os.path.join(dst, rel))
libs = sorted({m.split('.')[0] for m in seen})
open(os.path.join(dst, 'closure_modules.txt'), 'w').write('\n'.join(sorted(seen)) + '\n')
open(os.path.join(dst, 'closure_libs.txt'), 'w').write(' '.join(libs) + '\n')
print(f'closure: {len(seen)} modules, libraries {libs}')
PY
cd "$WORK"
echo "$TOOLCHAIN" > lean-toolchain
{
  echo 'name = "externalreplay"'
  echo 'defaultTargets = []'
  # The outside project's own Lean options (autoImplicit etc.), not ours: a proof written with
  # autoImplicit on fails to elaborate with it off (T2 run 45869342368: "Unknown identifier X"). PER LIBRARY as Lake applies them (run
  # 2026-12-20T0427Z: lakefile_conf.py; it fails the replay on any option construct it cannot convert). Its stderr
  # lines in the log name every option used.
  python3 "$HERE/lakefile_conf.py" "$SRC" .   # cwd is $WORK (which may be a relative path)
  # outside packages of the closure (extra_requires.txt, step 0), BEFORE mathlib: Lake gives the last
  # require's transitive versions precedence, and with Mathlib first `lake update` failed on mismatched
  # Batteries/Cli pins and Mathlib's cache (O-qrh run 45961206551)
  if [ -s extra_requires.txt ]; then
    while IFS=$'\t' read -r n u r d; do
      echo '[[require]]'; echo "name = \"$n\""; echo "git = \"$u\""; echo "rev = \"$r\""
      [ -z "$d" ] || echo "subDir = \"$d\""
    done < extra_requires.txt
  fi
  echo '[[require]]'
  echo 'name = "mathlib"'
  echo 'git = "https://github.com/leanprover-community/mathlib4.git"'
  echo "rev = \"$MATHLIB_REV\""
  # Lake builds a module with its package's options plus those of the LAST library whose roots or globs hold it.
  # First a fallback library per module root (lowest precedence; named apart from the outside libraries), then the
  # outside project's own libraries in its order with their options (outside_libs.toml, run 2026-12-20T0427Z).
  # Our own libraries (EXTRA: readings, closures) get every outside library option merged, as before this change.
  ours=$(for e in ${EXTRA:-}; do echo "${e%%=*}" | cut -d. -f1; done | sort -u)
  for l in $( { tr ' ' '\n' < closure_libs.txt; echo "$ours"; } | awk 'NF && !s[$0]++'); do
    if grep -qxF "$l" outside_lib_names.txt; then
      echo '[[lean_lib]]'; echo "name = \"replayRoot_$l\""; echo "roots = [\"$l\"]"
    else
      echo '[[lean_lib]]'; echo "name = \"$l\""
      if echo "$ours" | grep -qxF "$l" && ! tr " " "\n" < closure_libs.txt | grep -qxF "$l"; then cat our_lib_options.txt; fi
    fi
  done
  cat outside_libs.toml
} > lakefile.toml
# Red team of run 2026-12-17T0827Z (finding 3): an outside project's own options are copied above; one that skips the
# Lean kernel (debug.skipKernelTC in leanOptions or moreLeanArgs) would make the build's kernel check a no-op. Refuse.
if grep -qi 'skipKernelTC' lakefile.toml; then echo "FAIL: the outside project's Lean options skip the kernel (debug.skipKernelTC): $(grep -i skipKernelTC lakefile.toml)"; exit 1; fi
# A failing `lake update` used to end the job with no message (set -e; O-qrh run 45959143968, after the
# outside packages were added): print its log and name the step.
# Run 2026-12-11T1828Z (annex LIV): leanchecker shards 1 of 48826315115 failed both attempts on GitHub answering
# HTTP 403 to the clones of `lake update` (plausible, then mathlib4, 18:29Z-18:30Z), an infrastructure failure that
# cost the whole shard. Retry up to three times, 90 s and 180 s apart, before failing.
if [ ! -d .lake/packages/mathlib ]; then
  lu_ok=0
  for lu_try in 1 2 3; do
    if lake update > lake_update.log 2>&1; then lu_ok=1; break; fi
    echo "lake update attempt $lu_try failed: $(grep -m1 -E 'error|fatal' lake_update.log)"
    [ $lu_try -lt 3 ] && sleep $((90 * lu_try))
  done
  [ $lu_ok = 1 ] || {
    tail -60 lake_update.log; echo "FAIL: lake update (outside packages: $(cut -f1 extra_requires.txt 2>/dev/null | tr '\n' ' '))"; exit 1; }
fi
# Outside projects may patch their dependencies after resolution (OpenAI's release: lakefile `post_update`
# applies patches/<package>-lean4341.patch to each git dependency; without them three rellich-kondrachov
# modules fail to elaborate, O-qrh run 45966290931). Apply the same patches, recorded by hash. A patch changes
# only proof sources of a dependency: headline statements are compared with the challenge and axioms printed.
if [ -s extra_requires.txt ] && [ -d "$SRC/patches" ]; then
  while IFS=$'\t' read -r n _u _r _d; do
    for pf in "$SRC"/patches/"$n"-*.patch; do
      [ -f "$pf" ] || continue
      dir=".lake/packages/$n"
      if git -C "$dir" apply --check --reverse "$pf" 2>/dev/null; then
        echo "outside patch already applied: $(basename "$pf")"
      else
        git -C "$dir" apply "$pf" || { echo "FAIL: outside patch $(basename "$pf") does not apply to $n"; exit 1; }
        echo "outside patch applied: $(basename "$pf") sha256 $(sha256sum "$pf" | cut -c1-16)"
      fi
    done
  done < extra_requires.txt
fi
lake exe cache get > cache.log 2>&1 || true
# Run 2026-12-17T0827Z (annex LIV): a build directory that holds modules compiled with the Lean kernel skipped (marker
# .lake/build/.kernel_skipped, written by KERNEL_SKIP=1 runs, whose artifacts are named extks-build-*) must never feed
# a normal replay: Lake's trace does not record the gate's -D option, so those oleans would be reused as if checked.
# Outside KERNEL_SKIP=1 their build outputs are deleted here, so Lake compiles them again with the kernel.
if [ "${KERNEL_SKIP:-0}" != 1 ] && [ -s .lake/build/.kernel_skipped ]; then
  for km in $(cut -d" " -f1 .lake/build/.kernel_skipped | sort -u); do
    rel=${km//.//}
    n=$(find .lake/build -path "*/$rel.*" -type f | wc -l)
    find .lake/build -path "*/$rel.*" -type f -delete
    echo "replay: restored build held $km compiled with the Lean kernel skipped: deleted its $n build files (rebuilt with the kernel)"
  done
  rm -f .lake/build/.kernel_skipped
fi
if [ "${KERNEL_SKIP:-0}" = 1 ]; then
  [ "${COVERAGE_ONLY:-0}" != 1 ] || { echo "FAIL: KERNEL_SKIP=1 with COVERAGE_ONLY=1 (not supported)"; exit 1; }
  [ -n "${LC_SHARD:-}" ] || [ "${NANODA:-0}" = 1 ] || { echo "FAIL: KERNEL_SKIP=1 needs NANODA=1 (kernel-skipped modules are trusted only through nanoda)"; exit 1; }
fi

# leanchecker (step 4), as a function so that it can also run alone on a slice of the closure:
# Each leanchecker invocation re-imports the environment of every module it is given, so batching saves
# little; time is per module (S-egyptian on GitHub: ≈41 s/module; T1 Navier–Stokes ≈6.5 s/module). So
# batches (LC_BATCH, default 2) run LC_JOBS at a time (default: number of cores).
# Memory history: one process over a whole closure was OOM-killed at 4.5 GB in the session sandbox
# (58 modules); a T1 job in batches of 20 lost its runner (run 45890308119, no log). Two guards: every
# leanchecker process raises its own oom_score_adj to 1000, so under memory pressure the kernel kills it
# and not the runner; a batch that fails is replayed again one module per process, one at a time, and only
# a failure there fails the judge (a kernel error fails both ways; a memory kill only the batch).
# Run 2026-12-02T0628Z (annex LIV, LEDGER): four shard jobs (T1 shard 4 in run 45912270532; O-naimark 4,
# O-foulkes 4 in run 46812699078; O-classicalon 1 in run 46815193545) lost their runner 46-50 min into the
# leanchecker step with no log (logs HTTP 404), while their sibling shards passed in 6-15 min. The swap added
# to the shard jobs lets a process outgrow RAM without being OOM-killed, so the machine thrashes and the runner
# agent starves instead: oom_score_adj alone never fires. Two more guards turn that silent loss into a named
# failure with a log: every leanchecker process runs under `timeout` (LC_TIMEOUT seconds, default 1800), and a
# watchdog kills the largest leanchecker process when MemAvailable falls below LC_MIN_AVAIL_MB (default 1200),
# naming the batches that were running. A killed batch is retried one module at a time as before, and a
# module that still fails (kernel error, timeout 124 or kill 137) fails the judge: nothing is passed that
# leanchecker did not finish.
# Run 2026-12-16T1827Z (annex LIV): memory headroom for the watchdogs below. With REPLAY_CGROUP set (the workflow puts
# the step into a memory cgroup capped below RAM, scripts/external/build_cgroup.sh), the headroom is the smaller of the
# machine's MemAvailable and the cgroup's memory.max minus its anonymous memory (file pages are reclaimable), so the
# pause and kill thresholds act at the cap, not only when the whole machine is short.
mem_avail_mb() {
  local m c mx an
  m=$(awk '/^MemAvailable:/{print int($2 / 1024)}' "${MEMINFO:-/proc/meminfo}" 2>/dev/null) || m=999999
  [ -n "$m" ] || m=999999
  c=${REPLAY_CGROUP:-}
  if [ -n "$c" ] && [ -r "$c/memory.max" ] && [ -r "$c/memory.stat" ]; then
    mx=$(cat "$c/memory.max" 2>/dev/null); an=$(awk '$1 == "anon" {print $2}' "$c/memory.stat" 2>/dev/null)
    if [ "$mx" != max ] && [ -n "$mx" ] && [ -n "$an" ]; then
      c=$(( (mx - an) / 1048576 )); [ "$c" -lt "$m" ] && m=$c
    fi
  fi
  echo "$m"
}
# Run 2026-12-17T1227Z (annex LIV): O-fourexp shards 3, 6 and 8 of run 50013734008 each lost the FIRST module of the
# one-at-a-time retry with exit 137 after 60-100 s and no watchdog line (BaseTransport, PPSpec, CellArch), and the
# watchdog then counted TWO leanchecker processes during the next module's retry, which runs alone by construction,
# and killed it as "parallel" (DOrdinary at 6.3 GB, MixedAssembly, DSequence): the 137 had ended `timeout` (or
# `lake`), not the leanchecker below it, which kept running with its memory. `timeout` makes itself a process-group
# leader, so after any non-zero exit the rest of that group is now killed and waited for, named in the log, and the
# cgroup's memory.events (oom_kill count) is printed, so a 137 says whether the kernel's OOM killer fired.
# Test: scripts/external/lc_run_test.sh.
lc_run() { # modules... : one leanchecker process, OOM-preferred, under timeout (LC_RUN_TIMEOUT if set, else LC_TIMEOUT)
  local p rc=0 left i
  bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec timeout -k 30 "$0" lake env leanchecker "$@"' "${LC_RUN_TIMEOUT:-$LC_TIMEOUT}" "$@" & p=$!
  wait "$p" || rc=$?
  if [ "$rc" != 0 ]; then
    left=$(g=$(pgrep -d, -g "$p" 2>/dev/null) && ps -o pid=,stat=,comm=,rss= -p "$g" 2>/dev/null | awk '$2 !~ /^Z/ {printf "%s %s %d MB; ", $1, $3, $4 / 1024}') || left=""
    if [ -n "$left" ]; then
      echo "leanchecker: exit $rc left processes of its group $p running: ${left}killing them" >&2
      kill -9 -- "-$p" 2>/dev/null || true
      for i in $(seq 1 30); do
        if ps -o stat= -p "$(pgrep -d, -g "$p" 2>/dev/null || echo 0)" 2>/dev/null | grep -qv '^Z'; then sleep 1; else break; fi
      done
    fi
    if [ -n "${REPLAY_CGROUP:-}" ] && [ -r "$REPLAY_CGROUP/memory.events" ]; then
      echo "leanchecker: exit $rc; cgroup memory.events: $(tr '\n' ' ' < "$REPLAY_CGROUP/memory.events")" >&2
    fi
  fi
  return "$rc"
}
lean_diag_error() { # log file: true if it holds a Lean error diagnostic (not merely the word "error" in a name)
  grep -Eq '(^|: )error(\([^)]*\))?:' "$1"
}
lc_light_first() { # modules... : the same modules (duplicates dropped), smallest .olean under ./.lake/build first;
  # a module whose .olean is not found sorts as size 0 (first), keeping its relative order (stable sort)
  local m f
  for m in "$@"; do
    f=".lake/build/lib/lean/${m//.//}.olean"
    printf '%s %s\n' "$(stat -c %s "$f" 2>/dev/null || echo 0)" "$m"
  done | awk '!seen[$2]++' | sort -n -s -k1,1 | awk '{print $2}'
}
run_leanchecker() {
  LC_BATCH=${LC_BATCH:-2}
  LC_JOBS=${LC_JOBS:-$(nproc)}
  LC_TIMEOUT=${LC_TIMEOUT:-1800}
  LC_MIN_AVAIL_MB=${LC_MIN_AVAIL_MB:-1200}
  LC_MAX_SWAP_MB=${LC_MAX_SWAP_MB:-2000}
  ALL_MODS="$*"
  # Run 2026-12-09T1228Z (annex LIV): O-ostmann-complete's shards (803 modules each, job 148174559797) timed out
  # in the first attempt at 346/803 and the second attempt started again from module 1, while the first
  # attempt's leanchecker processes were still running (the step timeout does not kill them: the second
  # attempt's log counted "905/803 modules" with three batches running at LC_JOBS=1). The workflow now kills
  # the orphans before the second attempt, and with LC_RESUME=1 the modules that the first attempt finished
  # without failure (in lc_done.txt, not in lc_failed_batches.txt) are not checked again: every module is
  # still checked to completion once, by the same command; batches cut off mid-run are not in lc_done.txt.
  if [ "${LC_RESUME:-0}" = 1 ] && [ -s lc_done.txt ]; then
    tr ' ' '\n' < lc_done.txt | grep -v '^$' | sort -u > lc_done_mods.txt
    tr ' ' '\n' < lc_failed_batches.txt 2>/dev/null | grep -v '^$' | sort -u > lc_failed_mods.txt || : > lc_failed_mods.txt
    comm -23 lc_done_mods.txt lc_failed_mods.txt > lc_passed_mods.txt
    before=$(printf '%s\n' $ALL_MODS | wc -l)
    ALL_MODS=$(printf '%s\n' $ALL_MODS | grep -vxF -f lc_passed_mods.txt || true)
    echo "leanchecker: resuming: $((before - $(printf '%s\n' $ALL_MODS | grep -c . || true))) of $before modules passed in the first attempt; checking the other $(printf '%s\n' $ALL_MODS | grep -c . || true)"
    cat lc_passed_mods.txt > lc_passed_first_attempt.txt
    # Run 2026-12-16T1627Z (annex LIV): O-tracelower shard 2 (job 153316309601) lost `OAI.Probability.TraceReconstruction`
    # three times to the 1800 s timeout (first-attempt retry, second-attempt batch, second-attempt retry), each time
    # alone at 12-14 GB with 10-11 GB of swap, never rejected: the second attempt spent half its 110 minutes repeating
    # the batch that had already failed. Modules that failed in the first attempt now go straight to the one-at-a-time
    # retry, which runs under LC_RETRY_TIMEOUT (the workflow's second attempt sets it longer). Same check, same
    # command; only the time limit of a module that runs alone changes. A module that still fails fails the judge.
    LC_PREV_FAILED=$(printf '%s\n' $ALL_MODS | grep -xF -f lc_failed_mods.txt || true)
    ALL_MODS=$(printf '%s\n' $ALL_MODS | grep -vxF -f lc_failed_mods.txt || true)
    [ -z "$LC_PREV_FAILED" ] || echo "leanchecker: straight to the single-module retry (failed in the first attempt): $(echo $LC_PREV_FAILED)"
  fi
  LC_TOTAL=$(printf '%s\n' $ALL_MODS | grep -c . || true)
  mkdir -p lc_logs lc_running; : > lc_failed_batches.txt; : > lc_done.txt; rm -f lc_running/*
  LC_RETRY_LIST="${LC_PREV_FAILED:-}"
  lc_batch() {
    local log="lc_logs/$1.log" t0=$SECONDS rc=0
    echo "$*" > "lc_running/$1"
    lc_run "$@" > "$log" 2>&1 || rc=$?
    rm -f "lc_running/$1"
    if [ "$rc" != 0 ]; then
      echo "exit $rc on batch: $*" >> "$log"; echo "$*" >> lc_failed_batches.txt
      echo "leanchecker: batch [$*] exit $rc after $((SECONDS - t0)) s$( [ "$rc" = 124 ] && echo ' (timeout)')$( [ "$rc" = 137 ] && echo ' (killed: memory watchdog or OOM)')"
    fi
    echo "$*" >> lc_done.txt
    echo "leanchecker: $(wc -w < lc_done.txt)/$LC_TOTAL modules; $(free -m | awk '/^Mem:/{print "mem used " $3 " MB of " $2}'); batch [$*] $((SECONDS - t0)) s"
  }
  lc_watchdog() {
    local n=0 avail pid
    while sleep 10; do
      n=$((n + 1))
      avail=$(mem_avail_mb) || avail=999999
      if [ $((n % 30)) = 0 ]; then
        echo "leanchecker heartbeat: MemAvailable ${avail} MB; swap used $(free -m | awk '/^Swap:/{print $3}') MB; running: $(cat lc_running/* 2>/dev/null | tr '\n' ';')"
      fi
      # Run 2026-12-09T1028Z (auditor proposal, annex LIV): T2-zeta23 shard 4 lost its runner twice (jobs
      # 145282720704 and 148206796566) with two heavy batches in parallel and 5-11 GB of swap in use while
      # MemAvailable stayed above LC_MIN_AVAIL_MB until the end. Swap in use while several leanchecker processes
      # run means the parallel phase has outgrown RAM: kill the largest, so its batch goes to the one-at-a-time
      # retry (where swap is allowed, since nothing else competes for RAM).
      swap=$(free -m | awk '/^Swap:/{print $3}') || swap=0
      # Run 2026-12-17T1227Z: count live processes only; a killed leanchecker whose parent died too stays a zombie
      # until a subreaper collects it (seen on the hosted runner), and counting it made a lone retry look parallel.
      nlc=$(ps -C leanchecker -o stat= 2>/dev/null | grep -vc '^Z') || nlc=0
      # Run 2026-12-16T2027Z (annex LIV): a leanchecker process running ALONE (the one-at-a-time retry, or the last
      # batch) is no longer killed for low MemAvailable while swap is free: the retry exists to let it swap, but this
      # watchdog kept running through the retries and killed it at the first pressure, and under the memory cgroup
      # (build_cgroup.sh) the headroom reads near zero at the cap by design. The build watchdog had the same flaw
      # (O-schanuel 49797288389); test: scripts/external/build_watchdog_test.sh.
      swapfree=$(free -m | awk '/^Swap:/{print $4}') || swapfree=0
      lowmem=0
      if [ "$avail" -lt "$LC_MIN_AVAIL_MB" ] && { [ "$nlc" -gt 1 ] || [ "${swapfree:-0}" -le "${LC_MIN_SWAP_FREE_MB:-1500}" ]; }; then lowmem=1; fi
      if [ "$lowmem" = 1 ] || { [ "$nlc" -gt 1 ] && [ "${swap:-0}" -gt "$LC_MAX_SWAP_MB" ]; }; then
        pid=$(ps -C leanchecker -o pid=,rss= --sort=-rss 2>/dev/null | awk 'NR == 1 {print $1}') || pid=""
        if [ -n "$pid" ]; then
          echo "leanchecker watchdog: MemAvailable ${avail} MB (min ${LC_MIN_AVAIL_MB}), swap used ${swap} MB with ${nlc} leanchecker processes (max ${LC_MAX_SWAP_MB} when parallel): killing pid $pid (rss $(ps -o rss= -p "$pid" 2>/dev/null) kB); running: $(cat lc_running/* 2>/dev/null | tr '\n' ';')"
          kill -9 "$pid" 2>/dev/null || true
          sleep 5
        fi
      fi
    done
  }
  export -f lc_batch lc_run; export LC_TOTAL LC_TIMEOUT
  lc_watchdog & LC_WD=$!
  [ "$LC_TOTAL" = 0 ] || printf '%s\n' $ALL_MODS | xargs -n "$LC_BATCH" -P "$LC_JOBS" bash -c 'lc_batch "$@"' _ || true
  LC_FAIL=0; LC_RETRIED=0
  # Run 2026-12-17T1827Z (annex LIV): the second attempts of O-fourexp (run 50088862016) retried each shard's failed
  # modules one at a time in list order; in shards 5, 8, 9, 11 and 12 the first heavy module used its whole 90 minutes
  # alone (exit 124, oom_kill 0, 3-12 GB of swap) and the step's 110-minute limit then cut off the rest unchecked and
  # unnamed (shard 11 named no module at all). Retry the smallest .olean first, so the light modules are checked before
  # a heavy one can use up the step, and print the order, so a cut-off log still names what was never reached.
  # Same check, same command, same time limits; only the order of the retries changes.
  LC_RETRY_ORDER=$(lc_light_first $(cat lc_failed_batches.txt) $LC_RETRY_LIST)
  [ -z "$LC_RETRY_ORDER" ] || echo "leanchecker: one-at-a-time retry order (smallest .olean first; a module not reported below was never reached): $(echo $LC_RETRY_ORDER)"
  for m in $LC_RETRY_ORDER; do
    LC_RETRIED=$((LC_RETRIED + 1))
    echo "$m" > "lc_running/$m"
    rc=0; LC_RUN_TIMEOUT=${LC_RETRY_TIMEOUT:-$LC_TIMEOUT} lc_run "$m" > "lc_logs/retry_$m.log" 2>&1 || rc=$?
    rm -f "lc_running/$m"
    if [ "$rc" != 0 ]; then
      echo "FAIL module: $m (exit $rc$( [ "$rc" = 124 ] && echo ', timeout')$( [ "$rc" = 137 ] && echo ', killed: memory watchdog or OOM'))"
      tail -5 "lc_logs/retry_$m.log"; LC_FAIL=$((LC_FAIL + 1))
    else
      # run 2026-12-19T1427Z (annex LIV): the order line says "a module not reported below was never reached", but a
      # pass printed nothing, so a cut-off log could not tell a passed module from an unreached one (lc_cover.py)
      echo "PASS module: $m (single-module retry)"
    fi
  done
  kill "$LC_WD" 2>/dev/null || true
  cat lc_logs/*.log > leanchecker.log
  [ "$(wc -w < lc_done.txt)" = "$LC_TOTAL" ] || { echo "FAIL: leanchecker ran $(wc -w < lc_done.txt) of $LC_TOTAL modules"; exit 1; }
  [ "$LC_FAIL" = 0 ] || { echo "FAIL: leanchecker ($LC_FAIL modules)"; exit 1; }
  echo "leanchecker: replayed $LC_TOTAL modules, batches of $LC_BATCH, $LC_JOBS at a time ($LC_RETRIED re-run singly after a batch failure): OK"
}

# Run 2026-12-04T1628Z (annex LIV): the replay job of O-maxcut-b (run 47363858563) lost its runner 55 min in ("The
# hosted runner lost communication with the server", log BlobNotFound), the same silent loss the leanchecker shards
# showed under swap thrash (run 2026-12-02T0628Z), while each of its 26 program modules elaborates here in under a
# minute with no memory above the Mathlib import. A lost runner leaves no log, so nothing named the cause. The build
# phase (closure build, comparison, the program's modules and their axioms) now runs under the same kind of guard as
# leanchecker: a watchdog prints MemAvailable, swap and the largest lean processes every two minutes, and kills the
# largest lean process when MemAvailable falls below BUILD_MIN_AVAIL_MB (default 1000), so a thrash becomes a named
# failure with a log; a build that failed after such a kill is retried once (Lake resumes from what is built).
# Run 2026-12-16T0427Z (annex LIV): O-schanuel (run 49685731874, 5,985 modules) failed "FAIL: build" after 3 h 48 min
# and 17 watchdog kills: OpenAI's transcendence modules need 5-14 GB each, Lake elaborates four at once on the 16 GB
# runner, and killing the largest only made Lake start it again next to the same neighbours (the retry was killed
# 8 times in 6 minutes). O-vojta and O-cfourexp lost their runners the same night. Killing throws away the work of
# the process that was furthest along. Now the watchdog first PAUSES (SIGSTOP) every running lean process but the
# largest, so the largest finishes alone while the paused ones' pages go to swap; paused processes are resumed one
# at a time when MemAvailable is back above BUILD_RESUME_AVAIL_MB (default 4000) or no lean process is running. It
# kills only when a single running lean process is short of memory and swap is nearly full (free swap below
# BUILD_MIN_SWAP_FREE_MB, default 1500): first the largest PAUSED one (if any), else the running one (the old
# behaviour, which the retry in guarded_build covers). Nothing is skipped: every module is
# still built and checked; only the order in which Lake's processes run changes.
# Run 2026-12-16T1227Z (annex LIV): heartbeat and kill lines name the module (the .lean argument of the process)
# instead of the last argument (always --json), so a module too large for the runner can be named from the log.
# Run 2026-12-17T0027Z (annex LIV): this function runs in a background subshell of a `set -euo pipefail` script, so
# any unguarded command that returns non-zero ends it SILENTLY. `paused=$(for q in ...; do [ -d /proc/$q ] && echo
# $q; done)` returned 1 whenever the LAST pid in build_watchdog_paused.txt was gone (a pid this watchdog had just
# killed, which the kill branch never removed from the file, or one that finished): the watchdog died at once, the
# lean processes it had paused (SIGSTOP) were never resumed, and Lake waited on them until the 320-minute step
# timeout. Run 49873516608: O-fourexp, O-padicschanuel and O-schdiff each fell silent right after their last kill
# (20:03Z, 19:51Z, 20:55Z) and timed out four hours later with "closure build: not built". Now every loop test is an
# `if`, the kill branch drops the killed pid from the paused list, and an EXIT trap resumes paused processes however
# the watchdog ends. Test: scripts/external/build_watchdog_test.sh runs the watchdog under `set -euo pipefail`.
build_watchdog() {
  local n=0 avail pid running paused swapfree
  : > build_watchdog_paused.txt
  # never leave a paused process behind: Lake would wait for it forever (EXIT covers an unexpected end too)
  trap 'for q in $(cat build_watchdog_paused.txt 2>/dev/null); do kill -CONT "$q" 2>/dev/null || true; done' EXIT
  trap 'exit 0' TERM INT
  while sleep 10; do
    n=$((n + 1))
    avail=$(mem_avail_mb) || avail=999999
    # running = lean processes not stopped (state T), largest RSS first; paused = the ones this watchdog stopped
    # (gate scripts waiting for a slot are bash processes named lean whose arguments name .lean_gate: not counted)
    running=$(ps -C lean -o pid=,rss=,stat=,args= --sort=-rss 2>/dev/null | awk '$3 !~ /^[TZ]/ && $0 !~ /[.]lean_gate[/]/ {print $1}') || running=""
    paused=$(for q in $(cat build_watchdog_paused.txt 2>/dev/null); do if [ -d "/proc/$q" ]; then echo "$q"; fi; done) || paused=""
    printf '%s\n' $paused > build_watchdog_paused.txt
    if [ $((n % 12)) = 0 ]; then
      echo "replay heartbeat $(date -u +%H:%M:%S): MemAvailable ${avail} MB; swap used $(free -m | awk '/^Swap:/{print $3}') MB; lean: $(ps -C lean -o rss=,stat=,args= --sort=-rss 2>/dev/null | head -4 | awk '{m = $NF; for (i = 3; i <= NF; i++) if ($i ~ /[.]lean$/) { m = $i; n = split(m, a, "/"); m = (n > 2 ? a[n-2] "/" : "") (n > 1 ? a[n-1] "/" : "") a[n] }; printf "%d MB %s %s; ", $1 / 1024, $2, m}') paused: $(echo $paused | wc -w)"
    fi
    if [ "$avail" -lt "${BUILD_MIN_AVAIL_MB:-1000}" ]; then
      # from the first pressure on, Lake may start only one new lean process at a time (see setup_lean_gate)
      [ -f .lean_gate/slots_max ] && [ "$(cat .lean_gate/slots_max)" != 1 ] && { echo 1 > .lean_gate/slots_max; echo "replay watchdog: lean gate lowered to one slot"; }
      if [ "$(echo $running | wc -w)" -gt 1 ]; then
        for pid in $(echo $running | cut -d' ' -f2-); do
          kill -STOP "$pid" 2>/dev/null && echo "$pid" >> build_watchdog_paused.txt
        done
        echo "replay watchdog: MemAvailable ${avail} MB < ${BUILD_MIN_AVAIL_MB:-1000} MB: paused lean $(echo $running | cut -d' ' -f2-) so that $(echo $running | cut -d' ' -f1) runs alone"
        sleep 5; continue
      fi
      # nothing running (the largest finished, or Lake is waiting on a paused process): resume one, even under pressure
      if [ -z "$running" ] && [ -n "$paused" ]; then
        pid=$(echo $paused | cut -d' ' -f1); kill -CONT "$pid" 2>/dev/null || true
        grep -v "^$pid\$" build_watchdog_paused.txt > build_watchdog_paused.tmp || true; mv build_watchdog_paused.tmp build_watchdog_paused.txt
        echo "replay watchdog: MemAvailable ${avail} MB, no lean running: resumed lean pid $pid ($(echo $paused | wc -w) were paused)"
        sleep 20; continue
      fi
      # paused processes are what the kernel swaps out first; kill one only when swap itself is nearly full.
      # Run 2026-12-16T2027Z (annex LIV): the same holds for a lean process running ALONE. The test used to be
      # `[ -n "$paused" ] && swap free`, so a lone process was killed at the first pressure whatever the swap:
      # O-schanuel 49797288389 reached module 12905 of 12924 and then lost eight kills of four modules that need
      # 14.1-14.5 GB each (PPOmegaAction, PPProjective, MixedLog, Fiber), every one alone, with 16-19 GB of the
      # 20 GB swap free; the same run's ChartModel (14.3 GB) finished at the same pressure because a paused
      # neighbour happened to exist. Under the memory cgroup (build_cgroup.sh) the headroom reads near zero at
      # the cap by design, so every module above the cap would be killed. Now: alone or not, swap first; kill
      # only when free swap is below BUILD_MIN_SWAP_FREE_MB.
      swapfree=$(free -m | awk '/^Swap:/{print $4}') || swapfree=0
      if [ "${swapfree:-0}" -gt "${BUILD_MIN_SWAP_FREE_MB:-1500}" ]; then
        if [ -n "$paused" ]; then
          [ $((n % 6)) = 0 ] && echo "replay watchdog: MemAvailable ${avail} MB, swap free ${swapfree} MB: $(echo $paused | wc -w) paused, one running; waiting for the kernel to swap the paused ones out"
        else
          [ $((n % 6)) = 0 ] && echo "replay watchdog: MemAvailable ${avail} MB, swap free ${swapfree} MB: one lean running alone ($(ps -o rss=,args= -p "$(echo $running | cut -d' ' -f1)" 2>/dev/null | awk '{m = $NF; for (i = 2; i <= NF; i++) if ($i ~ /[.]lean$/) { m = $i; n = split(m, a, "/"); m = (n > 2 ? a[n-2] "/" : "") (n > 1 ? a[n-1] "/" : "") a[n] }; printf "%d MB %s", $1 / 1024, m}')); letting it swap, no kill"
        fi
        continue
      fi
      pid=""
      [ -n "$paused" ] && pid=$(for q in $paused; do echo "$q $(ps -o rss= -p "$q" 2>/dev/null || echo 0)"; done | sort -k2 -n -r | awk 'NR == 1 {print $1}')
      [ -n "$pid" ] || pid=$(echo $running | cut -d' ' -f1)
      if [ -n "$pid" ]; then
        echo "replay watchdog: MemAvailable ${avail} MB < ${BUILD_MIN_AVAIL_MB:-1000} MB: killing lean pid $pid ($(ps -o rss=,args= -p "$pid" 2>/dev/null | awk '{m = $NF; for (i = 2; i <= NF; i++) if ($i ~ /[.]lean$/) { m = $i; n = split(m, a, "/"); m = (n > 2 ? a[n-2] "/" : "") (n > 1 ? a[n-1] "/" : "") a[n] }; printf "%d MB %s", $1 / 1024, m}'))"
        echo "$pid" >> build_watchdog_kills.txt
        kill -9 "$pid" 2>/dev/null || true
        kill -CONT "$pid" 2>/dev/null || true   # a stopped process dies on SIGKILL too; CONT is harmless
        grep -v "^$pid\$" build_watchdog_paused.txt > build_watchdog_paused.tmp || true; mv build_watchdog_paused.tmp build_watchdog_paused.txt
        sleep 5
      fi
    elif [ -n "$paused" ] && { [ "$avail" -gt "${BUILD_RESUME_AVAIL_MB:-4000}" ] || [ -z "$running" ]; }; then
      pid=$(echo $paused | cut -d' ' -f1)
      kill -CONT "$pid" 2>/dev/null || true
      grep -v "^$pid\$" build_watchdog_paused.txt > build_watchdog_paused.tmp || true; mv build_watchdog_paused.tmp build_watchdog_paused.txt
      echo "replay watchdog: MemAvailable ${avail} MB: resumed lean pid $pid ($(echo $paused | wc -w) were paused)"
      sleep 20   # let it page back in before judging memory again
    fi
  done
}
# Run 2026-12-16T0427Z, continued: pausing was not enough. The re-dispatched O-schanuel (49720307510) paused three
# processes, then killed one when swap filled, and Lake at once started the next module (pid 3657) next to the 10 GB
# one; the runner was lost 16 minutes in. Lake has no job-count option and ignores taskset (tested: still nproc
# processes), but it takes the compiler from `$LEAN --print-prefix` when LAKE_OVERRIDE_LEAN=true. setup_lean_gate
# makes a copy of the toolchain prefix whose bin/lean waits for one of .lean_gate/slots_max slot locks (default
# nproc, so an unpressured build is unchanged) and then execs the real lean holding the lock. The watchdog lowers
# the slots to one at the first memory pressure, and the retry after a kill runs with one slot. Tested locally
# (4 independent modules: 2 at a time without the gate's limit, 1 at a time with slots_max = 1, same result).
# Run 2026-12-17T0827Z (annex LIV): the one-kernel route for validation/kernel_heavy.txt lines (KERNEL_SKIP=1, external.yml
# input kernel_skip, job name "replay-nanoda-only (NAME)"). Single declarations of some outside modules need more than
# 34 GB in the official Lean kernel (runs/2026-12-17T0627Z/kernel/), so those lines can never build on a 16 GB runner.
# With KERNEL_SKIP=1 the gate compiles a module of the OUTSIDE closure (never the challenge module, never the program's
# own Readings/Closure modules) with -Ddebug.skipKernelTC=true when (a) it is named in KERNEL_SKIP_MODULES, or (b) its
# lean process, run with the kernel, passes KERNEL_SKIP_MEM_MB of resident + swapped memory (default 18000: the largest
# module that finished with the kernel on these lines, ChartModel, needed 14.3 GB); then it is killed and recompiled
# with the kernel skipped. Every such module is written to .lean_gate/kskip_done and then to .lake/build/.kernel_skipped,
# and the rest of this script trusts it only through nanoda: nanoda must check EVERY declaration of it (after a planted
# control shows that this build really skips the kernel and that nanoda rejects an ill-typed declaration), leanchecker
# leaves it out (it would need the same memory), and the line ends "PASSED-NANODA-ONLY", never "PASSED".
setup_lean_gate() {
  local realp g
  realp=$(lean --print-prefix 2>/dev/null) || { echo "replay: lean gate not set up (no lean --print-prefix)"; return 0; }
  g="$PWD/.lean_gate"; rm -rf "$g"; mkdir -p "$g/bin" "$g/slots"
  for e in "$realp"/*; do [ "$(basename "$e")" = bin ] || ln -s "$e" "$g/"; done
  for b in "$realp"/bin/*; do [ "$(basename "$b")" = lean ] || ln -s "$b" "$g/bin/"; done
  echo "${BUILD_SLOTS:-$(nproc)}" > "$g/slots_max"
  echo "$realp" > "$g/realp"; echo "$PWD" > "$g/root"; : > "$g/kskip_done"
  # Red team of run 2026-12-17T0827Z (finding 4): a leanchecker shard never compiles with the kernel skipped (a module
  # skipped there would be checked by no nanoda); it only leaves out the modules the replay job's marker names.
  if [ "${KERNEL_SKIP:-0}" = 1 ] && [ -z "${LC_SHARD:-}" ]; then
    grep -vxF "$CHAL" closure_modules.txt > "$g/kskip_candidates" || : > "$g/kskip_candidates"
    printf '%s\n' ${KERNEL_SKIP_MODULES:-} > "$g/kskip_modules"
    echo "${KERNEL_SKIP_MEM_MB:-18000}" > "$g/kskip_mem_mb"
    echo on > "$g/kskip_on"
    echo "replay: KERNEL_SKIP=1: the Lean kernel is skipped for the named outside modules [$(echo ${KERNEL_SKIP_MODULES:-none})] and for any outside module whose lean passes $(cat "$g/kskip_mem_mb") MB; such modules are checked by nanoda only"
  fi
  cat > "$g/bin/lean" <<'GATE'
#!/usr/bin/env bash
g="$(cd "$(dirname "$0")/.." && pwd)"
realp=$(cat "$g/realp")
[ "$1" = "--print-prefix" ] && { echo "$g"; exit 0; }
got=""
while [ -z "$got" ]; do
  max=$(cat "$g/slots_max" 2>/dev/null || echo 1)
  for i in $(seq 1 "$max"); do
    exec {fd}>"$g/slots/$i"
    if flock -n "$fd"; then got=1; break; fi
    exec {fd}>&-
  done
  [ -n "$got" ] || sleep 2
done
mod=""
if [ -f "$g/kskip_on" ]; then
  f=""; for a in "$@"; do case "$a" in *.lean) f=$a ;; esac; done
  if [ -n "$f" ]; then
    rel=$(realpath -m --relative-to="$(cat "$g/root")" "$f" 2>/dev/null) || rel=""
    mod=${rel%.lean}; mod=${mod//\//.}
    grep -qxF "$mod" "$g/kskip_candidates" 2>/dev/null || mod=""
  fi
fi
[ -n "$mod" ] || exec "$realp/bin/lean" "$@"
if grep -qxF "$mod" "$g/kskip_modules" 2>/dev/null; then
  echo "$mod named" >> "$g/kskip_done"
  exec "$realp/bin/lean" -Ddebug.skipKernelTC=true "$@"
fi
lim=$(cat "$g/kskip_mem_mb"); t=$(mktemp -d); killed=0; m=0
"$realp/bin/lean" "$@" > "$t/out" 2> "$t/err" &
pid=$!
while kill -0 "$pid" 2>/dev/null; do
  m=$(awk '/^VmRSS:|^VmSwap:/ {s += $2} END {print int(s / 1024)}' "/proc/$pid/status" 2>/dev/null) || m=0
  if [ "${m:-0}" -gt "$lim" ]; then kill -9 "$pid" 2>/dev/null; kill -CONT "$pid" 2>/dev/null; killed=1; break; fi
  sleep 2
done
wait "$pid"; rc=$?
if [ "$killed" = 1 ]; then
  rm -rf "$t"; echo "$mod adaptive ${m}MB" >> "$g/kskip_done"
  exec "$realp/bin/lean" -Ddebug.skipKernelTC=true "$@"
fi
cat "$t/out"; cat "$t/err" >&2; rm -rf "$t"; exit "$rc"
GATE
  chmod +x "$g/bin/lean"
  export LAKE_OVERRIDE_LEAN=true LEAN="$g/bin/lean"
  echo "replay: lean gate set up ($(cat "$g/slots_max") slots; the watchdog lowers it to 1 under memory pressure)"
}
# The modules this build compiled with the Lean kernel skipped (KERNEL_SKIP=1 only), kept in the build directory so
# the leanchecker shards of the same run (which restore it) leave them out too.
record_kernel_skipped() {
  [ -s .lean_gate/kskip_done ] || return 0
  mkdir -p .lake/build
  cat .lean_gate/kskip_done >> .lake/build/.kernel_skipped
  sort -u -o .lake/build/.kernel_skipped .lake/build/.kernel_skipped
  : > .lean_gate/kskip_done
}
kernel_skipped_modules() { [ -s .lake/build/.kernel_skipped ] && cut -d' ' -f1 .lake/build/.kernel_skipped | sort -u; return 0; }
guarded_build() { # log target... : lake build, retried once (with one lean slot) when the watchdog killed a lean process
  local log=$1; shift
  [ -n "${LEAN:-}" ] || setup_lean_gate
  if lake build "$@" > "$log" 2>&1; then record_kernel_skipped; return 0; fi
  record_kernel_skipped
  if [ -s build_watchdog_kills.txt ]; then
    echo "replay: build of $* failed after a watchdog kill; retrying once with one lean slot (Lake resumes)"; : > build_watchdog_kills.txt
    [ -f .lean_gate/slots_max ] && echo 1 > .lean_gate/slots_max
    if lake build "$@" > "$log" 2>&1; then record_kernel_skipped; return 0; fi
    record_kernel_skipped
  fi
  return 1
}
# Run 2026-12-04T1628Z, continued: the shard jobs rebuild the closure when the replay job left no artifact (its runner
# was lost), and shard 4 of run 47363858563 lost its runner the same way 53 min in, while shard 3's monitor showed
# one lean process at 11 GB RSS and 1.2-2.2 GB of swap in use during that build: two such modules elaborating at
# once exceed the 16 GB runner. The shard build is guarded the same way.
# Shard mode (LC_SHARD=k/n, Alexander 2026-11-26: "shard leanchecker over several GitHub jobs"): rebuild
# (a no-op on the build directory restored from the replay job), then leanchecker on modules number
# k, k+n, k+2n, ... of the closure (plus the program's extra modules), and stop. Compare, axioms and nanoda
# are the replay job's; a shard only adds the second kernel's replay of its slice.
if [ -n "${LC_SHARD:-}" ]; then
  k=${LC_SHARD%/*}; n=${LC_SHARD#*/}
  for e in ${EXTRA:-}; do
    mod=${e%%=*}; file=${e#*=}; rel=${mod//.//}.lean
    mkdir -p "$(dirname "$rel")"; cp "$OLDPWD_SRC/$file" "$rel" 2>/dev/null || cp "$file" "$rel"
  done
  ALL=$(cat closure_modules.txt; for e in ${EXTRA:-}; do echo "${e%%=*}"; done)
  # shellcheck disable=SC2086
  : > build_watchdog_kills.txt; build_watchdog & BUILD_WD=$!
  # shellcheck disable=SC2086
  guarded_build build.log $ALL || { grep -n -B3 -A15 "error" build.log | grep -v "^.*✔" | head -200; tail -20 build.log; echo "FAIL: build"; exit 1; }
  kill "$BUILD_WD" 2>/dev/null || true
  echo "shard build: $(grep -c 'Built ' build.log || true) modules (re)built, the rest from the restored build"
  # KERNEL_SKIP=1 (see setup_lean_gate): modules compiled with the Lean kernel skipped are left out of leanchecker,
  # which would need the same memory; nanoda checked every declaration of them in the replay job.
  KS=$(kernel_skipped_modules)
  if [ -n "$KS" ]; then
    [ "${KERNEL_SKIP:-0}" = 1 ] || { echo "FAIL: build holds kernel-skipped modules outside KERNEL_SKIP=1: $(echo $KS)"; exit 1; }
    ALL=$(printf '%s\n' $ALL | grep -vxF -f <(printf '%s\n' $KS) || true)
    echo "leanchecker: left out (Lean kernel skipped, nanoda only): $(echo $KS)"
  fi
  SLICE=$(printf '%s\n' $ALL | awk -v k="$k" -v n="$n" '(NR - 1) % n == k - 1')
  echo "leanchecker shard $k/$n: $(printf '%s\n' $SLICE | wc -l) of $(printf '%s\n' $ALL | wc -l) modules"
  # shellcheck disable=SC2086
  [ -z "$SLICE" ] || run_leanchecker $SLICE
  echo "== leanchecker shard $k/$n PASSED"
  exit 0
fi

# 1-2. compare challenge declarations with the solution's; axioms of the targets
# On failure print the errors themselves, not only the tail: the O-qrh run 45962257301 showed only the names of
# three failing modules of an outside package, its errors being thousands of lines above the tail.
: > build_watchdog_kills.txt
build_watchdog & BUILD_WD=$!
# Run 2026-12-16T1027Z (annex LIV): the leanchecker shards ran after every replay job, also when its closure build
# had failed (O-schanuel 49685731874, 49720307510, 49735692389; O-fourexp 49703447838): each of up to 32 shards
# then rebuilt the closure the 320-minute replay step could not, was OOM-killed (exit 137) in both attempts after
# 40-110 min, and the shards held most of the 20 runners for ten hours while twelve dispatches queued. This marker
# says the closure built in THIS replay (removed first, so one left in a resumed earlier build never counts);
# external.yml hands it to the shards, which stop at once without it.
rm -f .lake/build/.closure_built
guarded_build build.log "$SOL" "$CHAL" || { grep -n -B3 -A15 "error" build.log | grep -v "^.*✔" | head -200; tail -20 build.log; echo "FAIL: build"; exit 1; }
mkdir -p .lake/build && date -u > .lake/build/.closure_built
lake env lean --run "$HERE/compare_decls.lean" "$CHAL" "$SOL" "${THMS[@]}" > compare.log 2>&1 || {
  grep -v '^  •' compare.log | tail -40; echo "FAIL: compare"; exit 1; }
grep -v '^  •' compare.log
echo "${THMS[*]}" > target_names.txt
# 2b. the program's own files (readings, closures, pins)
EXTRA_LIBS=""
for e in ${EXTRA:-}; do
  mod=${e%%=*}; file=${e#*=}; rel=${mod//.//}.lean
  mkdir -p "$(dirname "$rel")"; cp "$OLDPWD_SRC/$file" "$rel" 2>/dev/null || cp "$file" "$rel"
  EXTRA_LIBS="$EXTRA_LIBS $(echo "$mod" | cut -d. -f1)"
done
for e in ${EXTRA:-}; do
  mod=${e%%=*}
  guarded_build "build_$mod.log" "$mod" || { tail -30 "build_$mod.log"; echo "FAIL: build $mod"; exit 1; }
  # Run 2026-12-19T1227Z (annex LIV): the test was `grep -q "error"` on the whole log, so a module whose
  # declarations are NAMED with "error" (Closure.SmoothZero: `error_entropy_le`, `rate_le_add_error`, printed by its
  # `#print axioms` lines) failed with no Lean error (run 50491123919). A Lean diagnostic is "<file>:<l>:<c>: error:"
  # or "error(<id>):" or a line starting "error:" (lean_diag_error, test: scripts/external/lean_error_test.sh); the
  # exit status of lean, ignored until now, fails the module too. Stricter in both directions, never weaker.
  rc_chk=0; lake env lean "${mod//.//}.lean" > "check_$mod.log" 2>&1 || rc_chk=$?
  if [ "$rc_chk" != 0 ] || lean_diag_error "check_$mod.log"; then cat "check_$mod.log"; echo "FAIL: $mod has errors (lean exit $rc_chk)"; exit 1; fi
  # blind readings are statements with `sorry` by design: no axiom check; for every other extra module
  # (closures, pins) the axioms of EVERY declaration it makes are enumerated by module_axioms.lean and
  # must be standard, the line's verified target theorems being leaves (run 2026-12-02T0028Z: a helper
  # module with no `#print axioms` line failed, and a
  # closure printing only some of its theorems' axioms would have passed with the rest unchecked)
  case "$mod" in
    Readings.*) ;;
    *) lake env lean --run "$HERE/module_axioms.lean" "$mod" "${THMS[@]}" > "axioms_$mod.log" 2>&1 || true  # set -e: never exit before the reason is printed
       tail -1 "axioms_$mod.log"
       # the summary line is printed only after every declaration was checked: a crash midway cannot pass
       grep -qE "^module $mod: [1-9][0-9]* declarations checked, 0 non-standard$" "axioms_$mod.log" \
         && python3 "$HERE/check_axioms.py" "axioms_$mod.log" && ! grep -q "AXIOM DECLARED" "axioms_$mod.log" \
         || { grep -E "NON-STANDARD|AXIOM DECLARED" "axioms_$mod.log"; echo "FAIL: $mod axioms"; exit 1; } ;;
  esac
  grep "depends on axioms" "check_$mod.log" || true
done
EXTRA_LIBS=$(echo "$EXTRA_LIBS" | tr ' ' '\n' | sort -u | tr '\n' ' ')
kill "$BUILD_WD" 2>/dev/null || true
# 3. nanoda (optional) - runs BEFORE leanchecker so a leanchecker crash (memory, time) can never stop the
#    independent check from reporting (Alexander, 2026-11-26: T1 verdict by morning whatever leanchecker does)
if [ "${NANODA:-0}" = 1 ]; then
  L4E=${L4E_DIR:-$WORK/_lean4export}; NAN=${NANODA_DIR:-$WORK/_nanoda_lib}
  if [ ! -x "$L4E/.lake/build/bin/lean4export" ]; then
    git clone -q https://github.com/leanprover/lean4export.git "$L4E"
    tag=$(echo "$TOOLCHAIN" | sed -E 's/.*:(v[0-9]+\.[0-9]+)\..*/\1.0/')
    (cd "$L4E" && git checkout -q "$tag" && echo "$TOOLCHAIN" > lean-toolchain && lake build > /dev/null)
  fi
  # nanoda pin (run 2026-12-09T1828Z, annex LIV): 7aa17cf (2026-11-30), the revision the Lean Kernel Arena runs. The old
  # pin 8de7e0c (2026-10-29) lacked four upstream checks: the constructor of a projected value must belong to the
  # projection's structure (reduce_proj), auxiliary constructors of nested inductives must be unique, exported
  # recursor rules are type-checked, and a declaration's type may use only its declared universe parameters.
  # A directory restored from an earlier build at another revision is rebuilt, never reused.
  NANODA_REV=7aa17cf6d5aca6a298db935f5a317076db2d1e25
  if [ ! -x "$NAN/target/release/nanoda_bin" ] || [ "$(git -C "$NAN" rev-parse HEAD 2>/dev/null)" != "$NANODA_REV" ]; then
    rm -rf "$NAN"; git clone -q https://github.com/ammkrn/nanoda_lib.git "$NAN"
    (cd "$NAN" && git checkout -q "$NANODA_REV" && cargo build --release -q)
  fi
  # stack: nanoda's worker threads default to 32 MiB and overflowed on OpenAI's SquareDifference closure
  # (run 2026-11-27T0628Z, job of run 45963613011: "thread 'thread_0' has overflowed its stack"); 1 GiB is
  # address space reserved, not memory used. NANODA_STACK overrides it.
  cat > nanoda.json <<CFG
{ "export_file_path": "export.ndjson", "use_stdin": false, "stack_size_bytes": ${NANODA_STACK:-1073741824},
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "print_success_message": true }
CFG
  # Guard (run 2026-12-05T0028Z, annex LIV): O-sqdiff's replay job twice went silent right after the axiom check
  # (the export and nanoda phase, which had no heartbeat) and its runner was lost about 50 min later ("runner has
  # received a shutdown signal", runs 47330185594 and 47447531212), so neither nanoda nor leanchecker reported and
  # nothing named the cause. The export and nanoda now run OOM-preferred (the kernel kills them, not the runner
  # service), under `timeout` (NANODA_TIMEOUT seconds, default 2700) and with a memory heartbeat and watchdog
  # (kills them below NANODA_MIN_AVAIL_MB, default 1000): a hang or a thrash becomes a named FAIL with a log. The
  # pass condition is unchanged (nanoda must accept the export).
  ( n=0; while sleep 10; do n=$((n + 1)); avail=$(mem_avail_mb)
      [ $((n % 12)) = 0 ] && echo "nanoda heartbeat $(date -u +%H:%M:%S): MemAvailable ${avail} MB; swap used $(free -m | awk '/^Swap:/{print $3}') MB; top: $(ps -eo comm,rss --sort=-rss | sed -n 2p)"
      if [ "${avail:-999999}" -lt "${NANODA_MIN_AVAIL_MB:-1000}" ]; then
        echo "nanoda watchdog: MemAvailable ${avail} MB < ${NANODA_MIN_AVAIL_MB:-1000} MB: killing nanoda_bin and lean4export"
        pkill -9 -f nanoda_bin || true; pkill -9 -f lean4export || true; fi; done ) &
  NAN_WD=$!
  nan_rc=0
  # shellcheck disable=SC2046
  # KERNEL_SKIP=1 (see setup_lean_gate): the modules compiled with the Lean kernel skipped are checked here, by nanoda
  # only. First the planted control (an ill-typed theorem: the Lean kernel must reject it, a kernel-skipped build must
  # accept it, this nanoda must reject it), then every declaration of those modules joins the export.
  : > ks_names.txt
  KS=$(kernel_skipped_modules)
  if [ -n "$KS" ]; then
    [ "${KERNEL_SKIP:-0}" = 1 ] || { echo "FAIL: build holds kernel-skipped modules outside KERNEL_SKIP=1: $(echo $KS)"; exit 1; }
    ks_rc=0; bash "$HERE/kernel_skip_control.sh" "$WORK" "$L4E/.lake/build/bin/lean4export" "$NAN/target/release/nanoda_bin" nanoda.json > ks_control.log 2>&1 || ks_rc=$?
    cat ks_control.log
    { [ "$ks_rc" = 0 ] && grep -q '^kernel_skip_control: ok' ks_control.log; } || { echo "FAIL: kernel_skip_control (exit $ks_rc): the one-kernel route cannot be trusted on this runner"; exit 1; }
    # shellcheck disable=SC2086
    lake env lean --run "$HERE/module_consts.lean" $KS > ks_names.txt 2> ks_names.log || { cat ks_names.log; echo "FAIL: module_consts on the kernel-skipped modules"; exit 1; }
    cat ks_names.log
    echo "nanoda: the export includes every declaration of the $(echo $KS | wc -w) modules compiled with the Lean kernel skipped ($(wc -l < ks_names.txt) names): $(echo $KS)"
    # Red team of run 2026-12-17T0827Z (finding 1, demonstrated): a program Closure module, kernel-checked against its
    # imports, can use a private or internal declaration of a skipped module (instance resolution picked a private
    # ill-typed instance; module_consts does not list internal names), and leanchecker trusts imported types. So every
    # declaration of every non-Readings program module joins the export too: whatever a checked claim rests on is then
    # in nanoda's dependency closure, whatever its name.
    # They are exported separately, one environment per module (a closure imports the challenge, which restates the
    # solution's names), after the main nanoda pass below; see "program modules".
    for e in ${EXTRA:-}; do case "${e%%=*}" in Readings.*) ;; *) KS_EXTRA_MODS="${KS_EXTRA_MODS:-} ${e%%=*}" ;; esac; done
    # Red team finding 1b: lean4export prints PANIC and exits 0 on a name it cannot find or decode, dropping it.
    export LEAN_ABORT_ON_PANIC=1
  fi
  bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec "$@"' _ lake env "$L4E/.lake/build/bin/lean4export" "$SOL" $KS -- $(cat target_names.txt ks_names.txt | sort -u) > export.ndjson 2> lean4export.err || nan_rc=$?
  cat lean4export.err >&2
  unset LEAN_ABORT_ON_PANIC
  if [ -n "$KS" ] && grep -qi 'PANIC' lean4export.err; then echo "FAIL: lean4export panicked on the kernel-skipped export (a name was dropped): $(grep -i -m3 PANIC lean4export.err)"; exit 1; fi
  [ "$nan_rc" = 0 ] || { kill "$NAN_WD" 2>/dev/null; echo "FAIL: lean4export (exit $nan_rc$( [ "$nan_rc" = 137 ] && echo ', killed: memory watchdog or OOM'))"; exit 1; }
  # Run 2026-12-09T0428Z (annex LIV): O-laughlin-fock and O-laughlin-planar (1,676-file library) passed match and axioms
  # and then lost nanoda to the fixed 45-minute timeout (exit 124, run 48233261443) with 13 GB free, while the step had
  # about three hours of its 320 minutes left. With REPLAY_BUDGET_S (the workflow step's limit, set by external.yml)
  # and no explicit NANODA_TIMEOUT, nanoda gets what remains of the step minus 15 minutes for coverage, never below 2700.
  # Run 2026-12-11T0228Z (annex LIV): O-planarpacking (run 48535805735) built, matched and passed leanchecker 8/8,
  # then upstream nanoda sat at a constant 4.1 GB for 17,287 s (all of the step's remaining time) and timed out, so
  # the let-fvar fallback below found "-15 s" left and never ran: giving upstream ALL the time made the fallback
  # unreachable on exactly the stalls it exists for. Upstream now gets NANODA_UPSTREAM_SHARE percent (default 67;
  # dispatch input nanoda_share) of the remaining time; the fallback keeps the rest. Largest upstream pass on record:
  # O-mub, 138.7 M export lines in about 9,400 s of a 15,997 s remainder (59%), so 67% keeps it.
  if [ -z "${NANODA_TIMEOUT:-}" ] && [ -n "${REPLAY_BUDGET_S:-}" ]; then
    NANODA_TIMEOUT=$(( (REPLAY_BUDGET_S - SECONDS - 900) * ${NANODA_UPSTREAM_SHARE:-67} / 100 )); [ "$NANODA_TIMEOUT" -ge 2700 ] || NANODA_TIMEOUT=2700
    echo "nanoda timeout: ${NANODA_TIMEOUT} s (upstream share ${NANODA_UPSTREAM_SHARE:-67}% of the step budget ${REPLAY_BUDGET_S} s minus ${SECONDS} s used and 900 s for coverage)"
  fi
  bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec timeout -k 30 "$1" "$2" "$3"' _ "${NANODA_TIMEOUT:-2700}" \
    "$NAN/target/release/nanoda_bin" nanoda.json > nanoda.log 2>&1 || nan_rc=$?
  kill "$NAN_WD" 2>/dev/null || true
  # Fallback on resources only (run 2026-12-09T1828Z, annex LIV; O6, OpenAI's SquareDifference): upstream nanoda
  # substitutes a let-bound value into the body (tc.rs infer_let), so `let d := Fintype.card TupleVertex` makes closed
  # Nat terms; its Nat-literal extension then evaluates the card (an enumeration of (24!)^161 elements) because its
  # "no free variables" guard no longer applies. The reference kernel keeps a let-bound variable as a free variable
  # with a value and unfolds it only in head position. scripts/external/nanoda_letfv.patch (20 lines) does the same.
  # Locally: upstream killed at 5.5 GB after 110 s, patched 67,032 declarations accepted, peak 613 MB, 56 s; both
  # accept a small let test and reject two mutants of it (runs/2026-12-09T1828Z/README.md). The patched checker runs
  # ONLY when upstream ran out of memory (137) or time (124): a rejection by upstream is never overridden, and a pass
  # by the patched checker is reported as such ("nanoda (let-fvar patch)"), never as plain nanoda.
  if [ "$nan_rc" = 137 ] || [ "$nan_rc" = 124 ]; then
    tail -5 nanoda.log; echo "nanoda (upstream $NANODA_REV): out of $( [ "$nan_rc" = 124 ] && echo time || echo memory ) (exit $nan_rc); running nanoda with the program's let-fvar patch (scripts/external/nanoda_letfv.patch)"
    NANL="$NAN-letfv"
    if [ ! -x "$NANL/target/release/nanoda_bin" ] || [ "$(cat "$NANL/.patch_sha" 2>/dev/null)" != "$(sha256sum "$HERE/nanoda_letfv.patch" | cut -c1-64)$NANODA_REV" ]; then
      rm -rf "$NANL"; git clone -q https://github.com/ammkrn/nanoda_lib.git "$NANL"
      (cd "$NANL" && git checkout -q "$NANODA_REV" && git apply --whitespace=nowarn "$HERE/nanoda_letfv.patch" && cargo build --release -q) \
        && echo "$(sha256sum "$HERE/nanoda_letfv.patch" | cut -c1-64)$NANODA_REV" > "$NANL/.patch_sha"
    fi
    ( while sleep 10; do avail=$(mem_avail_mb)
        if [ "${avail:-999999}" -lt "${NANODA_MIN_AVAIL_MB:-1000}" ]; then echo "nanoda watchdog: MemAvailable ${avail} MB: killing nanoda_bin"; pkill -9 -f nanoda_bin || true; fi; done ) &
    NAN_WD=$!
    FB_T=${NANODA_TIMEOUT:-2700}
    if [ -n "${REPLAY_BUDGET_S:-}" ]; then FB_T=$(( REPLAY_BUDGET_S - SECONDS - 900 )); fi
    [ "$FB_T" -ge 300 ] || { kill "$NAN_WD" 2>/dev/null; echo "FAIL: nanoda (upstream out of resources; no step time left for the let-fvar patch: ${FB_T} s)"; exit 1; }
    # Red team of run 2026-12-17T0827Z (finding 2): with kernel-skipped modules the verdict rests on this checker, so it
    # must pass the planted control too.
    if [ -n "$KS" ]; then
      ks_rc=0; bash "$HERE/kernel_skip_control.sh" "$WORK" "$L4E/.lake/build/bin/lean4export" "$NANL/target/release/nanoda_bin" nanoda.json > ks_control_letfv.log 2>&1 || ks_rc=$?
      cat ks_control_letfv.log
      { [ "$ks_rc" = 0 ] && grep -q '^kernel_skip_control: ok' ks_control_letfv.log; } || { kill "$NAN_WD" 2>/dev/null; echo "FAIL: kernel_skip_control on the let-fvar nanoda (exit $ks_rc)"; exit 1; }
    fi
    nan_rc=0
    bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec timeout -k 30 "$1" "$2" "$3"' _ "$FB_T" \
      "$NANL/target/release/nanoda_bin" nanoda.json > nanoda_letfv.log 2>&1 || nan_rc=$?
    kill "$NAN_WD" 2>/dev/null || true
    [ "$nan_rc" = 0 ] || { tail -20 nanoda_letfv.log; echo "FAIL: nanoda (upstream out of resources; let-fvar patch exit $nan_rc)"; exit 1; }
    tail -3 nanoda_letfv.log; echo "nanoda (let-fvar patch): OK ($(wc -l < export.ndjson) export lines; upstream $NANODA_REV ran out of resources)"
    echo "== RESULT so far: match, axioms and nanoda (let-fvar patch) PASSED (leanchecker follows)"
    nan_rc=done
  fi
  [ "$nan_rc" = done ] || [ "$nan_rc" = 0 ] || { tail -20 nanoda.log; echo "FAIL: nanoda (exit $nan_rc$( [ "$nan_rc" = 124 ] && echo ', timeout')$( [ "$nan_rc" = 137 ] && echo ', killed: memory watchdog or OOM'))"; exit 1; }
  [ "$nan_rc" = done ] || { tail -3 nanoda.log; echo "nanoda: OK ($(wc -l < export.ndjson) export lines)"; echo "== RESULT so far: match, axioms and nanoda PASSED (leanchecker follows)"; }
  # KERNEL_SKIP program modules (red team of run 2026-12-17T0827Z, finding 1): every declaration of each Closure/pin module
  # with its whole dependency closure, so a private ill-typed declaration of a skipped module that a closure reaches
  # (an instance found by resolution) is type-checked. One environment per module. `sorryAx` is permitted HERE only:
  # a closure takes the frozen challenge theorems (sorry in the challenge file) as leaves, exactly as the axiom gate
  # module_axioms.lean above does, which has already required standard axioms of every program declaration.
  if [ -n "$KS" ] && [ -n "${KS_EXTRA_MODS:-}" ]; then
    sed 's/"permitted_axioms": \[/"permitted_axioms": ["sorryAx", /; s#"export_file_path": *"[^"]*"#"export_file_path": "export_prog.ndjson"#' nanoda.json > nanoda_prog.json
    grep -q '"sorryAx"' nanoda_prog.json || { echo "FAIL: nanoda_prog.json not written"; exit 1; }
    for pm in $KS_EXTRA_MODS; do
      pr=0; lake env lean --run "$HERE/module_consts.lean" "$pm" > prog_names.txt 2> prog_names.log || pr=$?
      [ "$pr" = 0 ] || { cat prog_names.log; echo "FAIL: module_consts on $pm"; exit 1; }
      # shellcheck disable=SC2046
      LEAN_ABORT_ON_PANIC=1 lake env "$L4E/.lake/build/bin/lean4export" "$pm" -- $(cat prog_names.txt) > export_prog.ndjson 2> lean4export_prog.err || pr=$?
      { [ "$pr" = 0 ] && ! grep -qi PANIC lean4export_prog.err; } || { cat lean4export_prog.err; echo "FAIL: lean4export of $pm (exit $pr)"; exit 1; }
      bash -c 'echo 1000 > /proc/self/oom_score_adj 2>/dev/null; exec timeout -k 30 "$1" "$2" "$3"' _ "${NANODA_TIMEOUT:-2700}" \
        "$NAN/target/release/nanoda_bin" nanoda_prog.json > "nanoda_prog_$pm.log" 2>&1 || pr=$?
      [ "$pr" = 0 ] || { tail -20 "nanoda_prog_$pm.log"; echo "FAIL: nanoda on program module $pm with its dependencies (exit $pr)"; exit 1; }
      echo "nanoda: program module $pm, $(wc -l < prog_names.txt) declarations with their dependencies ($(wc -l < export_prog.ndjson) export lines): OK"
    done
  fi
fi
# 4. leanchecker on every copied module and the program's extra modules (run_leanchecker, defined above)
if [ "${LC_SKIP:-0}" = 1 ]; then
  echo "leanchecker: not run in this job (LC_SKIP=1); the workflow runs it in LC_SHARD jobs over the same build"
else
  # shellcheck disable=SC2046
  run_leanchecker $( { cat closure_modules.txt; for e in ${EXTRA:-}; do echo "${e%%=*}"; done; } | grep -vxF -f <(kernel_skipped_modules) || true)
fi
# 4b. coverage of the blind readings by the closures (informative: a verdict is DONE only at full coverage)
READ_FILES=""; CLOS_FILES=""
for e in ${EXTRA:-}; do
  mod=${e%%=*}; rel=${mod//.//}.lean
  case "$mod" in Readings.*) READ_FILES="$READ_FILES $rel" ;; Closure.*) CLOS_FILES="$CLOS_FILES $rel" ;; esac
done
# Run 2026-12-25T1027Z (annex LIV): Readings modules a line imports only as TOOLS (another line's reading that its
# closures need: O-shaav-univ imports Readings.FFBSDA through the FFUniv universe chain) are listed for that line in
# validation/coverage_tools.txt; their claims are not this line's (`#closure_coverage … | <tools>`, COVTOOL lines),
# and the text cross-check skips their files. check_manifest.py refuses a tool that is not another challenge's reading.
COV_TOOLS="${COV_TOOLS:-}"
if [ -z "$COV_TOOLS" ] && [ -n "${X_NAME:-}" ] && [ -f "$HERE/../../validation/coverage_tools.txt" ]; then
  COV_TOOLS=$(awk -F' [|] ' -v n="$X_NAME" '$1 == n { print $2 }' "$HERE/../../validation/coverage_tools.txt" | tr '\n' ' ')
fi
if [ -n "$COV_TOOLS" ]; then
  echo "coverage tools (validation/coverage_tools.txt, line ${X_NAME:-?}): $COV_TOOLS"
  for t in $COV_TOOLS; do READ_FILES=$(echo " $READ_FILES " | sed "s# ${t//.//}.lean # #g"); done
  READ_FILES=$(echo $READ_FILES)
fi
COV_ARGS="$CHAL ${THMS[*]}${COV_TOOLS:+ | $COV_TOOLS}"
COV="COMPLETE"
[ -n "$READ_FILES" ] || COV="NONE (no blind reading supplied)"
for r in $READ_FILES; do
  # shellcheck disable=SC2086
  python3 "$HERE/coverage.py" "$r" $CLOS_FILES || { echo "coverage (text): $r has UNCOVERED theorems (see above)"; COV="INCOMPLETE"; }
done
# Run 2026-12-09T2228Z (annex LIV): coverage.py matches the TEXT `type_of% @X` anywhere in a closure file, so a
# theorem that assumes an unproved bridge Prop, a refutation `¬ type_of% @X`, a sorry'd "closure", a comment or a
# docstring all counted as "closed" (negative control runs/2026-12-09T2228Z/coverage/Holes.lean: 4 of 5 readings
# "closed" with none closed), and this line printed COMPLETE. The binding count is now statement level, in Lean
# (coverage_check.lean, `#closure_coverage`): a claim is closed only by a Closure.* theorem whose type, after
# hypotheses that are the line's frozen statements (challenge modules, verified targets), is the claim's type or
# has it as a conjunct (or ↔ with a frozen statement), and which reaches no sorryAx through program modules.
# The text count above stays as a cross-check; a failure of the Lean check is never COMPLETE.
if [ -n "$READ_FILES" ]; then
  cp "$HERE/coverage_check.lean" CoverageCheck.lean
  mkdir -p .lake/build/lib/lean
  # the challenge module is imported too (red team of run 2026-12-10T0028Z, caseS: without it, a Readings theorem
  # carrying the target's name was taken as the frozen target; the checker now also refuses program declarations)
  { echo "import $CHAL"
    for e in ${EXTRA:-}; do case "${e%%=*}" in Readings.*|Closure.*) echo "import ${e%%=*}" ;; esac; done
    echo "import CoverageCheck"
    echo "#closure_coverage $COV_ARGS"; } > _coverage.lean
  # Run 2026-12-10T0028Z (annex LIV): O-diluted-abc (48431787979) ended this step with exit 1 and no message right
  # after the text count: under `set -euo pipefail` a `grep` that finds nothing fails its pipeline and kills the
  # script inside an `if` body, and `tail` of a missing log does the same. Every command here now tolerates an
  # empty or missing log, prints the exit codes and the log, and the result is UNKNOWN, never a silent exit.
  rc_b=0; rc_c=0
  # shellcheck disable=SC2016
  lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean -o .lake/build/lib/lean/CoverageCheck.olean CoverageCheck.lean' > coverage_lean_build.log 2>&1 || rc_b=$?
  if [ "$rc_b" = 0 ]; then
    # shellcheck disable=SC2016
    lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean _coverage.lean' > coverage_lean.log 2>&1 || rc_c=$?
  fi
  # Run 2026-12-10T0028Z (annex LIV): a line whose Closure modules cannot be imported together (O-diluted-abc:
  # `Closure.DWellA` and `Closure.DFunB` both declare `ClosureD.Vs_pos`) failed the single file above with
  # "environment already contains" and had no count. Then: one environment per Closure module (it and what it
  # imports) plus one with the Readings modules alone, merged by coverage_merge.py (closed in some environment).
  if [ "$rc_c" != 0 ] && grep -q "environment already contains" coverage_lean.log 2>/dev/null; then
    echo "coverage (statement level): the line's modules cannot be imported together ($(grep -o "environment already contains '[^']*' from [^ ]*" coverage_lean.log | head -1)); one environment per Closure module"
    cov_logs=""; gi=0; rc_c=0
    for grp in READINGS $(for e in ${EXTRA:-}; do case "${e%%=*}" in Closure.*) echo "${e%%=*}" ;; esac; done); do
      gi=$((gi + 1))
      { echo "import $CHAL"
        if [ "$grp" = READINGS ]; then
          for e in ${EXTRA:-}; do case "${e%%=*}" in Readings.*) echo "import ${e%%=*}" ;; esac; done
        else echo "import $grp"; fi
        echo "import CoverageCheck"
        echo "#closure_coverage $COV_ARGS"; } > "_coverage_$gi.lean"
      rc_g=0
      # shellcheck disable=SC2016
      lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean "$0"' "_coverage_$gi.lean" > "coverage_lean_$gi.log" 2>&1 || rc_g=$?
      # Run 2026-12-10T0228Z (annex LIV): a closure that proves a claim from the outside LIBRARY's own theorems (PROMPT
      # working note "A claim with no frozen statement may still be proved inside the outside library"; O155 thm:gap,
      # O101's renormings) imports the library and so can never share an environment with the challenge, which
      # restates the same names: every such module failed here with "environment already contains" and the line had
      # no count. Such a module is checked in its own environment WITHOUT the challenge: the target names then resolve
      # to the solution's theorems, whose statements the compare step above matched to the challenge's, and library
      # theorems used in proofs are leaves whose axioms the per-declaration gate above checks.
      if [ "$rc_g" != 0 ] && [ "$grp" != READINGS ] && grep -q "environment already contains" "coverage_lean_$gi.log"; then
        echo "coverage environment $grp: imports the outside library (clashes with $CHAL); checked without the challenge module"
        { for e in ${EXTRA:-}; do case "${e%%=*}" in Readings.*) echo "import ${e%%=*}" ;; esac; done
          echo "import $grp"; echo "import CoverageCheck"
          echo "#closure_coverage $COV_ARGS"; } > "_coverage_$gi.lean"
        rc_g=0
        # shellcheck disable=SC2016
        lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean "$0"' "_coverage_$gi.lean" > "coverage_lean_$gi.log" 2>&1 || rc_g=$?
      fi
      # Run 2026-12-12T0628Z (annex LIV): the Readings modules of a line can clash with each other too (O-cooklevin,
      # O-coloring-a: `Readings.ugames` and `Readings.indepsets` both declare `ReaderB.encLit`), so the READINGS
      # environment failed and the line had no count although its replay PASSED (coverage-only batch 48923661707: O105's
      # four closed claims never reached the gate). Then: one environment per Readings module (logs coverage_lean_R*.log;
      # coverage_merge.py refuses a claim name reported by two of them, since names would then be ambiguous).
      if [ "$rc_g" != 0 ] && [ "$grp" = READINGS ] && grep -q "environment already contains" "coverage_lean_$gi.log"; then
        echo "coverage environment READINGS: the Readings modules cannot be imported together; one environment per Readings module"
        rc_g=0; ri=0
        for e in ${EXTRA:-}; do case "${e%%=*}" in Readings.*)
          ri=$((ri + 1))
          { echo "import $CHAL"; echo "import ${e%%=*}"; echo "import CoverageCheck"
            echo "#closure_coverage $COV_ARGS"; } > "_coverage_R$ri.lean"
          rc_r=0
          # shellcheck disable=SC2016
          lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean "$0"' "_coverage_R$ri.lean" > "coverage_lean_R$ri.log" 2>&1 || rc_r=$?
          # Run 2026-12-16T2027Z (annex LIV): a Readings module that imports the outside library (a reading whose
          # brief-fixed parameters are pinned to the library's definitions, O167 `Readings.LangPinned`, line O-vojta
          # 49901248376) clashes with the challenge module exactly as a library-importing Closure module does, and the
          # line had no count. Same rule as for Closure modules above: its own environment without the challenge.
          if [ "$rc_r" != 0 ] && grep -q "environment already contains" "coverage_lean_R$ri.log"; then
            echo "coverage environment ${e%%=*}: imports the outside library (clashes with $CHAL); checked without the challenge module"
            { echo "import ${e%%=*}"; echo "import CoverageCheck"
              echo "#closure_coverage $COV_ARGS"; } > "_coverage_R$ri.lean"
            rc_r=0
            # shellcheck disable=SC2016
            lake env bash -c 'LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH" exec lean "$0"' "_coverage_R$ri.lean" > "coverage_lean_R$ri.log" 2>&1 || rc_r=$?
          fi
          if [ "$rc_r" != 0 ]; then echo "coverage environment ${e%%=*}: exit $rc_r"; tail -c 3000 "coverage_lean_R$ri.log" || true; rc_c=$rc_r; fi
          cov_logs="$cov_logs coverage_lean_R$ri.log" ;;
        esac; done
        continue
      fi
      if [ "$rc_g" != 0 ]; then echo "coverage environment $grp: exit $rc_g"; tail -c 3000 "coverage_lean_$gi.log" || true; rc_c=$rc_g; fi
      cov_logs="$cov_logs coverage_lean_$gi.log"
    done
    if [ "$rc_c" = 0 ]; then
      # shellcheck disable=SC2086
      python3 "$HERE/coverage_merge.py" $cov_logs > coverage_lean.log 2>&1 || rc_c=$?
    fi
  fi
  echo "coverage (statement level): CoverageCheck build exit $rc_b, check exit $rc_c"
  { grep "COVERAGE" coverage_lean.log 2>/dev/null || true; } | sed 's/^.*COVERAGE/COVERAGE/'
  cl=$({ grep -oE "COVERAGE [0-9]+/[0-9]+ reading claims closed" coverage_lean.log 2>/dev/null || true; } | tail -1)
  x=$(echo "$cl" | sed -E 's/COVERAGE ([0-9]+)\/([0-9]+).*/\1/'); y=$(echo "$cl" | sed -E 's/COVERAGE ([0-9]+)\/([0-9]+).*/\2/')
  if [ "$rc_b" != 0 ] || [ "$rc_c" != 0 ]; then
    # O-diluted-abc 48441317439: check exit 1 and `tail` of both logs printed nothing (stderr was hidden); show
    # where we are, the files, the disk and memory, and both logs in full (run 2026-12-10T0028Z).
    echo "coverage diagnostics: pwd $(pwd)"; ls -la coverage_lean_build.log coverage_lean.log _coverage.lean CoverageCheck.lean || true
    df -h . | tail -1 || true; grep -E 'MemAvailable|SwapFree' /proc/meminfo || true
    echo "--- _coverage.lean"; cat _coverage.lean || true
    echo "--- coverage_lean_build.log"; tail -c 6000 coverage_lean_build.log || true
    echo "--- coverage_lean.log"; tail -c 6000 coverage_lean.log || true
    COV="UNKNOWN (statement-level coverage check failed to run: build exit $rc_b, check exit $rc_c)"
  elif [ -z "$cl" ] || [ "$y" = 0 ]; then
    echo "coverage (statement level): no count printed; the check's output:"; tail -40 coverage_lean.log 2>/dev/null || true
    COV="UNKNOWN (statement-level check printed no count)"
  elif [ "$x" != "$y" ]; then COV="INCOMPLETE (statement level: $x/$y)"
  fi
fi
# 5. advisory scan
# Run 2026-12-20T1027Z (annex LIV): every inline kernel skip is printed (not only the counts), and the count line
# below is the record for "this module was checked by the Lean kernel when it compiled" (scan_escapes.py).
python3 "$HERE/scan_escapes.py" "$WORK" "$SOL" > scan_escapes.txt || true
{ grep '^kernel skip in source' scan_escapes.txt || true; } | sed 's/^/KERNEL SKIP IN SOURCE: /' | head -200 || true
echo "kernel skips in source: $(grep -c '^kernel skip in source' scan_escapes.txt || true) (0 = every closure module compiled with the Lean kernel on)"
tail -2 scan_escapes.txt
# Run 2026-12-10T0028Z (annex LIV): COVERAGE_ONLY=1 (external.yml input coverage_only) re-checks the coverage of a
# line whose replay verdict is on record: no nanoda (the workflow passes NANODA=0), no leanchecker shards. It must
# never read as a replay pass, and it fails unless the statement-level coverage is COMPLETE.
if [ "${COVERAGE_ONLY:-0}" = 1 ]; then
  echo "== COVERAGE-ONLY run (build, match, axioms, coverage; no nanoda, no leanchecker): NOT a replay verdict"
  echo "== coverage of the blind readings by Closure.* modules: $COV"
  [ "$COV" = COMPLETE ] || exit 1
  exit 0
fi
KS=$(kernel_skipped_modules)
if [ -n "$KS" ]; then
  echo "== external replay PASSED-NANODA-ONLY (NOT a two-kernel PASSED): $SOL proves $CHAL (${THMS[*]}); the Lean kernel was skipped for $(echo $KS | wc -w) modules, checked by nanoda alone (planted control passed; exported: every public declaration of them, the targets and every declaration of the program modules, each with all its dependencies) and left out of leanchecker:"
  cat .lake/build/.kernel_skipped | sed 's/^/   kernel skipped: /'
elif [ "${KERNEL_SKIP:-0}" = 1 ]; then
  echo "== one-kernel job, but no module needed the skip (not recorded as a two-kernel PASSED): every module was checked by the Lean kernel; re-dispatch without kernel_skip for a two-kernel verdict on record"
else
  echo "== external replay PASSED: $SOL proves $CHAL (${THMS[*]})"
fi
# The pass above is about the outside proof only. A DONE also needs every theorem of the blind reading
# closed (red team, run 2026-11-26T1529Z: a sorry'd "closure" placed under a Readings.* name passed the
# replay with this line alone; coverage counted it UNCOVERED, so no false DONE, but the line misled).
echo "== coverage of the blind readings by Closure.* modules: $COV (a DONE needs COMPLETE)"
