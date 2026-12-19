#!/usr/bin/env bash
# Fetch the build of an outside library's closure from a replay job's artifact, to compile closures against the
# library's INTERNAL modules locally at the pin (run 2026-12-05T0228Z, annex LIV).
#
#   scripts/external/fetch_build.sh <manifest line name> <dest dir>      e.g. O-maxcut-a /home/claude/ext/art/mc
#   then: PIN=<pin env from pin_env.sh> ART=<dest dir> scripts/external/pin_compile.sh Closure.X path/to/X.lean
#
# Why: until this run, target-O closures used only the comparator challenge stubs, because the outside library was
# "too large to build here" (OpenAI's MaxCut closure: 372 modules, 187k lines, 2 cores). So a claim the release proves
# only inside its library (O155's Max-Cut thm:gap, which has no frozen statement) was recorded as "within reach" and
# left open. Every replay job already uploads its build directory (`ext-build-<line>`, two days); `gh api` downloads
# it from the shell (about 360 MB for O-maxcut-a, one minute). With it, run 2026-12-05T0228Z compiled closures that
# import `OAI.Computability.MaxCut.Main` in seconds and closed thm:gap for three readers from library theorems.
# How: newest successful-or-not run of external.yml that has an unexpired artifact named ext-build-<line>; download,
# unzip into <dest>; prints the LEAN_PATH entry (<dest>/lib/lean). A closure must not import both the library and the
# comparator challenge that restates it (same declaration names): import the library only.
set -euo pipefail
LINE=$1; DEST=$2
repo=$(gh api repos/{owner}/{repo} --jq .full_name 2>/dev/null || git -C "$(dirname "$0")" remote get-url origin | sed 's|.*github.com/||; s|\.git$||')
# Run 2026-12-18T0427Z (annex LIV): the scan below lists a run's artifacts with the API's default page (30), so in a
# run with more artifacts (the family sweep 50108226397 has 126) most builds were never seen: O-zerodiv and O-anderson
# answered "no unexpired artifact" although the artifacts API listed both. Look the artifact up by name first (newest
# unexpired), and keep the scan (now 100 per page) as the fallback.
byname=$(gh api "repos/$repo/actions/artifacts?name=ext-build-$LINE&per_page=20" --jq '[.artifacts[] | select(.expired == false)] | sort_by(.created_at) | reverse | .[0] | "\(.id) \(.workflow_run.id)"' 2>/dev/null || true)
for page in 0 1 2 3; do
  if [ "$page" = 0 ]; then runs=$(echo "$byname" | awk '$1 != "null" && NF == 2 {print $2}'); else
    runs=$(gh api "repos/$repo/actions/workflows/external.yml/runs?per_page=50&page=$page" --jq '.workflow_runs[].id'); fi
  for run in $runs; do
    if [ "$page" = 0 ]; then art=$(echo "$byname" | awk '{print $1}'); else
    art=$(gh api "repos/$repo/actions/runs/$run/artifacts?per_page=100" --jq ".artifacts[] | select(.name == \"ext-build-$LINE\" and .expired == false) | .id" | head -1); fi
    if [ -n "$art" ]; then
      mkdir -p "$DEST"; tmp="$DEST.zip"
      echo "artifact $art of run $run: downloading"
      # Run 2026-12-18T1827Z (annex LIV): O-erdosap's artifact (3.5 GB zip) unpacked to more than 24 GB (the tar was
      # written to disk whole, then copied with `cp -a` before the original was removed, and the compiled C of
      # `.lake/build/ir` came along) and filled the session disk (30 GB free), killing the shell's own temp files.
      # Now: say the size and the free space first, stream the tar out of the zip (never written to disk), skip `ir/`
      # (C code nobody reads here), and move instead of copy.
      size=$(gh api "repos/$repo/actions/artifacts/$art" --jq .size_in_bytes 2>/dev/null || echo 0)
      free=$(df -B1 --output=avail "$(dirname "$DEST")" | tail -1)
      echo "artifact size $((size / 1000000)) MB zipped; free here $((free / 1000000)) MB"
      gh api "repos/$repo/actions/artifacts/$art/zip" > "$tmp"
      # Run 2026-12-19T0827Z (annex LIV): this test was `unzip -l "$tmp" | grep -q ' ext-build\.tar$'`; under
      # `set -o pipefail`, `grep -q` exits at its match and unzip may die of SIGPIPE before printing its footer, so the
      # test failed at random: the O-steinitz artifact (23 MB) went to the plain-unzip branch, `lib/lean` stayed empty,
      # and the script printed "0 oleans" with exit 0. Compare the entry list without a pipe.
      entries=$'\n'"$(unzip -Z1 "$tmp")"$'\n'
      if [[ "$entries" == *$'\n'ext-build.tar$'\n'* ]]; then
        # Run 2026-12-09T0428Z: artifacts made after that run hold ext-build.tar (.lake/build plus the outside
        # packages' builds); unpack it so $DEST is the build directory as before, packages under $DEST/packages/.
        unzip -p "$tmp" ext-build.tar | tar -x -C "$DEST" --exclude='.lake/build/ir' --exclude='.lake/packages/*/.lake/build/ir' \
          || { echo "unpack failed (disk full? df: $(df -h --output=avail "$DEST" | tail -1))" >&2; rm -f "$tmp"; exit 4; }
        rm -f "$tmp"
      else
        unzip -q -o "$tmp" -d "$DEST" && rm -f "$tmp"
      fi
      if [ -d "$DEST/.lake/build" ]; then
        for item in "$DEST"/.lake/build/* "$DEST"/.lake/build/.[!.]*; do if [ -e "$item" ]; then mv "$item" "$DEST/"; fi; done
        rm -rf "$DEST/.lake/build"
        [ -d "$DEST/.lake/packages" ] && mv "$DEST/.lake/packages" "$DEST/packages"; rmdir "$DEST/.lake" 2>/dev/null || true
        for pkd in "$DEST"/packages/*/.lake/build/lib/lean; do [ -d "$pkd" ] && echo "outside package build: LEAN_PATH entry $pkd"; done
      fi
      n=$(find "$DEST/lib/lean" -name '*.olean' 2>/dev/null | wc -l)
      if [ "$n" -eq 0 ]; then echo "no .olean under $DEST/lib/lean after unpacking artifact $art: not a build (fail loudly)" >&2; exit 5; fi
      echo "build ready: LEAN_PATH entry $DEST/lib/lean ($n oleans)"
      exit 0
    fi
  done
done
echo "no unexpired ext-build-$LINE artifact in the last 150 external.yml runs (retention two days): dispatch the line" >&2
exit 1
