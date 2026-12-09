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
for page in 1 2 3; do
  for run in $(gh api "repos/$repo/actions/workflows/external.yml/runs?per_page=50&page=$page" --jq '.workflow_runs[].id'); do
    art=$(gh api "repos/$repo/actions/runs/$run/artifacts" --jq ".artifacts[] | select(.name == \"ext-build-$LINE\" and .expired == false) | .id" | head -1)
    if [ -n "$art" ]; then
      mkdir -p "$DEST"; tmp="$DEST.zip"
      echo "artifact $art of run $run: downloading"
      gh api "repos/$repo/actions/artifacts/$art/zip" > "$tmp"
      unzip -q -o "$tmp" -d "$DEST" && rm -f "$tmp"
      # Run 2026-12-09T0428Z: artifacts made after that run hold ext-build.tar (.lake/build plus the outside
      # packages' builds); unpack it so $DEST is the build directory as before, packages under $DEST/packages/.
      if [ -f "$DEST/ext-build.tar" ]; then
        tar -xf "$DEST/ext-build.tar" -C "$DEST" && rm -f "$DEST/ext-build.tar"
        cp -a "$DEST/.lake/build/." "$DEST/" && rm -rf "$DEST/.lake/build"
        [ -d "$DEST/.lake/packages" ] && mv "$DEST/.lake/packages" "$DEST/packages"; rmdir "$DEST/.lake" 2>/dev/null || true
        for pkd in "$DEST"/packages/*/.lake/build/lib/lean; do [ -d "$pkd" ] && echo "outside package build: LEAN_PATH entry $pkd"; done
      fi
      echo "build ready: LEAN_PATH entry $DEST/lib/lean ($(find "$DEST/lib/lean" -name '*.olean' | wc -l) oleans)"
      exit 0
    fi
  done
done
echo "no unexpired ext-build-$LINE artifact in the last 150 external.yml runs (retention two days): dispatch the line" >&2
exit 1
