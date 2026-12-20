#!/usr/bin/env bash
# Download a build artifact and unpack it without ever holding the tar on disk (run 2026-12-20T0027Z, annex LIV).
#   GH_TOKEN=... bash scripts/external/stream_artifact.sh <artifact name> <run id> <dest dir> [<repo>]
# Exit 0 only when the artifact was found and unpacked; nonzero otherwise (callers use continue-on-error).
#
# Why: the resume of O-sunflower (run 50548629205) lost its runner with "No space left on device" and no log. The
# build artifact of 50512207359 was a 3.2 GB zip holding a 46 GB tar (`ls -la ../ext-build.tar` in that run's log);
# actions/download-artifact unzips it to disk (46 GB) and the unpack step then ran `tar -xf` next to it (46 GB
# more) on a disk with about 89 GB free once the 20 GB swap file is in place. Every line whose build passes about
# 40 GB could never resume again, and each re-dispatch would repeat the loss. Streaming `unzip -p | tar -x` needs
# the zip plus one copy of the build (about 50 GB here). The same applies to the leanchecker shards' hand-off.
set -uo pipefail
name="$1"; rid="$2"; dest="$3"; repo="${4:-${GITHUB_REPOSITORY:-}}"
[ -n "$repo" ] || { echo "stream_artifact: no repository"; exit 2; }
aid=$(gh api "repos/$repo/actions/runs/$rid/artifacts?per_page=100&name=$name" \
  --jq '[.artifacts[] | select(.expired == false)] | first | .id // empty')
[ -n "$aid" ] || { echo "stream_artifact: no unexpired artifact $name in run $rid"; exit 1; }
tmp="${RUNNER_TEMP:-/tmp}/art-$aid.zip"
echo "disk before download: $(df -h . | awk 'NR==2{print $4" free of "$2}')"
# curl, not `gh api`: the zip can be several GB and is written to disk as it arrives (the API redirects to blob
# storage; curl does not send the Authorization header to the other host)
tok="${GH_TOKEN:-$(gh auth token 2>/dev/null)}"
curl -sSfL --retry 3 -H "Authorization: Bearer $tok" -H "Accept: application/vnd.github+json" \
  -o "$tmp" "${GITHUB_API_URL:-https://api.github.com}/repos/$repo/actions/artifacts/$aid/zip" || { echo "stream_artifact: download of artifact $aid failed"; rm -f "$tmp"; exit 1; }
echo "artifact $name ($aid) of run $rid: $(du -h "$tmp" | cut -f1) zip; disk: $(df -h . | awk 'NR==2{print $4}') free"
mkdir -p "$dest"
if unzip -Z1 "$tmp" | grep -qx 'ext-build.tar'; then
  unzip -p "$tmp" ext-build.tar | tar -x -C "$dest"
  st=("${PIPESTATUS[@]}")
  rm -f "$tmp"
  if [ "${st[0]}" != 0 ] || [ "${st[1]}" != 0 ]; then
    # a half-unpacked build can hold truncated .olean files next to valid traces: drop it, so Lake rebuilds
    echo "stream_artifact: unzip/tar failed (${st[*]}); removing the partial build"
    rm -rf "$dest/.lake/build" "$dest"/.lake/packages/*/.lake/build
    exit 1
  fi
else
  # old-format artifact: the files of .lake/build themselves
  mkdir -p "$dest/.lake/build" && unzip -q "$tmp" -d "$dest/.lake/build"; s=$?
  rm -f "$tmp"
  [ "$s" = 0 ] || { echo "stream_artifact: unzip failed ($s)"; exit 1; }
  echo "old-format artifact: unpacked as .lake/build"
fi
echo "unpacked into $dest: $(find "$dest/.lake/build" -name '*.olean' 2>/dev/null | wc -l) oleans; disk after: $(df -h . | awk 'NR==2{print $4}') free"
