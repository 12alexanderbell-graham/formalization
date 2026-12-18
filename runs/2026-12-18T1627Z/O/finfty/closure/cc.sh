#!/usr/bin/env bash
# compile one module at the pin against the O-finfty build; errors only (log in the scratchpad)
SP=/tmp/claude-0/-home-claude-formalization/81b3d876-f84b-54c2-bc3b-b775eb39856e/scratchpad
f=$(readlink -f "$2"); cd /home/claude/formalization
PIN=/home/claude/ext/pin ART=/home/claude/ext/art/O-finfty S=$SP/pinS scripts/external/pin_compile.sh "$1" "$f" > $SP/cc-$1.log 2>&1
grep -v "declaration uses 'sorry'" $SP/cc-$1.log | head -${3:-60}
