#!/usr/bin/env bash
# compile one module at the pin against the O-ionization-radii build; errors only (log in the scratchpad)
SP=/tmp/claude-0/-home-claude-formalization/f7d57f53-2b95-5621-907e-e275df63041d/scratchpad
f=$(readlink -f "$2"); cd /home/claude/formalization
PIN=/home/claude/ext/pin ART=/home/claude/ext/art/O-ionization-radii S=$SP/pinS scripts/external/pin_compile.sh "$1" "$f" > $SP/cc-$1.log 2>&1
grep -v "declaration uses 'sorry'" $SP/cc-$1.log | head -${3:-60}
