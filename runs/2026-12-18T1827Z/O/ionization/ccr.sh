#!/usr/bin/env bash
# compile one module at the pin against the O-ionization-radii build; errors only (log in the scratchpad)
SP=/tmp/claude-0/-home-claude-formalization/c97142ef-1321-5098-9bd3-dc7b1d0c7a73/scratchpad
f=$(readlink -f "$2"); cd /home/claude/formalization
PIN=/home/claude/ext/pin ART=/home/claude/ext/art/O-ionization-radii S=$SP/pinR scripts/external/pin_compile.sh "$1" "$f" > $SP/ccr-$1.log 2>&1
grep -v "declaration uses 'sorry'" $SP/ccr-$1.log | head -${3:-60}
