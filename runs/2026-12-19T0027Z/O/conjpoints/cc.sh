#!/usr/bin/env bash
# compile one module at the pin against the O-conjpoints build; errors only (log in the scratchpad)
SP=/tmp/claude-0/-home-claude-formalization/a23883d5-0b2b-5790-8bda-6746a54c29d8/scratchpad
f=$(readlink -f "$2"); cd /home/claude/formalization
PIN=/home/claude/ext/pin ART=/home/claude/ext/art/O-conjpoints S=$SP/pinC scripts/external/pin_compile.sh "$1" "$f" > $SP/cc-$1.log 2>&1
grep -v "declaration uses 'sorry'" $SP/cc-$1.log | head -${3:-60}
