#!/usr/bin/env bash
# compile one module at the pin against the O-conjpoints build; errors only (log in the scratchpad)
SP=/tmp/claude-0/-home-claude-formalization/7a18f914-3798-5b84-a985-812b56b819ec/scratchpad
f=$(readlink -f "$2"); cd /home/claude/formalization
PIN=/home/claude/ext/pin ART=/home/claude/ext/art/conjpoints S=$SP/pinC scripts/external/pin_compile.sh "$1" "$f" > $SP/cc-$1.log 2>&1
grep -v "declaration uses 'sorry'" $SP/cc-$1.log | head -${3:-60}
