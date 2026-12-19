#!/usr/bin/env bash
# compile one module of this folder at OpenAI's pin against the O-cannon build (log in the scratchpad)
cd /home/claude/formalization
PIN=${PIN:-/home/claude/ext/pin} ART=${ART:-/home/claude/ext/art/O-cannon} S=${S:-/home/claude/ext/scratch_cannon} \
  scripts/external/pin_compile.sh "$1" "runs/2026-12-19T0427Z/O/cannon/$2" 2>&1 | grep -v "^warning\|linter\|^Note:" | head -${3:-60}
