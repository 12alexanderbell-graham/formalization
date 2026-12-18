#!/usr/bin/env bash
# compile one module of this folder at the pin; usage: cc.sh <File> (module Closure.ThreeState<File>)
cd /home/claude/formalization
PIN=/home/claude/pin_oai ART=/home/claude/art/ts S=${S:-/home/claude/pin_scratch} bash scripts/external/pin_compile.sh Closure.ThreeState$1 runs/2026-12-18T0827Z/O/threestate/$1.lean > /tmp/claude-0/-home-claude-formalization/c4dc872e-7f01-5ff0-b0f1-e9a680a91f58/scratchpad/$1.log 2>&1
grep -A12 "error" /tmp/claude-0/-home-claude-formalization/c4dc872e-7f01-5ff0-b0f1-e9a680a91f58/scratchpad/$1.log | head -${2:-60}; grep "axioms\|depends" /tmp/claude-0/-home-claude-formalization/c4dc872e-7f01-5ff0-b0f1-e9a680a91f58/scratchpad/$1.log | head -20; tail -1 /tmp/claude-0/-home-claude-formalization/c4dc872e-7f01-5ff0-b0f1-e9a680a91f58/scratchpad/$1.log
