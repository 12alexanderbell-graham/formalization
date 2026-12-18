#!/usr/bin/env bash
# compile one module of this folder at the pin; usage: cc.sh <File> (module Closure.Conductivity<File>)
cd /home/claude/formalization
PIN=/home/claude/pin_oai ART=/home/claude/ext/art/cond S=${S:-/home/claude/pin_scratch} bash scripts/external/pin_compile.sh Closure.Conductivity$1 runs/2026-12-18T0627Z/O/conductivityB/$1.lean > /tmp/claude-0/-home-claude-formalization/e9f7f715-658d-5d8d-965c-fa6b99640a4e/scratchpad/$1.log 2>&1
grep -A12 "error" /tmp/claude-0/-home-claude-formalization/e9f7f715-658d-5d8d-965c-fa6b99640a4e/scratchpad/$1.log | head -${2:-60}; tail -1 /tmp/claude-0/-home-claude-formalization/e9f7f715-658d-5d8d-965c-fa6b99640a4e/scratchpad/$1.log
