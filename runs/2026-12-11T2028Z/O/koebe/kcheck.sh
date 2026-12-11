#!/usr/bin/env bash
# kcheck.sh <file.lean> : elaborate one O100 closure file at OpenAI's pin against the prebuilt modules
# in /home/claude/ext/kbpin_ref (challenge, Readings.Koebe, Closure.KoebeIface, stub W1-W4).
# Optional: KREF=<other prebuilt dir> to use another module dir first on the path.
LP=$(cat /home/claude/ext/pin_leanpath.txt)
exec env LEAN_PATH="${KREF:+$KREF:}/home/claude/ext/kbpin_ref:$LP" ~/.elan/toolchains/leanprover--lean4---v4.34.1/bin/lean -DautoImplicit=false "$1"
