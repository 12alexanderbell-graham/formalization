#!/usr/bin/env bash
# Add a swap file sized by the free disk (run 2026-12-16T1227Z, annex LIV). Used by the replay and leanchecker jobs.
#   sudo bash scripts/external/add_swap.sh            (default target 20 GB, never below 8 GB, keeps 50 GB free)
# Why: OpenAI's transcendence closures (O-schanuel, O-fourexp) have single modules that grow to 14 GB and more; with
# 16 GB RAM, the image's 4 GB swap and our fixed 8 GB file, the watchdog's paused processes filled swap while the
# largest module ran alone, and the runner lost communication (49720307510 at 05:44Z, 49735790674 at 08:58Z,
# 49735692389), so three dispatches of each line ended with no build. The root disk has 80-90 GB free in these jobs
# (log "disk before packing", 49695099007), so the swap file can be larger without touching the build's room.
# The path stays /extra-swap: the packing step releases it by that name.
set -u
want=${SWAP_GB:-20}; keep=${SWAP_KEEP_FREE_GB:-50}
free=$(df -BG --output=avail / | tail -1 | tr -dc 0-9)
size=$(( free - keep < want ? free - keep : want )); [ "$size" -lt 8 ] && size=8
if fallocate -l "${size}G" /extra-swap && chmod 600 /extra-swap && mkswap /extra-swap >/dev/null && swapon /extra-swap; then
  echo "swap file added: ${size} GB at /extra-swap (root disk had ${free} GB free)"
else
  echo "swap not added"
fi
swapon --show; free -m
