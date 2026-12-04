#!/usr/bin/env python3
"""List auditor runs whose proposed record updates no lock holder has applied (run 2026-12-04T0228Z, annex LIV).

  python3 scripts/external/pending_records.py [repo root]

Why: auditor runs (48.4) may not edit EXTERNAL_O.md, EXTERNAL_BLOCKERS.md, LEDGER.md or PROMPT.md, so they write a
"## Proposed record updates for the lock holder" section in their run README. pending_manifest.py points the next
holder at proposed manifest lines, but nothing pointed at these sections: run 2026-12-04T0028Z's O105 row, O51
blocker status and PROMPT note were still unapplied when the holder (run 2026-12-03T2228Z) released its locks.
How: a proposal counts as applied once the auditor's run id appears in LEDGER.md or validation/EXTERNAL_O.md.
Called by scripts/start_run.sh. Exit 0 always.
"""
import glob
import os
import re
import sys


def main():
    root = sys.argv[1] if len(sys.argv) > 1 else '.'
    seen = ''
    for f in ('LEDGER.md', 'validation/EXTERNAL_O.md'):
        p = os.path.join(root, f)
        if os.path.exists(p):
            seen += open(p, encoding='utf-8').read()
    n = 0
    for readme in sorted(glob.glob(os.path.join(root, 'runs', '*', 'README.md')))[-40:]:
        text = open(readme, encoding='utf-8').read()
        if not re.search(r'^## Proposed record updates', text, flags=re.M):
            continue
        run = os.path.basename(os.path.dirname(readme))
        if run in seen:
            continue
        n += 1
        print(f'PENDING record updates from run {run}: {os.path.relpath(readme, root)}, section "Proposed record updates"')
    if n == 0:
        print('no pending auditor record updates')


if __name__ == '__main__':
    main()
