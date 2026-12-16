# Control: done_audit.py per-row claim map (run 2026-12-16T0827Z)

Same cache, same status page, same coverage-only runs; old script = HEAD~ version (`done_audit_old_script.txt`),
new = with `validation/ROW_CLAIMS.txt` (`done_audit.txt`).

| row | old family gate | new family gate |
|---|---|---|
| O162 | 3/36 | 3/3 |
| O164 | 9/36 | 9/9 |
| O165 | 12/36 | 12/12 |
| O166 | 3/36 | 3/9 (its own Schanuel claims: O-schanuel replay not yet passed) |
| O168 | 18/31 | 18/18 |
| O169 | 7/31 | 7/13 (its own open claims) |

Closed counts identical in every row (no claim of a row's own dropped); only sibling rows' claims removed.
Flags: DONE-OPEN 5 (O44 O162 O164 O165 O168) → 1 (O44, adjudicated by run 2026-12-12T0628Z: stands).
Two defects of the first version, both caught here before use: (1) the file was split on every `|`, so a regex
with alternation crashed the script; (2) filters ending in `$` dropped 4 of O168's 18 claims (readers suffix names,
`reading_hoffman_basis_rat`), visible as 14/14 against the old 18 closed. Rule written into the file's header.
