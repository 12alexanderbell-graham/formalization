#!/usr/bin/env bash
# usage: runnan.sh <nanoda_bin> <export> ; prints OK or REJECT:<first error line>
bin=$1; exp=$2; cfg=$(mktemp --suffix=.json)
cat > $cfg <<CFG
{ "export_file_path": "$exp", "use_stdin": false, "stack_size_bytes": 268435456,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true,
  "print_success_message": true, "num_threads": 1 }
CFG
out=$(timeout ${NT:-120} $bin $cfg 2>&1); rc=$?
rm -f $cfg; [ -n "$VERB" ] && echo "$out" | tail -3
if [ $rc = 0 ] && echo "$out" | grep -q "no typechecker errors"; then echo "OK"; else echo "REJECT rc=$rc: $(echo "$out" | grep -m1 -E 'panicked|error|Error' | cut -c1-160)"; fi
