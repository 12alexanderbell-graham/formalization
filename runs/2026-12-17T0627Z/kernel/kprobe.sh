#!/usr/bin/env bash
# kprobe.sh <OAI relative path without .lean> <ProbeName>: Lean kernel vs no kernel vs nanoda on one module
S=${KPROBE_DIR:?set KPROBE_DIR: holds oai/ (OpenAI checkout), pin/ (pin_env.sh), work/.lake/build (replay artifact), l4e/, nan/, probe/ (ListConsts.lean, nanoda.json)}
rel=$1; nm=$2; export PATH=$HOME/.elan/bin:$PATH
src=$S/oai/lean/OAI/NumberTheory/Transcendence/$rel.lean
cp $src $S/probe/Probe/$nm.lean
$S/memrun.sh ${nm}_kernel 4500 $src -j1 -DElab.async=false >/dev/null 2>&1
echo "$nm kernel: $(tr '\n' ' ' < $S/mem_${nm}_kernel.rss) | $(grep -E 'rc=|KILLED' $S/mem_${nm}_kernel.out | tr '\n' ' ')"
$S/memrun.sh ${nm}_nok 4500 $src -j1 -DElab.async=false -Ddebug.skipKernelTC=true >/dev/null 2>&1
echo "$nm no kernel: $(tr '\n' ' ' < $S/mem_${nm}_nok.rss) | $(grep -E 'rc=|KILLED|error' $S/mem_${nm}_nok.out | head -3 | tr '\n' ' ')"
cd $S/pin && LP=$(lake env printenv LEAN_PATH):$S/work/.lake/build/lib/lean:$S/probe/build; cd $S/probe
LEAN_PATH=$LP lean -DautoImplicit=false -Ddebug.skipKernelTC=true -R $S/probe -o $S/probe/build/Probe/$nm.olean Probe/$nm.lean || { echo "build failed"; exit 1; }
names=$(LEAN_PATH=$LP lean --run ListConsts.lean Probe.$nm)
LEAN_PATH=$LP timeout 600 $S/l4e/.lake/build/bin/lean4export Probe.$nm -- $names > export.ndjson
echo "$nm: $(echo $names | wc -w) declarations, export $(wc -l < export.ndjson) lines"
$S/nanrun.sh; echo "$nm nanoda: $(grep -E 'Checked|rc=|KILLED|error' $S/probe/nanoda.log | tr '\n' ' ')"
