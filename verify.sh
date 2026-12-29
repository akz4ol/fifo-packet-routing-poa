#!/bin/sh
# Builds the Lean proofs, checks their axioms and runs the quick Python check.
# Run "lake exe cache get" first, otherwise Lean compiles parts of Mathlib for hours.
set -eu
cd "$(dirname "$0")"
if grep -rnwE 'sorry|admit|native_decide' --include='*.lean' --exclude-dir=.lake .; then echo "FAIL placeholder"; exit 1; fi
lake build
out=$(lake env lean Traffic/AxiomCheck.lean)
echo "$out"
# every theorem may depend only on the three standard axioms
if echo "$out" | tr -d '\n' | sed 's/\]/]\n/g' | sed -n 's/.*depends on axioms: \[\(.*\)\].*/\1/p' | tr ',' '\n' | tr -d ' ' | grep -vxE 'propext|Classical\.choice|Quot\.sound' | grep .; then echo "FAIL axiom"; exit 1; fi
echo "$out" | grep -q 'depends on axioms' || { echo "FAIL no report"; exit 1; }
python3 search/check.py 30
echo PASS
