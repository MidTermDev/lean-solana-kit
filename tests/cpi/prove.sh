#!/bin/sh
# Two programs with calls that the templates do not cover, proven as `lsk prove` proves a project (Spec/AUTO.md):
#   sh tests/cpi/prove.sh [tally|tok ...]
# tally: about 1 minute and 4 GB of memory. tok: about 6 minutes and 19 GB. Needs elan and node.
set -eu
cd "$(dirname "$0")"
mkdir -p build Proof/Built
for n in ${*:-tally tok}; do
  case $n in tally) m=Tally ;; tok) m=Tok ;; *) echo "prove.sh: tally or tok, not $n" >&2; exit 1 ;; esac
  lake build "$m"
  lake exe lean-svm build "$m" "$m.entrypoint" -o "build/$n.so" > /dev/null
  node ../../scripts/spec-gen.mjs "build/$n.so" "$n" > "Proof/Built/$n.lean"
  BUILT_DIR=Proof/Built node ../../scripts/proof-gen.mjs "$n" "$m" "$m" > "Proof/$n.lean"
  lake build "Proof.$n"
  printf 'import Proof.%s\n#check @Spec.Auto.%s_refines\n#print axioms Spec.Auto.%s_refines\n' "$n" "$n" "$n" > build/Axioms.lean
  lake env lean build/Axioms.lean | tee build/axioms.txt
  bad=$(tr -d '\n' < build/axioms.txt | grep -o '\[[^]]*\]' | tr -d '[] ' | tr ',' '\n' |
    grep -vxE 'propext|Classical\.choice|Quot\.sound' || true)
  [ -z "$bad" ] || { echo "prove.sh: $n rests on more than Lean's three standard axioms: $bad" >&2; exit 1; }
done
