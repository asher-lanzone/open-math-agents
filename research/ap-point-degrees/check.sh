#!/bin/sh
set -eu
cd "$(dirname "$0")"
: "${OMA_FC:?Set OMA_FC to the absolute path of the pinned formal-conjectures checkout.}"
test "$(git -C "$OMA_FC" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
build=$(mktemp -d)
trap 'rm -f "$build"/*.olean; rmdir "$build"' EXIT
LEAN_PATH=$build
for dep in "$OMA_FC"/.lake/packages/*/.lake/build/lib/lean; do
    LEAN_PATH="$LEAN_PATH:$dep"
done
export LEAN_PATH
for mod in PeriodicDegree NinePeriod Multiplicity Bridge ConjectureTwo Thirteen Fifteen; do
    elan run leanprover/lean4:v4.33.1 lean -DwarningAsError=true -o "$build/$mod.olean" "$mod.lean"
done
elan run leanprover/lean4:v4.33.1 lean --stdin <<'LEAN'
import ConjectureTwo
import PeriodicDegree
import NinePeriod
import Thirteen
#print axioms PeriodicDegree.cmax_translate
#print axioms PeriodicDegree.conjecture_one
#print axioms PeriodicDegree.nine_shift
#print axioms PeriodicDegree.nine_half_shift_fails
#print axioms APDegree.equal_degree_multiplicity
#print axioms APDegree.Thirteen.counterexample
LEAN
