#!/usr/bin/env bash
set -euo pipefail
dir=$(cd "$(dirname "$0")" && pwd)
fc=${OMA_FC:-"$dir/../../.oma/formal-conjectures"}
export PATH="$(cd "$fc" && lean --print-prefix)/bin:$PATH"
cd "$fc"
export LEAN_PATH="$dir/.build:$(lake env printenv LEAN_PATH)"
cd "$dir"
mkdir -p .build/OMAStatements
for id in a357409 a357574; do
  module="OMAStatements/S_oeis_$id"
  cp "../../statements/oeis-$id.lean" ".build/$module.lean"
  (cd .build && lean -o "$module.olean" "$module.lean")
done
lean -o .build/OddMobility.olean OddMobility.lean
lean -o .build/Prediction.olean Prediction.lean
lean -o .build/Answers.olean Answers.lean
leanchecker -v OddMobility Prediction Answers
