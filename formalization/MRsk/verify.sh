#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env lean -DwarningAsError=true Checks.lean
lake env lean -DwarningAsError=true --run CheckFiles.lean
# Each leaf module gets its own replay process, starting from its imports.
for file in MRsk/*.lean; do
  module=${file%.lean}
  lake env leanchecker --verbose "${module//\//.}"
done
