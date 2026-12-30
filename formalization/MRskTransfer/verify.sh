#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake --wfail build
lake env lean -DwarningAsError=true Checks.lean
lake env leanchecker --verbose MRskTransfer.Geometry
lake env leanchecker --verbose MRskTransfer.Identity
