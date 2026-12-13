#!/usr/bin/env bash
# Build the library and print the axioms of the main theorems.
# Expected: only [propext, Classical.choice, Quot.sound].
# Statement.lean contains sorry by design (it is the bare statement) and is not part of the default build.
set -euo pipefail
cd "$(dirname "$0")/.."
lake exe cache get          # download prebuilt Mathlib for the pinned commit
lake build
for f in Checks/Axioms*.lean; do echo "== $f"; lake env lean "$f"; done
if grep -nE '\b(sorry|admit|native_decide|axiom)\b|implemented_by|extern' HardinDiffSum/FULL_PROOF.lean HardinDiffSum/Two.lean HardinDiffSum/Three.lean | grep -v -- '--'; then
  echo "FAIL: forbidden token"; exit 1; fi
(cd HardinDiffSum && sha256sum -c ../SHA256SUMS)
echo PASS
