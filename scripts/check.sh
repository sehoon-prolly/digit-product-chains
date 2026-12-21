#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p .cache
python3 scripts/verify.py
lake build
lake env lean --stdin <<'LEAN'
import Solution
import Lean.Elab.Command
import Lean.Util.CollectAxioms
run_cmd do
  let ref ← Lean.importModules #[{ module := `Challenge }] {}
  for n in [``DigitChains.pod, ``DigitChains.triple] do
    unless ref.find? n == (← Lean.getEnv).find? n do throwError "different definitions {n}"
  for n in [``DigitChains.four_terms, ``DigitChains.consecutive, ``DigitChains.exception36,
            ``DigitChains.large_steps, ``DigitChains.large_consecutive] do
    let some v := ref.find? n | throwError "missing {n}"
    unless v.toConstantVal == (← Lean.getConstInfo n).toConstantVal do throwError "different types {n}"
    for ax in ← Lean.collectAxioms n do
      unless [``propext,``Classical.choice,``Quot.sound].contains ax do throwError "unexpected {ax}"
    Lean.logInfo m!"Verified {n}"
LEAN
lake env leanexport Solution -- DigitChains.four_terms DigitChains.consecutive DigitChains.exception36 DigitChains.large_steps DigitChains.large_consecutive > .cache/export.jsonl
lake env con-ron --verified .cache/export.jsonl
lake env nanoda_bin nanoda.json
lake env leanchecker --fresh Solution
echo PASS
