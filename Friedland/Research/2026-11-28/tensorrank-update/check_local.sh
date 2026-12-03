#!/usr/bin/env bash
set -euo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
cd "$HOME/open-math-agents"
ID='Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2'
cp "$HERE/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R1.lean" "reductions/$ID.R1.lean"
cp "$HERE/Arxiv.0805.3777.isGenericRank_of_le_critical.R1.H2.R1.H2.R1.H1.lean" "proofs/$ID.R1.H1.lean"
echo '=== REDUCTION ==='
bash tools/oma.sh check "$ID.R1"
echo '=== FINITE 7x8x8 PROOF ==='
bash tools/oma.sh check "$ID.R1.H1"
