#!/usr/bin/env bash
set -euo pipefail
B=$1; S=$B/h3-spine-2247; R=$B/h3-durable-restart
m=SharedSpineFixedPSpectrum
lake env python3 "$R/replay_unit.py" --project "$PWD" --source "$S/$m.lean" --objects "$S/obj" --store "$R/sealed" --lock "$B/h3-recovery-tools/lean.lock" --recipe "$S/replay-fixedp-spectrum-2348.sh" --position SharedSpine:fixed-P-resultant-spectrum --decl RectangularH3.SharedSpine.fixedP_simultaneous_simple_spectrum
