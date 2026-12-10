#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
python3 refined_charge.py
python3 source_witness.py
python3 prime_power_extension.py
