#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python verify_a4_base.py
python verify_step.py
python verify_integer_minor.py
sha256sum -c SHA256SUMS
