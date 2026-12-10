#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
g++ -std=c++17 -O3 fast_gap.cpp -o gap
./gap 2 61 62
python3 resume_gap.py 61 66
