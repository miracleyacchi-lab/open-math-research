#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
python audit.py > verification.new.json
cmp verification.json verification.new.json
rm verification.new.json
python verify.py > independent.new.json
cmp independent.json independent.new.json
rm independent.new.json
python pure_smooth_verify.py > pure_smooth.new.json
cmp pure_smooth.json pure_smooth.new.json
rm pure_smooth.new.json
python summarize.py > summary.new.json
cmp summary.json summary.new.json
rm summary.new.json
printf '%s\n' ALL_PACKET_ORBIT_AND_PURE_SMOOTH_CERTIFICATES_REPRODUCED
