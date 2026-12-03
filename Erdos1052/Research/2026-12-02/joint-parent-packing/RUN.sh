#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
python parent_audit.py prior/refine.py
python interval_audit.py prior/refine.py
python beta_audit.py
python verify_joint.py
python relaxation.py
printf '%s\n' ALL_JOINT_PARENT_CERTIFICATES_REPRODUCED
