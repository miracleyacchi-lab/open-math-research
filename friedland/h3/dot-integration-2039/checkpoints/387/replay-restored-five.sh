#!/bin/bash
set -euo pipefail
R=/workspace/scratch/2ad3bf610b58
D=/workspace/scratch/2ad3bf610b58/h3-dot-2039/separate-uniform-five-restore-0312
B=/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base/v
cd "$B"
source env65.sh
export LEAN_PATH="$D:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/fa1335-generic-geometry-C-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/fa1335-generic-geometry-B-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/fa1335-generic-geometry-A-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/fa1335-generic-packet-core-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/fa1335-rate-support57-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/selected-DP29-stage-C2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/selected-DP29-stage-B2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/selected-DP29-stage-A2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-integration-verified/selected-finite-core-2039-v1:/workspace/scratch/2ad3bf610b58/h3-dot-base-recovery/base/old/math-full:$LEAN_PATH" MIMALLOC_PURGE_DELAY=0
cd "$D"
exec 9>"$R/h3-dot-lean.lock"
flock -n 9
# gate (lower bound same as approved current short checks)
python - <<'INNER'
import re,shutil
from pathlib import Path
assert int(re.search(r'^MemAvailable:\s+(\d+)',open('/proc/meminfo').read(),re.M).group(1)) >= 6815744
assert shutil.disk_usage(Path.cwd()).free >= 1614807040
INNER
ulimit -s 262144
python "$R/h3-dot-integration-candidates/run_monitored.py" 90 lean --load-dynlib="$B/runtime/n.so" -j1 -M4800 -DwarningAsError=true -Ddebug.skipKernelTC=false -o SelectedFiveRestoreAudit2039.olean SelectedFiveRestoreAudit2039.lean > restore.strict.log 2>&1
python "$R/h3-dot-integration-candidates/run_monitored.py" 90 leanchecker -v SelectedActualFAUniformStage0052039 > restore.final.K.log 2>&1
python "$R/h3-dot-integration-candidates/run_monitored.py" 90 leanchecker -v SelectedFiveRestoreAudit2039 > restore.audit.K.log 2>&1
printf 'strict_exit=0\nfinal_K_exit=0\naudit_K_exit=0\n' > restore.status.txt
