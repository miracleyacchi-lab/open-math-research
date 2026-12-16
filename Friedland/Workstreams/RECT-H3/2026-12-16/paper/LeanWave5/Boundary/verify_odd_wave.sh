#!/usr/bin/env bash
# Usage: verify_odd_wave.sh MATHLIB lean-bin-dir COMPILED-DEPENDENCIES-LEAN-PATH
set -euo pipefail
if [[ $# != 3 ]]; then
  echo "usage: $0 MATHLIB lean-bin-dir DEPENDENCY-LEAN-PATH" >&2
  exit 2
fi
M=$(cd "$1" && pwd)
export PATH="$(cd "$2" && pwd):$PATH"
S=$(cd "$(dirname "$0")" && pwd)
D=$(mktemp -d /tmp/h3-odd-wave5.XXXXXX)
export LEAN_PATH="$D:$3"
modules=(GaleCells GaleOwners GaleBlocks GaleRestrict KneserSwaps PivotLines OddSlots OddTarget OddBudget FreeRow OddSlack OddResidual OddPairOnly DoubleReadout)
cd "$S"
sha256sum -c SHA256SUMS
for f in "${modules[@]}"; do cp "$S/$f.lean" "$D/$f.lean"; done
cd "$M"
git rev-parse HEAD
lean --version
for f in "${modules[@]}"; do
  echo "===== $f ====="
  flock /tmp/h3-lean-heavy.lock python3 - "$D" "$f" <<'PYVERIFY'
import resource
import subprocess
import sys
import time
path, module = sys.argv[1:]
start = time.monotonic()
status = subprocess.run(["lake", "env", "lean", "-j1", "-M3072",
    "-DwarningAsError=true", "--root=" + path, "-o", f"{path}/{module}.olean",
    f"{path}/{module}.lean"]).returncode
print(f"elapsed={time.monotonic()-start:.3f} s max_rss_kib={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}")
sys.exit(status)
PYVERIFY
done
