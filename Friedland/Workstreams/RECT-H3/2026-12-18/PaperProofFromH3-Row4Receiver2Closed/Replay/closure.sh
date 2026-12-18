#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
R=/workspace/scratch/2ad3bf610b58/h3-recovery101
export PATH="$R/lean/bin:$PATH" LEAN_PATH="/tmp/h3-near134-compose/obj:/tmp/h3-near133-selector/release:/tmp/h3-analytic104/obj:/tmp/h3-near132-geometry/release:/tmp/h3-smallwide131-pure/release:/tmp/h3-canonical-recover103/obj:/tmp/h3-contact107:/tmp/h3-projective-exact107:/tmp/h3-third-audit:$R/mathlib/.lake/build/lib/lean"
for p in "$R/mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done

export LEAN_PATH="$PWD:/tmp/h3-r2-data173:/tmp/h3-r2-middle-align173:/tmp/h3-r2-physical172:/tmp/h3-r2-reindex172:/tmp/h3-frozen-poly172:/tmp/h3-frozen-successor171:/tmp/h3-nested-successor170:/tmp/h3-r2-middle171:/tmp/h3-split-r2-nested-third170:/tmp/h3-pilot168:/tmp/h3-split-r2-unit-third169:/tmp/h3-split-r1-unit-third168:/tmp/h3-receiver1-nested167:/tmp/h3-receiver1-nested167:/tmp/h3-receiver165:/tmp/h3-owner13-164:/tmp/h3-receiver-slice166:/tmp/h3-nested-origin165:/tmp/h3-unit-origin165:/tmp/h3-split-unit-third165:/tmp/h3-owner13-164:/tmp/h3-split-162:/tmp/h3-split-physical161:/tmp/h3-split-receiver0-2527-164:/tmp/h3-split-nested-receipt164:/tmp/h3-split-third-segment163:/tmp/h3-split-receiver0-2527-164:/tmp/h3-split-162:/tmp/h3-split-physical161:/tmp/h3-split-slot09-third161:/tmp/h3-sixone140-core:/tmp/h3-sixone137:/tmp/h3-split-seat-codec160:/tmp/h3-split-polynomial160:/tmp/h3-split-reverse153:/tmp/h3-split-index159:/tmp/h3-split-seat-special159:/tmp/h3-smallwide-rep149:/tmp/h3-split-readback158:/tmp/h3-split-roster158:/tmp/h3-split-affine155:/tmp/h3-split-top154:/tmp/h3-split-compare157:/tmp/h3-split-actual153:/tmp/h3-split-valuation152:$LEAN_PATH"
(
 flock -w 250 9
 python3 - <<'PY'
import os,sys,time,subprocess
name=os.environ["MODULE"]
for stage,cmd in (
 ("strict",["lean","-j1","-M3350","-DwarningAsError=true","-o",name+".olean",name+".lean"]),
 ("kernel",["leanchecker","-v",name])
):
 def available():
  return int(next(x.split()[1] for x in open("/proc/meminfo") if x.startswith("MemAvailable:")))
 while available()<4450000: time.sleep(2)
 start=time.monotonic();p=subprocess.Popen(["timeout","65",*cmd])
 _,status,u=os.wait4(p.pid,0);p.returncode=os.waitstatus_to_exitcode(status)
 print(stage, "exit",p.returncode, "seconds",round(time.monotonic()-start,3), "peak_rss_kib",u.ru_maxrss, flush=True)
 if p.returncode:sys.exit(p.returncode)
PY
) 9</tmp/h3-wave101-lean.lock
