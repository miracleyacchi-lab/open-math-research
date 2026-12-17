#!/bin/bash
set -eu
cd -- "$(dirname -- "$0")"
R=${H3ROOT:-/workspace/scratch/2ad3bf610b58/h3-recovery101}
export PATH="$R/lean/bin:$PATH" LEAN_PATH="$PWD/obj:/tmp/h3-centered107/obj:${H3BASE:-/tmp/h3-canonical-recover103/obj}:$R/mathlib/.lake/build/lib/lean"
for p in "$R/mathlib"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$p"; done
m="$1"
mkdir -p obj logs
(
 flock 9
 while [ "$(awk '/MemAvailable/ {print $2}' /proc/meminfo)" -lt 4450000 ]; do sleep 3; done
 python3 - "$m" <<'PY'
import time,os,sys,subprocess,json
m=sys.argv[1]
with open('logs/'+m+'.usage','w') as f:
 for stage,cmd,sfx in [
  ('build',['lean','-j1','-M3350','-DwarningAsError=true','-o','obj/'+m+'.olean',m+'.lean'],'.log'),
  ('replay',['leanchecker','-v',m],'.kernel.log')]:
  now=time.monotonic()
  with open('logs/'+m+sfx,'w') as out:
   p=subprocess.Popen(cmd,stdout=out,stderr=subprocess.STDOUT)
   pid,status,u=os.wait4(p.pid,0); p.returncode=os.waitstatus_to_exitcode(status)
  row=dict(module=m,stage=stage,rc=p.returncode,seconds=round(time.monotonic()-now,3),peak_rss_kib=u.ru_maxrss)
  print(json.dumps(row));print(json.dumps(row),file=f,flush=True)
  if p.returncode:
   print(open('logs/'+m+sfx).read()[:6000]);sys.exit(p.returncode)
PY
) 9>/tmp/h3-wave101-lean.lock
