#!/usr/bin/env python3
"""Check two isolated source adaptations against existing imports; not a full bundle check."""
import argparse, fcntl, hashlib, json, os, subprocess, tempfile, time
from pathlib import Path
doc=json.loads(Path(__file__).with_name('fragment484.json').read_text())
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('copies',type=Path,help='fresh stage_484.py output')
ap.add_argument('--lock',type=Path,required=True,help='same shared advisory lock as other Lean jobs')
a=ap.parse_args()
if not os.environ.get('LEAN_PATH'):raise SystemExit('set LEAN_PATH to previously built research and Mathlib imports')
data=[]
for m,h in doc['localCopies'].items():
    b=(a.copies/(m+'.lean')).read_bytes()
    if hashlib.sha256(b).hexdigest()!=h:raise SystemExit('changed input: '+m)
    with tempfile.TemporaryDirectory(prefix='adapt-h3-') as work, a.lock.open('a') as lock:
        d=Path(work)
        (d/(m+'.lean')).write_bytes(b)
        env=dict(os.environ, LEAN_PATH=work+os.pathsep+os.environ['LEAN_PATH'], LEAN_NUM_THREADS='1')
        fcntl.flock(lock,fcntl.LOCK_EX)
        if int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))<4450000:
            raise SystemExit('memory guard: deferred')
        for phase,cmd in [('build',['lean','-j1','-M3350','-DwarningAsError=true','-o',m+'.olean',m+'.lean']),
                          ('replay',['leanchecker','-v',m])]:
            with (d/'out').open('wb') as out:
                t=time.monotonic()
                p=subprocess.Popen(cmd,cwd=work,env=env,stdout=out,stderr=subprocess.STDOUT)
                _,status,u=os.wait4(p.pid,0)
                p.returncode=os.waitstatus_to_exitcode(status)
            record=dict(module=m,sourceSha256=h,phase=phase,code=p.returncode,seconds=round(time.monotonic()-t,4),
                        peakRSSKiB=u.ru_maxrss,output=(d/'out').read_text()[:1800])
            print(json.dumps(record,ensure_ascii=False),flush=True)
            if p.returncode:raise SystemExit(1)
