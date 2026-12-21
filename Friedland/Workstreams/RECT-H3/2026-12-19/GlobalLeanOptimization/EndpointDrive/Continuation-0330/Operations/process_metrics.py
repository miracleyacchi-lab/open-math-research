#!/usr/bin/env python3
import resource
import subprocess
import sys
import time

started=time.monotonic()
r=subprocess.run(sys.argv[1:],check=False)
elapsed=time.monotonic()-started
peak=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
code=r.returncode if r.returncode >= 0 else 128-r.returncode
print(f'wall={elapsed:.3f} peakKiB={peak} exit={code}',flush=True)
raise SystemExit(code)
