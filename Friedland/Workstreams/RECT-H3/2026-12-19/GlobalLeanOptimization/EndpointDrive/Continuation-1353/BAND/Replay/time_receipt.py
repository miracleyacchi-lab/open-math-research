import resource
import subprocess
import sys
import time
t=time.monotonic()
p=subprocess.run(sys.argv[1:])
r=resource.getrusage(resource.RUSAGE_CHILDREN)
print(f'wall={time.monotonic()-t:.3f} cpu_user={r.ru_utime:.3f} cpu_sys={r.ru_stime:.3f} rss_kib={r.ru_maxrss} exit={p.returncode}', file=sys.stderr)
sys.exit(p.returncode if p.returncode>=0 else 128-p.returncode)
