"""Run one authorized Lean command; report actual Linux child max RSS and time.
The caller holds the shared lock. Timeout terminates only this child's process group."""
import os, resource, signal, subprocess, sys, time
if len(sys.argv)<3: raise SystemExit('usage: run_monitored.py timeout_seconds command ...')
limit=float(sys.argv[1]); cmd=sys.argv[2:]
print('monitored_command='+' '.join(cmd),flush=True)
t0=time.monotonic(); p=subprocess.Popen(cmd,start_new_session=True)
peak=0; deadline=t0+limit; timedout=False
try:
 while p.poll() is None:
  try:
   with open(f'/proc/{p.pid}/status') as f:
    for line in f:
     if line.startswith(('VmHWM:','VmRSS:')): peak=max(peak,int(line.split()[1]))
  except (FileNotFoundError,ProcessLookupError): pass
  if time.monotonic()>=deadline:
   timedout=True
   os.killpg(p.pid,signal.SIGTERM)
   try: p.wait(10)
   except subprocess.TimeoutExpired: os.killpg(p.pid,signal.SIGKILL);p.wait()
   break
  time.sleep(.2)
finally:
 if p.poll() is None:
  os.killpg(p.pid,signal.SIGTERM)
  try: p.wait(10)
  except subprocess.TimeoutExpired: os.killpg(p.pid,signal.SIGKILL);p.wait()
r=resource.getrusage(resource.RUSAGE_CHILDREN)
code=124 if timedout else p.returncode
# ru_maxrss is KiB on Linux and includes kernel-measured peak of waited child.
print(f'monitored_exit={code} elapsed_s={time.monotonic()-t0:.3f} peak_rss_kib={max(peak,r.ru_maxrss)} proc_sample_kib={peak} rusage_peak_kib={r.ru_maxrss} user_s={r.ru_utime:.3f} system_s={r.ru_stime:.3f}',flush=True)
raise SystemExit(128-code if code<0 else code)
