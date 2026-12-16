import os,subprocess,sys,time
for args in sys.argv[1:]:
 t=time.monotonic()
 p=subprocess.Popen(['./run',args])
 _,w,r=os.wait4(p.pid,0)
 print(f'{args}: status={w} elapsed={time.monotonic()-t:.3f}s peakRSS={r.ru_maxrss} KiB',flush=True)
 sys.exit(1) if w else None
