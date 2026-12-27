import resource,subprocess,time,sys
t=time.monotonic()
p=subprocess.run(sys.argv[2:])
rss=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
open(sys.argv[1],'w').write(f'elapsed={time.monotonic()-t:.3f} max_rss_KiB={rss} exit={p.returncode}\n')
raise SystemExit(p.returncode)
