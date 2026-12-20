import json,resource,subprocess,sys,time
t=time.monotonic()
r=subprocess.run(sys.argv[1:])
print(json.dumps({"exit":r.returncode,"wallSeconds":round(time.monotonic()-t,3),
                  "peakChildKiB":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}),flush=True)
sys.exit(r.returncode)
