from pathlib import Path
import concurrent.futures, hashlib, json, os, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'replay_logs'
OUT.mkdir(exist_ok=True)
TASKS=[('generic-overmarked-core','scan.py'),('generic-overmarked-core','family.py'),('generic-overmarked-core','verify.py'),('multiple-owner-core','verify.py'),('multiple-owner-core','scan.py')]

def run(task):
    folder,filename=task
    source=ROOT/'replay_sources'/folder/filename
    data=source.read_bytes()
    tag=folder+'_'+source.stem
    stdout=OUT/(tag+'.log')
    env=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1')
    started=time.monotonic()
    with stdout.open('wb') as stream:
        result=subprocess.run([sys.executable,'-u',filename],cwd=source.parent,env=env,stdout=stream,stderr=subprocess.STDOUT)
    output=stdout.read_bytes()
    record=dict(tag=tag,exit_code=result.returncode,elapsed_seconds=round(time.monotonic()-started,3),source=str(source),source_git_blob=hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),source_sha256=hashlib.sha256(data).hexdigest(),stdout=str(stdout),stdout_sha256=hashlib.sha256(output).hexdigest())
    (OUT/(tag+'.json')).write_text(json.dumps(record,indent=2)+'\n')
    print(json.dumps(record),flush=True)
    return record

with concurrent.futures.ThreadPoolExecutor(max_workers=3) as pool:
    results=list(pool.map(run,TASKS))
(OUT/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
assert all(r['exit_code']==0 for r in results),results
