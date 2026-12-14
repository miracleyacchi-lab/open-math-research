"""Incremental kernel replay on previously built research modules.

From this directory run python3 -B replay_batch.py BUILD LOG NAME...
with the same LEAN_PATH as verify.py. Arguments after LOG must be in
dependency order. Base modules must have separate leanchecker records.
This records Lean.Environment.replay, never a leanchecker approval.
"""
from pathlib import Path
import json,os,sys,subprocess,re,hashlib,argparse

here=Path(__file__).resolve().parent
def sha(f):
    h=hashlib.sha256()
    with f.open('rb') as fd:
        for b in iter(lambda:fd.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def run(work,out,names):
    work=work.resolve()
    doc=json.loads((here/'checked.json').read_text())
    meta=doc['modules']
    if not names or len(set(names))!=len(names):raise ValueError('empty or duplicate inputs')
    base=[]
    seen=set()
    def visit(n):
        if n.startswith(('Lean.','Std.','Mathlib')) or n in seen:return
        seen.add(n)
        f=work/(n+'.lean')
        t=meta[n]
        if not t['lean'] or sha(f)!=t['source_sha256'] or sha(f.with_suffix('.olean'))!=t['olean_sha256']:
            raise ValueError('build or hash mismatch for '+n)
        if n not in names and not t['leanchecker']:
            raise ValueError('missing independently checked base '+n)
        for dep in re.findall(r'^import ([\w.]+)',f.read_text(),re.M):
            if dep not in names and not dep.startswith(('Lean.','Std.','Mathlib')) and dep not in base:
                base.append(dep)
            visit(dep)
    for name in names:visit(name)
    env=os.environ.copy()
    paths=[str(Path(p).resolve()) for p in env.get('LEAN_PATH','').split(os.pathsep) if p]
    env.update(LEAN_PATH=os.pathsep.join([str(work)]+paths),LEAN_NUM_THREADS='1')
    runner=here/'ReplayBatch.lean'
    args=['lean','--run',str(runner),*base,'--replay',*names]
    result=subprocess.run(args,cwd=work,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if result.returncode:raise RuntimeError(result.stdout[-2500:])
    rows=re.findall(r'^REPLAYED (\w+) (\d+)$',result.stdout,re.M)
    if [m for m,_ in rows]!=names or not re.search(r'^OK '+str(len(names))+r' modules \d+ constants 0 unsafe or partial',result.stdout,re.M):
        raise RuntimeError('replay incomplete or unsafe declarations present\n'+result.stdout[-2500:])
    proof={'runner_sha256':sha(runner),'toolchain':doc['toolchain'],'mathlib':doc['mathlib'],
           'base':base,'replayed':dict(rows),'hashes':{m:[meta[m]['source_sha256'],meta[m]['olean_sha256']] for m in sorted(seen)},
           'output':result.stdout}
    out.write_text(json.dumps(proof,indent=2)+'\n')
    print(result.stdout,end='')
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('log',type=Path)
    p.add_argument('names',nargs='+')
    a=p.parse_args()
    run(a.work,a.log,a.names)
