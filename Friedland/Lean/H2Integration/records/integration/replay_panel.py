"""Promote only successful leanchecker executions with a complete module list.
Do not treat environment-only checks as leanchecker runs. The input binaries
must be those of the locked research build.
"""
from pathlib import Path
import argparse,fcntl,hashlib,os,json,re,subprocess

def digest(f):
    with f.open('rb') as handle:return hashlib.file_digest(handle,'sha256').hexdigest()
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('work',type=Path)
    ap.add_argument('--size',type=int,default=6)
    ap.add_argument('--modules',nargs='+')
    ap.add_argument('--lock',type=Path)
    ap.add_argument('--plan',action='store_true')
    a=ap.parse_args()
    here=Path(__file__).resolve().parent
    w=a.work.resolve()
    stats=json.loads((here/'panel_dependencies.json').read_bytes())
    doc=json.loads((here/'checked.json').read_bytes())
    db=doc['modules']
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(w)+os.pathsep+os.environ['LEAN_PATH'])
    version=subprocess.check_output(['lean','--version'],env=env,text=True,cwd=w).strip()
    if doc['toolchain'].split(':')[-1].lstrip('v') not in version:raise ValueError(version)
    pool=stats['environment_replay_only']+stats['build_only']
    if a.size<=0:raise ValueError('Batch size')
    names=a.modules or stats['environment_replay_only']
    def inputs(keys):
        result={}
        def visit(n):
            if n in result or n.split('.')[0] in ('Mathlib','Init','Lean','Std'):return
            entry=db[n]
            f=w/(n+'.lean')
            if not entry['lean']:raise ValueError(n)
            for path,key in [(f,'source_sha256'),(f.with_suffix('.olean'),'olean_sha256')]:
                if digest(path)!=entry[key]:raise ValueError('Changed file '+str(path))
            result[n]=[entry['source_sha256'],entry['olean_sha256']]
            for m in re.findall(r'^import ([\w.]+)',f.read_text(),re.M):visit(m)
        for n in keys:visit(n)
        return result
    if set(names)-set(pool) or len(names)!=len(set(names)):raise ValueError('Unrelated or duplicate target')
    todo=[n for n in names if not db[n]['leanchecker'] and not (w/(n+'.kernel.ok')).exists()]
    todo.sort(key=lambda n:(w/(n+'.olean')).stat().st_size)
    print('Pending',len(todo),*todo,flush=True)
    batches=[todo[i:i+a.size] for i in range(0,len(todo),a.size)]
    if a.plan:return
    for keys in batches:
        with (a.lock or w/'replay_panel.lock').open('a+') as mutex:
            fcntl.flock(mutex,fcntl.LOCK_EX)
            keys=[n for n in keys if not (w/(n+'.kernel.ok')).exists()]
            if not keys:continue
            before=inputs(keys)
            cmd=['leanchecker','--verbose',*keys]
            print('Checking',*keys,flush=True)
            res=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=w)
            messages=res.stdout.decode()
            actual=re.findall(r'^replaying (\w+)$',messages,re.M)
            if res.returncode or sorted(actual)!=sorted(keys):
                raise RuntimeError((keys,res.returncode,messages[-1000:]))
            if inputs(keys)!=before:raise ValueError('Dependency changed during replay')
            rec=dict(invocation=cmd,version=version,inputs=before,output=messages,returncode=res.returncode)
            sig=hashlib.sha256(json.dumps(rec,sort_keys=True).encode()).hexdigest()
            (w/('replay_'+sig+'.json')).write_text(json.dumps(rec,indent=2)+'\n')
            for n in keys:
                (w/(n+'.kernel')).write_bytes(res.stdout)
                (w/(n+'.kernel.ok')).write_text('OK\n')
            print('Verified',*keys,sig,flush=True)
if __name__=='__main__':main()
