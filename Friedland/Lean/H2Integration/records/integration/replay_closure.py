"""Additional whole-closure replay over a single clean Mathlib environment.
Run with the same Lean installation and Mathlib search path as the build.
The printed hashes describe the objects used. This is not the upstream CLI.
"""
import hashlib,os,re,subprocess,sys
from pathlib import Path

def closure(root,last):
    seen={}
    for_name=lambda n: root / (n+'.lean')
    def visit(n):
        if n in seen or n.split('.')[0] in ('Mathlib','Lean','Std','Init'):
            return
        src=for_name(n).read_bytes()
        for name in re.findall(r'^import ([\w.]+)',src.decode(),re.M):
            visit(name)
        obj=(root/(n+'.olean')).read_bytes()
        seen[n]=(hashlib.sha256(src).hexdigest(),hashlib.sha256(obj).hexdigest())
    visit(last)
    return seen

if __name__=='__main__':
    root=Path(sys.argv[1]).resolve()
    last=sys.argv[2] if len(sys.argv)>2 else 'JointPaths'
    seen=closure(root,last)
    for name,(src,obj) in seen.items():
        print('INPUT',name,src,obj)
    print('BEGIN',last,len(seen),flush=True)
    env=dict(os.environ,LEAN_PATH=str(root)+os.pathsep+os.environ.get('LEAN_PATH',''))
    command=['lean','-DwarningAsError=true','--run',str(Path(__file__).with_name('ReplayClosure.lean').resolve()),*seen]
    subprocess.run(command,cwd=root,env=env,check=True)
    if closure(root,last)!=seen:raise RuntimeError('Inputs changed during replay')
    print('STABLE',last,len(seen),flush=True)
