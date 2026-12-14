"""Replay a selection of local modules. Hash checks cover the transitive
local input graph. The result is distinct from leanchecker and upstream CI.
Pass a directory of verified lean/olean files and the batch names in order.
Provide Mathlib in LEAN_PATH, as for the original build.
"""
from pathlib import Path
import subprocess,sys,os,json,re,hashlib
work=Path(sys.argv[1]).resolve()
d=Path(__file__).resolve().parent
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join([str(work),os.environ.get('LEAN_PATH','')])
env['LEAN_NUM_THREADS']='1'
specific=sys.argv[2:]
if not specific or len(set(specific))!=len(specific):raise ValueError('empty or repeated target')
meta=json.loads((d/'checked.json').read_text())['modules']
seen=set()
pre=[]
def sha(f):
    with f.open('rb') as fd:return hashlib.file_digest(fd,'sha256').hexdigest()
def visit(n):
    if n.startswith(('Mathlib','Lean.','Std.')) or n in seen:return
    seen.add(n)
    t=meta[n]
    f=work/(n+'.lean')
    if not t['lean'] or sha(f)!=t['source_sha256'] or sha(f.with_suffix('.olean'))!=t['olean_sha256']:
        raise ValueError(n+' mismatched local build')
    for m in re.findall(r'^import ([\w.]+)',f.read_text(),re.M):
        if m not in specific and not m.startswith(('Lean.','Std.','Mathlib')) and m not in pre:pre.append(m)
        visit(m)
    if n not in specific and not t['leanchecker']:raise ValueError(n+' missing separate base check')
for n in specific:visit(n)
print('IMPORTS',pre,flush=True)
for f,argv in [('ReplayBatch.lean',pre+['--replay']+specific),('Skipped.lean',specific)]:
    subprocess.run(['lean','-j1','--run',str(d/f),*argv],cwd=work,env=env,check=True)
