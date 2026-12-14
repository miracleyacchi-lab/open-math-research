"""Verify the provenance of partial results without scheduling Lean jobs.
An explicit --report prints gaps for checkpointing and still returns a
nonzero code if any module lacks a leanchecker success. Lean.Environment
replays on the same source and object are counted separately."""
from pathlib import Path
import argparse,hashlib,json,re,sys,subprocess
here=Path(__file__).resolve().parent

def sha(path):
    h=hashlib.sha256()
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1<<20),b''):h.update(b)
    return h.hexdigest()

def report(work,root,objects):
    checked=json.loads((here/'checked.json').read_text())
    meta=checked['modules']
    records=(here/'closure-partial.txt').read_text()
    matches=re.findall(r'^(\w+) (\d+) ([0-9a-f]{64}) ([0-9a-f]{64})$',records,re.M)
    secondary={m:(a,b) for m,n,a,b in matches}
    seen=set()
    result={'target':root,'source_and_olean' if objects else 'source_only':True,
        'toolchain':checked['toolchain'],'mathlib':checked['mathlib'],
        'manifest_sha256':sha(here/'checked.json'),'leanchecker':[],
        'environment_replay_only':[],'build_only':[],'axiom_reports':[]}
    def visit(m):
        if m in seen or m.startswith(('Mathlib','Lean.','Std.')):return
        seen.add(m)
        f=work/(m+'.lean')
        x=meta[m]
        if not x['lean'] or sha(f)!=x['source_sha256']: raise ValueError(m+' failed build or changed source')
        if objects and sha(f.with_suffix('.olean'))!=x['olean_sha256']: raise ValueError(m+' changed object')
        src=f.read_text()
        if re.search(r'^#print axioms ',src,re.M):
            subprocess.run([sys.executable,'-B',str(here.parents[1]/'audit.py'),str(f),str(here/x['axiom_log'])],check=True,stdout=subprocess.DEVNULL)
            result['axiom_reports'].append(m)
        if x['leanchecker']:kind='leanchecker'
        elif secondary.get(m)==(x['source_sha256'],x['olean_sha256']):kind='environment_replay_only'
        else:kind='build_only'
        result[kind].append(m)
        for dep in re.findall(r'^import ([\w.]+)',src,re.M):visit(dep)
    visit(root)
    result['total']=len(seen)
    return result

def main():
    p=argparse.ArgumentParser()
    p.add_argument('work',type=Path)
    p.add_argument('root')
    p.add_argument('--objects',action='store_true')
    p.add_argument('--report',type=Path)
    a=p.parse_args()
    data=report(a.work,a.root,a.objects)
    if a.report:a.report.write_text(json.dumps(data,indent=2)+'\n')
    print(a.root,'verified builds',data['total'],{k:len(v) for k,v in data.items() if isinstance(v,list)})
    if data['build_only'] or data['environment_replay_only']:sys.exit(1)
if __name__=='__main__':main()
