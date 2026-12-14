"""Materialize and check the complete rectangular draft tree, independently of SQ.
Checks all source hashes, the step and reduction paths, and parent links.
This is NOT the full Lean check. No remote operation is performed.
"""
from assemble_parent import BASE,HERE,TARGET,sha,blob
from assemble_pieces import build
from pathlib import Path
import argparse, json, tempfile, subprocess

def assembled(work):
    info=json.loads((BASE/'partial/evidence/manifest.json').read_bytes())
    start=TARGET+'.R2'
    files={}
    for f in [f'proofs/{start}.H1.lean',f'reductions/{start}.lean']:
        files[f]=(BASE/'partial'/f).read_bytes()
        if blob(files[f])!=info['submission'][f]:raise ValueError(f)
    for f in (HERE/'reductions').glob(start+'.*.lean'):
        files['reductions/'+f.name]=f.read_bytes()
    for prefix in ('','zero_'):
        recipes=json.loads((HERE/(prefix+'pieces.json')).read_bytes())
        for f,r in recipes.items():
            if f in files:raise ValueError(f)
            files[f]=build(r,work).encode()
    return files,info

def route(work,dest,up,prior=None):
    files,info=assembled(work)
    evidence={'upstream':info['upstream'],'mode':'--batch-lint-only','root':TARGET,
              'full_check':False,'files':{}}
    if prior and (prior['upstream'],prior['mode'])!=(info['upstream'],evidence['mode']):
        raise ValueError('Upstream or verification mode changed')
    with tempfile.TemporaryDirectory() as tmp:
        p=Path(tmp)
        for f,h in info['official_inputs'].items():
            b=(up/f).read_bytes()
            if blob(b)!=h:raise ValueError('Official input: '+f)
            (p/f).parent.mkdir(exist_ok=True,parents=True)
            (p/f).write_bytes(b)
        extra='tools/large_proofs.txt'
        if (up/extra).exists():(p/extra).write_bytes((up/extra).read_bytes())
        for f,b in files.items():
            if len(b)>512*1024:raise ValueError('Oversize: '+f)
            (p/f).parent.mkdir(exist_ok=True,parents=True)
            (p/f).write_bytes(b)
        def visit(step,parent,chain):
            options=[f for f in files if f=='proofs/'+step+'.lean' or
                f.startswith('reductions/'+step+'.R') and f[len('reductions/'+step+'.R'):-5].isdigit()]
            if len(options)!=1:raise ValueError('Missing or ambiguous step '+step)
            name=options[0]
            h=sha(files[name])
            cumul=sha((chain+h).encode())
            old=prior['files'].get(name) if prior else None
            if old and old.get('chain')==cumul and old.get('lint') is True:
                rec=old
            else:
                subprocess.run(['bash','tools/check.sh',name,'verdict.json','--batch-lint-only'],cwd=p,check=True)
                verdict=json.loads((p/'verdict.json').read_bytes())
                if not verdict['ok'] or verdict['file']!=name:raise ValueError(name)
                if parent and verdict['prerequisite']!=parent:raise ValueError((name,parent,verdict))
                rec={'bytes':len(files[name]),'sha256':h,'chain':cumul,'parent':parent,
                     'children':len(verdict.get('hypotheses',[])),'lint':True}
            evidence['files'][name]=rec
            for i in range(1,1+rec['children']):visit(name[11:-5]+'.H'+str(i),name,cumul)
        visit(TARGET,None,info['upstream'])
    if set(evidence['files'])!=set(files):raise ValueError('Unreachable file')
    evidence['reductions']=sum(x.startswith('reductions/') for x in files)
    evidence['proofs']=len(files)-evidence['reductions']
    for f,b in files.items():
        (dest/f).parent.mkdir(exist_ok=True,parents=True)
        if (dest/f).exists() and (dest/f).read_bytes()!=b:raise FileExistsError(dest/f)
        (dest/f).write_bytes(b)
    (dest/'route.json').write_text(json.dumps(evidence,indent=2)+'\n')
    print('Static tree:',evidence['reductions'],'reductions,',evidence['proofs'],'proofs. Full checker not included.')

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('work',type=Path)
    p.add_argument('dest',type=Path)
    p.add_argument('--upstream',type=Path,required=True)
    p.add_argument('--reuse',type=Path,help='Matching prior route.json. Changes invalidate descendants.')
    a=p.parse_args()
    route(a.work,a.dest,a.upstream,json.loads(a.reuse.read_bytes()) if a.reuse else None)
