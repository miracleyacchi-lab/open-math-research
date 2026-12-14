"""Compile a group with one import of the full project and one replay.

Shared definitions come from the first verified seed bundle. All further
groups share that one module, never each other's declarations. This is
a research build. The official checker is a separate step.
"""
import argparse,hashlib,json,os,re,subprocess,sys
from pathlib import Path
from assemble_case import bundle
from finish_square import formats,check_table,endpoint
from verify_panels import FLAGS,hashed,HERE

ANCHOR='8_33'
BASE='Bundle'+ANCHOR

def separate(raw):
    imports=re.findall(r'^import (\w+)$',raw,re.M)
    body=re.sub(r'^import \w+\n','',raw,flags=re.M)
    return imports,body

def shared(d):
    return ''.join('\nsection\n'+'\n'.join(l for l in (d/(m+'.lean')).read_text().splitlines()
                  if not l.startswith('import ')).strip()+'\nend\n'
                  for m in ['WeightProof','SeedRecord','SeedClosing'])

def grouped(d,w,keys,walk=False,segmented=False,partition=False):
    if not keys or len(set(keys))!=len(keys) or ANCHOR in keys:raise ValueError(keys)
    deps=[BASE]
    body=[]
    common=shared(d)
    for k in keys:
        if segmented or partition:
            imports,s=separate(bundle(d,k,w,segmented=True,partition=partition))
        else:
            imports,s=separate(bundle(d,k,w,walk=True) if walk else bundle(d,k,w))
        if not s.startswith(common):raise ValueError('Changed common declarations '+k)
        for n in imports:
            if n!='PanelSound' and n not in deps:deps.append(n)
        body.append(s[len(common):])
    return ''.join('import '+n+'\n' for n in deps)+''.join(body)

def closure(d,w,raw,roots=None):
    catalog={} if roots is None else roots
    def visit(src):
        for name in re.findall(r'^import ([\w.]+)',src,re.M):
            if name.split('.')[0] in ['Lean','Init','Std','Mathlib']:continue
            if name in catalog:continue
            if name in ('PanelBase','TWeight') or name.startswith(('TestClose','Dev')):
                raise ValueError('Isolated test dependency '+name)
            folder=d if (d/(name+'.lean')).is_file() else w
            f=folder/(name+'.lean')
            o=f.with_suffix('.olean')
            if folder==w:
                ok=f.with_suffix('.ok')
                lg=f.with_suffix('.log')
                if not ok.exists() or not f.with_suffix('.kernel').is_file():
                    raise ValueError('Missing arithmetic check '+name)
                if ok.read_text()!=''.join(hashed(p)+'  '+p.name+'\n' for p in [f,o,lg]):
                    raise ValueError('Stale arithmetic check '+name)
            catalog[name]={'source':hashed(f),'olean':hashed(o)}
            visit(f.read_text())
    visit(raw)
    return catalog

def receipt(d,w,name,raw,keys,env,version,bootstrap=False):
    paths={k:d/(name+ext) for k,ext in [('source','.lean'),('olean','.olean'),('axioms','.log'),('replay','.kernel')]}
    f=paths['source']
    if f.exists() and f.read_text()!=raw:raise ValueError('Source conflict '+name)
    ref=d/(name+'.group.json')
    deps=closure(d,w,raw)
    lock={p:hashed(HERE.parents[3]/p) for p in ('lean-toolchain','lake-manifest.json')}
    sig=dict(keys=keys,version=version,flags=FLAGS,project=lock,dependencies=deps)
    if ref.is_file():
        r=json.loads(ref.read_bytes())
        if r.get('inputs')==sig and r.get('leanchecker') is True and all(
          hashed(p)==r['outputs'][k] for k,p in paths.items()):
            print('Reused',name,flush=True)
            return
        raise ValueError('Stale receipt '+name)
    if not f.exists():f.write_text(raw)
    partial=d/(name+'.elaborated.json')
    def stage():
        return dict(inputs=sig,outputs={k:hashed(paths[k]) for k in ['source','olean','axioms']})
    if bootstrap:
        if name!=BASE:raise ValueError(name)
        ok=d/(name+'.passed')
        if ok.read_text()!=''.join(hashed(paths[k])+'  '+paths[k].name+'\n' for k in ['source','olean','axioms']):
            raise ValueError('Missing or stale initial check')
    elif partial.is_file():
        if json.loads(partial.read_bytes())!=stage():raise ValueError('Stale elaboration '+name)
        print('Reused strict Lean',name,flush=True)
    else:
        print('Strict Lean',name,keys,flush=True)
        with paths['axioms'].open('w') as log:
            subprocess.run(['lean',*FLAGS,'-o',paths['olean'].name,f.name],stdout=log,
                           stderr=subprocess.STDOUT,cwd=d,env=env,check=True)
    subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(paths['axioms'])],check=True)
    if not bootstrap:
        if f.read_text()!=raw or closure(d,w,raw)!=deps:raise ValueError('Input changed during elaboration')
        marker=stage()
        if not partial.exists():
            tmp=partial.with_suffix('.tmp')
            tmp.write_text(json.dumps(marker,indent=2)+'\n')
            tmp.replace(partial)
        print('Kernel replay',name,flush=True)
        with paths['replay'].open('w') as log:
            subprocess.run(['leanchecker',name],stdout=log,stderr=subprocess.STDOUT,cwd=d,env=env,check=True)
        if marker!=stage():raise ValueError('Changed object during kernel replay '+name)
    if f.read_text()!=raw or closure(d,w,raw)!=deps:raise ValueError('Input changed during build')
    rec=dict(inputs=sig,outputs={k:hashed(p) for k,p in paths.items()},leanchecker=True)
    tmp=ref.with_suffix('.tmp')
    tmp.write_text(json.dumps(rec,indent=2)+'\n')
    tmp.replace(ref)
    print('Verified',name,flush=True)

def run():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('project',type=Path)
    ap.add_argument('numbers',type=Path)
    ap.add_argument('keys',nargs='*')
    ap.add_argument('--emit',type=Path,help='Write a draft only, without running checks.')
    ap.add_argument('--finish',action='store_true',help='Require every verified group and check the endpoint.')
    ap.add_argument('--walk',action='store_true',help='Use the ordered panel traversal for new groups')
    ap.add_argument('--segmented',action='store_true',help='Use ordered panel and weight segments of at most 32 rows')
    ap.add_argument('--partition',action='store_true',help='Also bound the last two comparisons per row interval')
    a=ap.parse_args()
    d=a.project.resolve()
    w=a.numbers.resolve()
    keys,tab=formats()
    check_table(d,tab)
    if a.finish and (a.keys or a.emit):raise ValueError('Endpoint takes no keys or draft option')
    if any(k not in keys for k in a.keys):raise ValueError(a.keys)
    if a.emit:
        raw=grouped(d,w,a.keys,a.walk,a.segmented,a.partition)
        with a.emit.open('x') as f:f.write(raw)
        print('Draft only',a.emit,len(raw.encode()))
        return
    env=dict(os.environ)
    env['LEAN_NUM_THREADS']='1'
    env['LEAN_PATH']=os.pathsep.join([str(d),str(w),env.get('LEAN_PATH','')])
    version=subprocess.check_output(['lean','--version'],cwd=d,env=env,text=True).strip()
    receipt(d,w,BASE,bundle(d,ANCHOR,w),[ANCHOR],env,version,(d/(BASE+'.passed')).is_file())
    def check_group(ks):
        name='SeedGroup'+'_'.join(str(keys.index(k)) for k in ks)
        src=d/(name+'.lean')
        walk='import PanelWalk\n' in src.read_text() if src.exists() else a.walk
        segmented='import PanelSplit\n' in src.read_text() if src.exists() else a.segmented
        partition='def matchPivotRow ' in src.read_text() if src.exists() else a.partition
        receipt(d,w,name,grouped(d,w,ks,walk,segmented,partition),ks,env,version)
        return name
    if a.keys:check_group(a.keys)
    if not a.finish:return
    pending=set(keys)-{ANCHOR}
    groups=[]
    for r in sorted(d.glob('SeedGroup*.group.json')):
        ks=json.loads(r.read_bytes())['inputs']['keys']
        if not set(ks)<=pending:raise ValueError('Duplicate or unrelated group '+r.name)
        name=check_group(ks)
        if r.name!=name+'.group.json':raise ValueError(r.name)
        groups.append(name)
        pending.difference_update(ks)
    if pending:raise ValueError('Missing cases '+str(sorted(pending)))
    common=endpoint(keys)
    raw=''.join('import '+name+'\n' for name in [BASE,*groups])
    raw+=common[common.index('namespace '):common.index('theorem verified_')]
    raw+=common[common.index('theorem all_cases'):]
    receipt(d,w,'SquareEndpoint',raw,keys,env,version)
    guard=(HERE.parent/'records/integration/square_groups/ReviewSquare.lean').read_text()
    if not guard.startswith('import SquareAssembly\n'):raise ValueError('Wrong review module')
    guard=guard.replace('import SquareAssembly\n','import SquareEndpoint\n',1)
    receipt(d,w,'ReviewSquare',guard,keys,env,version)
    if (d/'ReviewSquare.log').read_text().count('OMA guard: ok')!=1:
        raise ValueError('Missing exact square statement guard')

if __name__=='__main__':run()
