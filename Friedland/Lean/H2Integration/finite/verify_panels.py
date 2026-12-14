"""Build only missing SQ panel, scale and SeedRecord modules for a selected key.
The working directory must already contain the strict arithmetic dependencies.
The extracted-definition trials are deliberately not accepted here.
"""
import argparse, hashlib,json,os,re,subprocess,sys
from pathlib import Path
from emit_rows import HERE,sha,decode
from panel_source import source
from weight_source import render
from closing_source import build

FLAGS=['-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']

def hashed(p):
    if not p.is_file():raise FileNotFoundError(p)
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()

def context(d,src):
    # Bind both a module and its complete project import closure. External
    # dependencies are tracked by the toolchain and project lockfiles.
    seen={}
    def visit(raw,trail):
        for m in re.findall(r'^import ([\w.]+)',raw,flags=re.M):
            if m.split('.')[0] in ('Lean','Mathlib','Std','Init'):continue
            if m in trail:raise ValueError('cycle: '+m)
            if m in seen:continue
            f=d/(m+'.lean')
            seen[m]={'source':hashed(f),'object':hashed(d/(m+'.olean'))}
            visit(f.read_text(),trail|{m})
    visit(src,set())
    for p in ('lake-manifest.json','lean-toolchain'):
        f=HERE.parents[3]/p
        if f.exists():seen['project/'+p]=hashed(f)
    return seen

def check(d,name,s,toolchain):
    f=d/(name+'.lean')
    o=d/(name+'.olean')
    rec=d/(name+'.panel.json')
    log=d/(name+'.log')
    k=d/(name+'.kernel')
    if re.search(r'\b(sorry|admit|native_decide|unsafe|axiom)\b',s):
        raise ValueError('untrusted construction')
    if f.exists() and f.read_text()!=s:
        raise ValueError(f'{name} already exists with different content. Keep isolated trials in a separate build.')
    sig={'source':sha(s.encode()),'version':toolchain,'flags':FLAGS,'imports':context(d,s)}
    if rec.is_file():
        record=json.loads(rec.read_bytes())
        if (record.get('inputs')==sig and record.get('leanchecker') is True and
            all(p.is_file() and hashed(p)==record.get(key) for key,p in
                [('source',f),('olean',o),('axioms',log),('replay',k)])):
            print('Verified cache',name,flush=True)
            return record
    if not f.exists():f.write_text(s)
    print('Building',name,flush=True)
    env=dict(os.environ)
    env['LEAN_PATH']=str(d)+os.pathsep+env.get('LEAN_PATH','')
    env['LEAN_NUM_THREADS']='1'
    with log.open('w') as dest:
        subprocess.run(['lean',*FLAGS,'-o',o.name,f.name],cwd=d,env=env,stdout=dest,stderr=subprocess.STDOUT,check=True)
    subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(log)],check=True)
    with k.open('w') as dest:
        subprocess.run(['leanchecker',name],cwd=d,env=env,stdout=dest,stderr=subprocess.STDOUT,check=True)
    if hashed(f)!=sig['source'] or context(d,s)!=sig['imports']:raise ValueError('Input changed while checking')
    record={'inputs':sig,'source':hashed(f),'olean':hashed(o),'axioms':hashed(log),'replay':hashed(k),'leanchecker':True}
    tmp=rec.with_suffix('.tmp')
    tmp.write_text(json.dumps(record,indent=2)+'\n')
    tmp.replace(rec)
    return record

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('work',type=Path)
    ap.add_argument('keys',nargs='+')
    ap.add_argument('--panels-only',action='store_true')
    a=ap.parse_args()
    d=a.work.resolve()
    toolchain=subprocess.check_output(['lean','--version'],cwd=d,text=True).strip()
    t,c,inv=(json.loads(p.read_bytes()) for p in [HERE/'templates61.json',HERE/'core61.json',HERE.parent/'records/integration/inverses61.json'])
    assert hashed(HERE/'templates61.json')==inv['certificate_file']
    for mod in ['PanelSound']+([] if a.panels_only else ['WeightProof','SeedRecord','SeedClosing']):
        if not (d/(mod+'.olean')).is_file():raise FileNotFoundError(mod)
        if (d/(mod+'.lean')).read_text().startswith('import PanelBase'):raise ValueError('isolated fixture')
        expected=HERE.parent/'integration'/(mod+'.lean')
        if not expected.exists():expected=HERE.parent/'development'/(mod+'.lean')
        if hashed(expected)!=hashed(d/(mod+'.lean')):raise ValueError('wrong project source '+mod)
    for key in (t if a.keys==['all'] else a.keys):
        r=decode(t[key])
        core=decode(c[key])
        prior=inv['results'][key]
        for name,s in source(key,r,prior):check(d,name,s,toolchain)
        if a.panels_only:continue
        check(d,'Weight'+key,render(key,r,core,prior),toolchain)
        check(d,'Close'+key,build(key,r,core,d),toolchain)

if __name__=='__main__':main()
