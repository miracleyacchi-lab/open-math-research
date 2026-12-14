"""Check the rectangular drafts using the isolated root definitions.

This uses the research import BothReductions and cannot confer official
acceptance. A failed parent never authorizes a dependent test.
"""
from pathlib import Path
import argparse,json,hashlib,re,subprocess,os,sys,fcntl
HERE=Path(__file__).resolve().parent
FLAGS=['-j1','-DElab.async=false','-DautoImplicit=false','-DrelaxedAutoImplicit=false','-DwarningAsError=true']

def sha(data):return hashlib.sha256(data).hexdigest()
def digest(f):
    with f.open('rb') as stream:return hashlib.file_digest(stream,'sha256').hexdigest()
def module(path):return 'R_'+Path(path).stem.replace('.','_')
def name(path):return 'DevRect'+sha(path.encode())[:14]
def save(path,data):
    tmp=path.with_suffix('.tmp')
    tmp.write_text(json.dumps(data,indent=2)+'\n')
    tmp.replace(path)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    for k in ('work','drafts','out'):p.add_argument(k,type=Path)
    p.add_argument('--proofs',action='store_true')
    p.add_argument('--lock',type=Path,help='Serialize each Lean job with other memory-intensive checks')
    p.add_argument('--only',help='Select one proof path or unambiguous suffix, and its reductions')
    a=p.parse_args()
    d=a.out.resolve()
    d.mkdir(exist_ok=True,parents=True)
    w=a.work.resolve()
    doc=json.loads((HERE/'route.json').read_bytes())
    files=doc['files']
    src={}
    for path,row in files.items():
        b=(a.drafts/path).read_bytes()
        if sha(b)!=row['sha256'] or not row['lint']:raise ValueError(path)
        src[path]=b.decode()
    root,=[k for k in files if files[k]['parent'] is None]
    db=json.loads((HERE.parent/'records/integration/checked.json').read_bytes())
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join([str(d),str(w),os.environ['LEAN_PATH']]))
    version=subprocess.check_output(['lean','--version'],text=True,env=env,cwd=d).strip()
    if db['toolchain'].split(':')[-1].lstrip('v') not in version:raise ValueError(version)
    deps={}
    for key in ['UpBoth','BothReductions']:
        meta=db['modules'][key]
        if not meta['leanchecker']:raise ValueError(key)
        for ext,field in [('lean','source_sha256'),('olean','olean_sha256')]:
            if digest(w/(key+'.'+ext))!=meta[field]:raise ValueError(key+' '+field)
        deps[key]=meta['olean_sha256']
    body=src[root].split('import Mathlib\n',1)[1].strip()
    if body not in (w/'BothReductions.lean').read_text():raise ValueError('Root mismatch')
    rootlog=(w/'BothReductions.log').read_text()
    if rootlog.count('OMA guard: ok')!=2:raise ValueError('Root guard missing')
    records={root:dict(module='BothReductions',source=files[root]['sha256'],object=deps['BothReductions'],
                       log=sha(rootlog.encode()),reused_root=True)}
    settings=dict(mode='isolated research imports',official_acceptance=False,base=deps,version=version,flags=FLAGS)
    output=d/'steps.json'
    def visit(path):
        if path in records:return
        r=files[path]
        parent=r['parent']
        visit(parent)
        parent_ref=records[parent]
        imported=parent_ref['module']
        first,body=src[path].split('\n',1)
        if first!='import OMAReductions.'+module(parent):raise ValueError(path+' import')
        key=name(path)
        raw='import '+imported+'\n'+body
        h=Path(path).stem.split('.')
        if r['children']:
            target='OMA.'+module(parent)+'.'+h[-2]
            prefix='OMA.'+module(path)
            theorem=prefix+'.main'
            guard='reduction '+theorem+' '+target+' '+ ' '.join(prefix+'.H'+str(i+1) for i in range(r['children']))
        else:
            theorem='OMA.solution'
            target='OMA.'+module(parent)+'.'+h[-1]
            guard='proof '+theorem+' '+target
        raw+='\n#oma_guard '+guard+'\n#print axioms '+theorem+'\n'
        f=d/(key+'.lean')
        o=f.with_suffix('.olean')
        log=f.with_suffix('.log')
        replay=f.with_suffix('.kernel')
        ok=f.with_suffix('.json')
        sig=dict(**settings,path=path,chain=r['chain'],module=key,source=r['sha256'],test=sha(raw.encode()),
                 parent=parent_ref['object'],theorem=theorem,target=target)
        if ok.is_file():
            saved=json.loads(ok.read_bytes())
            if any(saved.get(k)!=v for k,v in sig.items()) or f.read_text()!=raw or any(
                    digest(file)!=saved[k] for k,file in [('object',o),('log',log),('replay',replay)]):
                raise ValueError('Stale test '+path)
            records[path]=saved
            print('Reused',path,flush=True)
            return
        with (a.lock or d/'step.lock').open('a+') as mutex:
            fcntl.flock(mutex,fcntl.LOCK_EX)
            f.write_text(raw)
            print('Lean',path,flush=True)
            with log.open('w') as out:
                subprocess.run(['lean',*FLAGS,'-o',o.name,f.name],cwd=d,env=env,check=True,stdout=out,stderr=subprocess.STDOUT)
            text=log.read_text()
            if text.count('OMA guard: ok')!=1 or "'"+theorem+"' depends on axioms:" not in text:raise ValueError(text[-500:])
            subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(log)],check=True)
            print('Kernel',path,flush=True)
            with replay.open('w') as out:
                subprocess.run(['leanchecker',key],cwd=d,env=env,check=True,stdout=out,stderr=subprocess.STDOUT)
            rec=dict(**sig,object=digest(o),log=digest(log),replay=digest(replay),axioms=text.strip())
            if digest(f)!=sig['test'] or digest(a.drafts/path)!=sig['source']:raise ValueError('Input changed')
            save(ok,rec)
            records[path]=rec
            save(output,dict(**settings,tests=records))
            print('Verified',path,flush=True)
    if a.only:
        path,=[f for f in files if f.endswith(a.only)]
        visit(path)
    else:
        for path in sorted(files,key=lambda z:(not bool(files[z]['children']),len(z))):
            if a.proofs or files[path]['children']:visit(path)
    save(output,dict(**settings,tests=records))
    print('Checked in isolation',len(records),'steps including the root')
if __name__=='__main__':main()
