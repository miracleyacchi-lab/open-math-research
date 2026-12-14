"""Check the outstanding numerical modules without rebuilding verified imports.
Use a local build directory. --lock can be shared with other memory-heavy jobs.
"""
import argparse,contextlib,fcntl,json,os,re,sys,subprocess,time
from pathlib import Path
from verify_panels import hashed,FLAGS,HERE
from number_audit import verify

def save(path,data):
    tmp=path.with_suffix(path.suffix+'.tmp')
    tmp.write_text(json.dumps(data,indent=2)+'\n')
    tmp.replace(path)

def select(pending):
    cases={}
    for n in pending:
        match=re.match(r'^(?:Check)?(?:Product|Unit)(\d+_\d+)_',n)
        if not match:raise ValueError('Generate the earlier scatter and restriction modules first: '+n)
        cases.setdefault(match[1],[]).append(n)
    return cases

@contextlib.contextmanager
def exclusive(lock):
    if lock is None:
        yield
    else:
        with lock.open('a+') as f:
            fcntl.flock(f,fcntl.LOCK_EX)
            yield

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    p=argparse.ArgumentParser(description=__doc__)
    for k in ['work','source','reference','receipt']:p.add_argument(k,type=Path)
    p.add_argument('--lock',type=Path)
    p.add_argument('--plan-only',action='store_true')
    p.add_argument('--keys',nargs='+')
    p.add_argument('--modules',nargs='+',help='Check a selected set of direct numeric imports')
    a=p.parse_args()
    d=a.work.resolve()
    ref=json.loads(a.reference.read_bytes())
    prior=json.loads(a.receipt.read_bytes()) if a.receipt.exists() else None
    record=verify(a.reference,d,prior)
    cases=select(record['pending'])
    if a.modules:
        requested=set(a.modules)
        if requested-set(ref['modules']):raise ValueError('Unknown module')
        cases={k:[n for n in ns if n in requested] for k,ns in cases.items() if requested.intersection(ns)}
    def size(n):return ref['modules'][n]['bytes']
    order=sorted(cases,key=lambda k:sum(map(size,cases[k])))
    if a.keys:order=[k for k in a.keys if k in cases]
    print('Missing',len(record['pending']),'modules. Case order:',order,flush=True)
    if a.plan_only:return
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=str(d))
    version=subprocess.check_output(['lean','--version'],cwd=d,env=env,text=True).strip()
    checked=json.loads((HERE.parent/'records/integration/checked.json').read_bytes())
    if checked['toolchain'].split(':')[-1].lstrip('v') not in version:raise ValueError(version)
    base={}
    for mod in ['RectRows','NumericRows','ProductWindow','Window']:
        ph=hashed(d/(mod+'.olean'))
        entry=checked['modules'][mod]
        if not entry['leanchecker'] or ph!=entry['olean_sha256']:raise ValueError(mod)
        base[mod]=ph
    save(a.receipt,record)
    for k in order:
        for n in sorted(cases[k],key=size):
            f=d/(n+'.lean')
            src=a.source/f.name
            spec=ref['modules'][n]
            if not f.exists():
                data=src.read_bytes()
                if hashed(src)!=spec['source']:raise ValueError('Source mismatch '+n)
                with exclusive(d/(n+'.verify.lock')):
                    if not f.exists():
                        with f.open('xb') as dest:dest.write(data)
            if hashed(f)!=spec['source']:raise ValueError('Source mismatch '+n)
            obj,log,replay,ok,built=(f.with_suffix(s) for s in ('.olean','.log','.kernel','.ok','.built'))
            inputs=dict(base)
            with f.open('rb') as src_file:
                entry=src_file.readline().strip()
            for module in ('SparseDot','LinearDot','TreeDot'):
                if entry!=b'import TreeDot' and entry!=('import '+module).encode():continue
                dot=checked['modules'][module]
                ph=hashed(d/(module+'.olean'))
                if not dot['leanchecker'] or dot['olean_sha256']!=ph:raise ValueError(module)
                inputs[module]=ph
            sig=dict(source=spec['source'],version=version,flags=FLAGS,base=inputs)
            with exclusive(a.lock), exclusive(d/(n+'.verify.lock')):
                if ok.exists():continue
                print(time.strftime('%T'),k,n,flush=True)
                old=json.loads(built.read_bytes()) if built.is_file() else None
                try:
                    if not (old and old['inputs']==sig and obj.is_file() and log.is_file()
                            and old['olean']==hashed(obj) and old['log']==hashed(log)):
                        with log.open('w') as out:
                            subprocess.run(['lean',*FLAGS,'-o',obj.name,f.name],cwd=d,env=env,
                                           stdout=out,stderr=subprocess.STDOUT,check=True)
                        if hashed(f)!=sig['source']:raise ValueError(n)
                        subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(log)],check=True)
                        save(built,{'inputs':sig,'olean':hashed(obj),'log':hashed(log)})
                    with replay.open('w') as out:
                        subprocess.run(['leanchecker',n],cwd=d,env=env,check=True,
                                       stdout=out,stderr=subprocess.STDOUT)
                except subprocess.CalledProcessError as e:
                    print('Interrupted',n,e.returncode,flush=True)
                    continue
                if hashed(f)!=sig['source'] or hashed(obj)!=json.loads(built.read_bytes())['olean']:
                    raise ValueError('Input changed during replay '+n)
                tmp=ok.with_suffix('.ok.tmp')
                tmp.write_text(''.join(hashed(t)+'  '+t.name+'\n' for t in (f,obj,log)))
                tmp.replace(ok)
                print('Verified',n,flush=True)
        record=verify(a.reference,d,record)
        save(a.receipt,record)
        print('Remaining',len(record['pending']),flush=True)
    if record['pending']:raise SystemExit(1)

if __name__=='__main__':main()
