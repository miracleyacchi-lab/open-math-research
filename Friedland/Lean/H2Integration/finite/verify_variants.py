"""Generate and verify packed variants using the exact registered v4 operands.
Successful jobs are independent. Never transfer successes between variants.
"""
import argparse,fcntl,json,os,subprocess,sys
from pathlib import Path
from band_receipts import HERE,FLAGS,hashed,prepare
from column_bands import emit as split
from chunk_dot import emit as chunk

def atomic(path,payload):
    temp=path.with_suffix(path.suffix+'.tmp')
    temp.write_text(json.dumps(payload,indent=2)+'\n')
    temp.replace(path)

def verify_one(n,method,ref,src,out,helpers,env,lean,db,emit_only):
    source=src/(n+'.lean')
    file=out/(n+'.lean')
    if hashed(source)!=ref['modules'][n]['source']:raise ValueError('Changed reference '+n)
    if method not in {'ColumnBands','ChunkDot','TargetChunks'}:raise ValueError(method)
    raw=split(source.read_text()) if method=='ColumnBands' else chunk(source.read_text(),targets=method=='TargetChunks')
    if file.exists():
        if file.read_text()!=raw:raise ValueError('Conflicting source '+n)
    else:
        with file.open('x') as f:f.write(raw)
    if emit_only:return
    logs=[file.with_suffix(s) for s in ('.olean','.log','.kernel','.ok','.stage.json')]
    obj,report,kernel,ok,stage=logs
    deps=['LinearDot','NumericRows','RectRows','Window','ProductWindow']
    deps+=['ColumnBands','InverseBands'] if method=='ColumnBands' else ['ChunkDot']
    if method=='TargetChunks':deps.append('TargetChunks')
    def inputs():
        res=dict(version=lean,flags=FLAGS,source=hashed(file),dependencies={})
        for dep in deps:
            r=db['modules'][dep]
            if not r['leanchecker']:raise ValueError('Helper missing a replay '+dep)
            for suffix,field in [('.lean','source_sha256'),('.olean','olean_sha256')]:
                p=next(d/(dep+suffix) for d in [out,*helpers] if (d/(dep+suffix)).is_file())
                if hashed(p)!=r[field]:raise ValueError(str(p))
                res['dependencies'][dep+suffix]=r[field]
        return res
    before=inputs()
    def output():
        return dict(inputs=before,object=hashed(obj),axioms=hashed(report))
    if ok.exists():
        prepare(src,out,helpers,[n])
        if stage.is_file() and json.loads(stage.read_bytes())!=output():raise ValueError('Stale stage '+n)
        print('Reused',n,flush=True)
        return
    if stage.is_file():
        if json.loads(stage.read_bytes())!=output():raise ValueError('Stale elaboration '+n)
        print('Reused strict Lean',n,flush=True)
    else:
        print('Strict Lean',n,flush=True)
        with report.open('w') as log:
            subprocess.run(['lean',*FLAGS,'-o',obj.name,file.name],cwd=out,env=env,
                           stdout=log,stderr=subprocess.STDOUT,check=True)
    subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(file),str(report)],check=True)
    if inputs()!=before:raise ValueError('Input changed during elaboration '+n)
    if not stage.exists():atomic(stage,output())
    with kernel.open('w') as log:
        subprocess.run(['leanchecker','--verbose',n],cwd=out,env=env,stdout=log,
                       stderr=subprocess.STDOUT,check=True)
    if kernel.read_text().splitlines()!=['replaying '+n]:raise ValueError('Missing replay '+n)
    if inputs()!=before or output()!=json.loads(stage.read_bytes()):raise ValueError('Changed during replay '+n)
    tmp=ok.with_suffix('.ok.tmp')
    tmp.write_text(''.join(hashed(p)+'  '+p.name+'\n' for p in (file,obj,report)))
    tmp.replace(ok)
    print('Verified',n,flush=True)

def run():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('originals',type=Path)
    p.add_argument('work',type=Path)
    p.add_argument('--helpers',type=Path,nargs='+',required=True)
    p.add_argument('--chunks',nargs='+',default=[])
    p.add_argument('--bands',nargs='+',default=[])
    p.add_argument('--targets',nargs='+',default=[])
    p.add_argument('--emit-only',action='store_true')
    p.add_argument('--results',type=Path)
    a=p.parse_args()
    catalog=HERE.parent/'records/integration'
    published=catalog/'square_groups'
    ref=json.loads((published/'number_sources.json').read_bytes())
    db=json.loads((catalog/'checked.json').read_bytes())
    if a.chunks or a.bands or a.targets:
        selection={k:'ChunkDot' for k in a.chunks}
        selection.update({k:'ColumnBands' for k in a.bands})
        selection.update({k:'TargetChunks' for k in a.targets})
        if len(selection)!=len(a.chunks+a.bands+a.targets):raise ValueError('Duplicate target')
    else:
        meta=json.loads((published/'band_receipts.json').read_bytes())
        selection={k:v.get('method','ColumnBands') for k,v in meta['modules'].items()}
    if not set(selection)<=set(ref['modules']):raise ValueError('Unknown name')
    out=a.work.resolve()
    out.mkdir(exist_ok=True,parents=True)
    paths=[d.resolve() for d in a.helpers]
    env=dict(os.environ,LEAN_NUM_THREADS='1',LEAN_PATH=os.pathsep.join(map(str,[out,*paths])))
    lean=subprocess.check_output(['lean','--version'],env=env,text=True).strip()
    if db['toolchain'].split(':')[-1].lstrip('v') not in lean or db['lean_flags']!=FLAGS:
        raise ValueError('Toolchain or flags')
    for n,method in selection.items():
        with (out/(n+'.verify.lock')).open('a+') as gate:
            fcntl.flock(gate,fcntl.LOCK_EX)
            verify_one(n,method,ref,a.originals,out,paths,env,lean,db,a.emit_only)
    if a.results and not a.emit_only:atomic(a.results,prepare(a.originals,out,paths,selection))

if __name__=='__main__':run()
