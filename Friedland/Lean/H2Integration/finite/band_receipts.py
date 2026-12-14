"""Bind column-wise and four-digit certificates to the exact v4 problem and its Lean inputs.
Run after verify_numbers.py or a direct Lean and verbose leanchecker invocation.
The output describes a separate candidate, leaving the base catalog intact.
"""
import argparse,json,subprocess,sys
from pathlib import Path
from column_bands import emit,digest
from chunk_dot import emit as chunk
from verify_panels import hashed,FLAGS,HERE

def prepare(src,out,helpers,mods):
    ledger=HERE.parent/'records/integration'
    square=ledger/'square_groups'
    original=square/'number_sources.json'
    ref=json.loads(original.read_bytes())
    db=json.loads((ledger/'checked.json').read_bytes())
    plan=square/'seed_sources.json'
    if hashed(plan)!=ref['plan']:raise ValueError('Wrong assembly')
    if len(set(mods))!=len(mods) or not mods:raise ValueError('Empty or duplicate selection')
    catalog={'mode':'column band variant','base':hashed(original),'plan':hashed(plan),
             'toolchain':db['toolchain'],'flags':FLAGS,'generator':hashed(HERE/'column_bands.py'),
             'helpers':{},'modules':{}}
    if FLAGS!=db['lean_flags']:raise ValueError('Flags differ')
    chunks=set()
    targets=set()
    for name in mods:
        with (out/(name+'.lean')).open('rb') as stream:
            entry=stream.readline()
            if entry in [b'import ChunkDot\n',b'import TargetChunks\n']:chunks.add(name)
            if entry==b'import TargetChunks\n':targets.add(name)
    required=['ColumnBands','InverseBands','LinearDot','ProductWindow','Window','RectRows','NumericRows']
    if chunks:
        required.append('ChunkDot')
        if targets:required.append('TargetChunks')
        catalog['mode']='column band and four-digit variants'
        catalog['chunk_generator']=hashed(HERE/'chunk_dot.py')
    for n in required:
        row=db['modules'][n]
        paths=tuple(next((p/(n+ext) for p in helpers if (p/(n+ext)).exists()),None) for ext in ('.lean','.olean'))
        if None in paths or any(hashed(p)!=row[field] for p,field in zip(paths,('source_sha256','olean_sha256'))):
            raise ValueError('Wrong helper '+n)
        if row['leanchecker'] is not True:raise ValueError(n)
        catalog['helpers'][n]=dict(source=hashed(paths[0]),olean=hashed(paths[1]))
    for n in mods:
        raw=(src/(n+'.lean')).read_bytes()
        old=ref['modules'][n]
        if digest(raw)!=old['source'] or len(raw)!=old['bytes']:raise ValueError('Base input '+n)
        f=out/(n+'.lean')
        generated=chunk(raw.decode(),targets=n in targets) if n in chunks else emit(raw.decode())
        if f.read_text()!=generated:raise ValueError('Unrecognized variant '+n)
        files=[f,f.with_suffix('.olean'),f.with_suffix('.log')]
        expected=''.join(hashed(p)+'  '+p.name+'\n' for p in files)
        if f.with_suffix('.ok').read_text()!=expected:raise ValueError('Stale variant '+n)
        k=f.with_suffix('.kernel')
        if k.read_text().splitlines()!=['replaying '+n]:raise ValueError('No verbose replay '+n)
        subprocess.run([sys.executable,'-B',str(HERE.parent/'audit.py'),str(f),str(files[2])],check=True)
        catalog['modules'][n]=dict(original=old,bytes=f.stat().st_size,source=hashed(f),olean=hashed(files[1]),
            axioms=hashed(files[2]),replay=hashed(k),leanchecker=True,output=files[2].read_text())
        if n in chunks:catalog['modules'][n]['method']='TargetChunks' if n in targets else 'ChunkDot'
    return catalog

if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    for k in ('originals','work','output'):ap.add_argument(k,type=Path)
    ap.add_argument('--modules',nargs='+',required=True)
    ap.add_argument('--helpers',nargs='+',required=True,type=Path)
    args=ap.parse_args()
    result=prepare(args.originals,args.work,args.helpers,args.modules)
    tmp=args.output.with_suffix('.tmp')
    tmp.write_text(json.dumps(result,indent=2)+'\n')
    tmp.replace(args.output)
