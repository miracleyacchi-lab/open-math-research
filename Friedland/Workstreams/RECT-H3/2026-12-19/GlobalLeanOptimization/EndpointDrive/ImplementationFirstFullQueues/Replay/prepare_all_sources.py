"""Create all fixed 8-step Lean arithmetic sources with one chain per residue.
No Lean invocation here. Proved chunks have first-writer precedence."""
import argparse, json, hashlib, re, runpy, sys
from pathlib import Path
from stream_batches import replay

def read_pass(log,name):
    a=log/(name+'.strict'); b=log/(name+'.kernel')
    return a.is_file() and b.is_file() and 'exit=0' in a.read_text() and 'exit=0' in b.read_text()
def checksum(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def run():
    ap=argparse.ArgumentParser()
    ap.add_argument('inputs',type=Path);ap.add_argument('output',type=Path)
    ap.add_argument('--existing-src',type=Path,required=True)
    ap.add_argument('--existing-log',type=Path,required=True)
    o=ap.parse_args();o.output.mkdir(exist_ok=True,parents=True)
    proofs=o.output/'src';proofs.mkdir(exist_ok=True)
    assert not (o.output/'NEW-MANIFEST.tmp').exists()
    code=(Path(__file__).parent/'emit_compact.py').read_text()
    # Reuse the byte-level emitter when constructing every per-chunk file.
    # Local generator source only; never execute an attachment.
    template=compile(code, 'emit_compact.py','exec')
    manifest=[]
    for p in sorted(o.inputs.glob('split_*_*.json')):
        # Ignore archived benchmarks: exactly 8 sources, four pairs times two banks.
        if not re.fullmatch(r'split_[0-7]_[0-7]_[01]\.json',p.name):continue
        d=json.loads(p.read_text())
        lab=''.join(map(str,(*d['block'],d['bank'])))
        records={}
        if lab=='010':
            if read_pass(o.existing_log,'G29TemporalCompact01L'): records[0]=(8,'G29TemporalCompact01L')
            if read_pass(o.existing_log,'G29Temporal32At8_01L'): records[8]=(32,'G29Temporal32At8_01L')
        elif read_pass(o.existing_log,f'G29TemporalBatch{lab}A0'):
            records[0]=(8,f'G29TemporalBatch{lab}A0')
        for f in o.existing_src.glob(f'G29Temporal{lab}T*.lean'):
            start=int(f.stem.rsplit('T',1)[1])
            if read_pass(o.existing_log,f.stem):
                e=int(re.search(r'def ell : Nat := (\d+)',f.read_text())[1]); records[start]=(e,f.stem)
        skip=0
        while skip in records:
            ell,name=records[skip]
            src=o.existing_src/(name+'.lean')
            assert src.is_file()
            manifest.append(dict(residue=lab,start=skip,steps=ell,module=name,status='K-arithmetic',sha256=checksum(src)))
            skip+=ell
        for start,batch in replay(d,8,skip):
            if start in records:
                ell,name=records[start]
                assert ell==8
                manifest.append(dict(residue=lab,start=start,steps=ell,module=name,status='K-arithmetic',sha256=checksum(o.existing_src/(name+'.lean'))))
                continue
            name=f'G29Temporal{lab}T{start:04d}'
            dest=proofs/(name+'.lean');out=o.output/'CURRENT.json'
            out.write_text(json.dumps(batch,separators=(',',':')))
            orig=sys.argv
            try:
                sys.argv=['emit_compact.py',str(out),str(dest)]
                exec(template,{'__name__':'__main__'})
            finally:
                sys.argv=orig
                out.unlink(missing_ok=True)
            manifest.append(dict(residue=lab,start=start,steps=batch['batch'],module=name,status='written',sha256=checksum(dest)))
        arr=[r for r in manifest if r['residue']==lab]
        assert arr[0]['start']==0 and all(a['start']+a['steps']==b['start'] for a,b in zip(arr,arr[1:]))
        assert sum(r['steps'] for r in arr)==2*d['n']
        print(lab,'n',d['n'],'modules',len(arr),'written',sum(x['status']=='written' for x in arr),flush=True)
    assert len({i['residue'] for i in manifest})==8
    (o.output/'NEW-MANIFEST.tmp').write_text('\n'.join(json.dumps(r,separators=(',',':')) for r in manifest)+'\n')
    (o.output/'NEW-MANIFEST.tmp').replace(o.output/'BATCH-MANIFEST.jsonl')
if __name__=='__main__':run()
