"""Pack and unpack deterministic row pivots. The SHA-256 record covers
the source and each complete certificate, never an external Lean verdict."""
from pathlib import Path
from hashlib import sha256
import json,sys,base64,zlib
from head_schur import factors
def sha(b):return sha256(b).hexdigest()
here=Path(__file__).resolve().parent
archive=here/'head_schur.json'
def encode(dest):
    data={}
    for f in sorted(dest.glob('*.json')):
        b=f.read_bytes()
        v=json.loads(b)
        assert f.stem==f"{v['a']}_{v['m']}"
        data[f.stem]={k:v[k] for k in ('q','k','h','b','c','l','r','s','input_sha256','core_sha256')}
        data[f.stem].update(sha256=sha(b),zlib_base64=base64.b64encode(zlib.compress(b,9)).decode())
    assert len(data)==22
    archive.write_text(json.dumps(data,indent=2)+'\n')
def check(work,dest=None):
    data=json.loads(archive.read_text())
    assert len(data)==22
    count=0
    for name,rec in data.items():
        a,m=map(int,name.split('_'))
        b=zlib.decompress(base64.b64decode(rec['zlib_base64'],validate=True))
        assert sha(b)==rec['sha256']
        v=json.loads(b)
        assert all(v[k]==rec[k] for k in rec if k in v)
        source,marks,pure,h,k,q=factors(work,a,m)
        assert (source,h,k,q)==tuple(v[i] for i in ('input_sha256','h','k','q'))
        assert len(v['p'])==len(v['j'])==q
        for x,y in zip(v['p'],v['j']):
            assert len(x)==v['b'] and len(y)==v['r']
            assert len(set(x+y))==len(x)+len(y) and max(x+y)<v['l'] and min(x+y)>=0
        assert len(set(v['e']))==len(v['e'])==v['c']
        assert 0<=min(v['e']) and max(v['e'])<v['s']+q*v['r']
        if dest:
            dest.mkdir(parents=True,exist_ok=True)
            (dest/(name+'.json')).write_bytes(b)
        count+=q
    print(len(data),'source and pivot hashes matched,',count,'local row sets')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    if sys.argv[1]=='pack':encode(Path(sys.argv[2]))
    else:check(Path(sys.argv[1]),Path(sys.argv[2]) if len(sys.argv)>2 else None)
