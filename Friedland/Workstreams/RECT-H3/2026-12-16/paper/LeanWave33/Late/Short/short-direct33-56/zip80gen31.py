"""Encode a zip29 batch using a shorter base-80 word syntax. This is
only a source transformation; Lean rechecks all full matrix products."""
import re,sys
from pathlib import Path
import numpy as np
alphabet=np.array([u for u in range(35,118) if u not in (47,58,92)],dtype=np.uint8)
assert len(alphabet)==80
def encode(word,r):
    v=np.frombuffer(word.encode(),dtype=np.uint8)[::-1]-97
    assert np.max(v)<=24
    z=np.zeros(2*len(v),dtype=np.uint8)
    z[::2]=v%5;z[1::2]=v//5
    nonzero=np.flatnonzero(z)
    if not len(nonzero):return '2##'
    size=(nonzero[-1]//r+1)
    cells=np.zeros((size*r,),dtype=np.uint32)
    k=min(len(z),len(cells));cells[:k]=z[:k]
    powers=5**np.arange(r,dtype=np.uint32)
    code=cells.reshape(size,r)@powers
    w=2 if np.max(code)<6400 else 3 if np.max(code)<512000 else 4
    letters=np.empty((size,w),dtype=np.uint8)
    for j in range(w):
        letters[:,j]=alphabet[code%80]
        code//=80
    assert not np.any(code)
    return str(w)+letters[::-1,::-1].tobytes().decode()
def expanded(s,r):
    k=int(s[0]);d=s[1:]
    assert 2<=k<=4 and len(d)%k==0
    inv=np.zeros(256,dtype=np.uint32);inv[alphabet]=np.arange(80)
    out=inv[np.frombuffer(d.encode(),dtype=np.uint8)].reshape(-1,k)@80**np.arange(k,dtype=np.uint32)[::-1]
    cells=(out[::-1,None] // (5**np.arange(r,dtype=np.uint32))) % 5
    digits=cells.reshape(-1)
    words=digits[::2].copy();words[:len(digits)//2]+=5*digits[1::2]
    return (words.astype(np.uint8)+97)[::-1].tobytes().lstrip(b'a').decode() or 'a'
def compact(text,r):
    assert 1<=r<=9
    def emit(m):
        vals=m.group(1).split(':')
        compressed=[encode(w,r) for w in vals]
        assert all(expanded(c,r)==w for w,c in zip(vals,compressed))
        return f'zip80_tree% {r} "'+':'.join(compressed)+'"'
    value=re.sub(r'fastzip_tree% "([^"]+)"',emit,text)
    assert 'fastzip_tree%' not in value and 'zip80_tree%' in value
    return value.replace('import OrbitFastZip29','import OrbitRadix80Zip31')
if __name__=='__main__':
    tag=sys.argv[1]
    a,b,c,n,s,f=map(int,next(Path('five-tools/seeds').glob(tag+'-*.in')).read_text().splitlines()[0].split())
    target=Path(sys.argv[2]);target.mkdir(exist_ok=True)
    for h in map(int,sys.argv[3:]):
        p=Path('Zip'+tag.replace('-','_')+f'W29B{h}.lean')
        text=p.read_text()
        out=compact(text,s+f)
        dest=target/p.name
        assert not dest.exists() or dest.read_text()==out
        if not dest.exists():dest.write_text(out)
        print(p.name,len(text),len(out))
