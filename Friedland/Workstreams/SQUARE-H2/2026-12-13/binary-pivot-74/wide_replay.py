"""Independent audit of the segmented binary certificates from their Lean inputs."""
import re,ast,sys
from pathlib import Path
root=Path(__file__).resolve().parent
def unpack(s,bits=12):
    return lambda j: ((s >> (bits*j)) & ((1<<bits)-1))
def replay(path):
    s=path.read_text()
    w=int(path.stem[3:])
    a,b,c,r,h,k,n=map(int,re.search(r'check : (?:Wide[.])?selected (\d+) (\d+) (\d+) (\d+) P (\d+) tail (\d+) sel (\d+) ops=true',s).groups())
    P=ast.literal_eval(re.search(r'Point := #(.*)',s)[1])
    assert b==c and w==a*b*c and len(P)==r==(w+a+b+c-3)//(a+b+c-2)
    tail,sel,ops=[unpack(int(re.search('def '+key+r' : ℕ := (0x[0-9a-f]+)',s)[1],16),24 if 'import Wide' in s else 12) for key in ['tail','sel','ops']]
    def spread(v,d,count):
        return sum(((v>>i)&1)<<(i*d) for i in range(count))
    rows=[]
    for x,y,z in P:
        assert 0<x<2**a and 0<y<2**b and 0<z<2**c
        xx=spread(x,b*c,a);yy=spread(y,c,b)
        rows.extend((yy*z)<<(i*b*c) for i in range(a))
        rows.extend((xx*z)<<(j*c) for j in range(b))
        rows.extend(xx*yy<<l for l in range(c))
    marked=0
    for i,v in enumerate(rows[h*(a+b+c):]):
        assert v==1<<tail(i)
        marked|=v
    E=[]
    used=marked
    for i in range(k*n):
        v=rows[sel(i)%len(rows)]&~marked
        for j,u in E:
            if v>>j&1:v^=u
        j=ops(i)
        if j>=w:continue
        assert (v>>j&1) and not (used>>j&1)
        used|=1<<j
        E.append((j,v))
    assert used==(1<<w)-1
    chunks=sum(map(int,re.findall(r'theorem step\d+ : advance \d+ mask (\d+) ',s)))
    chunks+=int(re.search(r'lastStep : pass \d+ mask (\d+) ',s)[1])
    assert chunks==k*n
    return a,b,r,w,marked.bit_count(),len(E),chunks
def run(base):
    files=sorted(base.glob('Cut[0-9]*.lean'))
    assert len(files)>0
    for f in files:print('PIVOTS',*replay(f),flush=True)
    print('BINARY_OK',len(files))
if __name__=='__main__':
    if not __debug__:raise ValueError("Run without -O")
    run(Path(sys.argv[1]) if len(sys.argv)>1 else root)
