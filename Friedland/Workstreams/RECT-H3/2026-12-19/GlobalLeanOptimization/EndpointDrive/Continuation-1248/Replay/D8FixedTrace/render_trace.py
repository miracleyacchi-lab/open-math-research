from hashlib import sha256
from pathlib import Path
import sys
trace,out=map(Path,sys.argv[1:])
assert sha256(trace.read_bytes()).hexdigest()=="9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830"
M={}
for line in trace.open():
    if line.startswith('kernel '): current=tuple(line.strip().split()[1:])
    if line.startswith('mat basis '):
        m,n,*v=map(int,line.strip().split()[2:])
        assert current not in M and len(v)==m*n and all(0<=a<1009 for a in v)
        M[current]=(m,n,v)
fresh=[M["slice",str(j)] for j in range(375)]
bank=[M["window",str(j)] for j in range(62)]
dims=[0]+[n for _,n,_ in bank]
cap=lambda j:min(375,(49*j+7)//8)
assert all((m,n)==(57,8) for m,n,_ in fresh)
assert all(m==dims[j]+8*(cap(j+1)-cap(j)) for j,(m,_,_) in enumerate(bank))
assert dims[60:]==[4,3,0]
def pack(v): return hex(sum(a<<(10*i) for i,a in enumerate(v)))
def decl(k,x): return 'def '+k+' : Array Nat := #[\n  '+',\n  '.join(x)+'\n]\n'
s='namespace RectangularH3.LowDeficit.BAND.D8Terminal\n\n'
s+='/- Exact 10-bit data from the pinned archived D8 trace; no physical-kernel assertion. -/\n'
s+=decl('archiveDims1248',map(str,dims))
s+=decl('archiveFreshWords1248',(pack(v) for _,_,v in fresh))
s+=decl('archiveBankWords1248',(pack(v) for _,_,v in bank))
s+='\nend RectangularH3.LowDeficit.BAND.D8Terminal\n'
out.write_text(s)
print('slices',len(fresh),'windows',len(bank),'rows/cols verified','source bytes',len(s))
