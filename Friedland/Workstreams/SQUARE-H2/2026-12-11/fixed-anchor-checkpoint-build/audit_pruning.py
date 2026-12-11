"""Independent exact replay of the actual old and staged local selections."""
import re, sys, json, hashlib
from pathlib import Path
old, new = (Path(p).read_text() for p in sys.argv[1:3])
assert hashlib.sha1(b'blob '+str(len(old.encode())).encode()+b'\0'+old.encode()).hexdigest()=='bab0846eb695b566f2735faa21fc333cad337241'
def nums(s):return list(map(int,re.findall(r'\d+',s)))
def arr(s,name):return nums(re.search(name+r'(?: : Array ℕ)?\s*:=\s*#\[([\d,\s]+)\]',s)[1])
def orders(s):return [nums(x) for x in re.findall(r'#\[([\d,\s]+)\]',re.search(r'def localOrders[\s\S]*?(?=(?:private )?def crossOrders)',s)[0])]
p=1009; a=9; m=12; core=list(range(8,12)); head=lambda b:[2*b,2*b+1]; mp=range(36,42)
marks,pure=(arr(old,n) for n in ('marks','pure'))
assert all(arr(old,n)==arr(new,n) for n in ('marks','pure','stackOrder'))
assert len(marks)==102 and len(pure)==756
F=[]
for b in range(4):
    for t in range(9):
        f=pure[(b*9+t)*21:(b*9+t+1)*21]; y=[0]*m; z=[0]*m
        for i,j in enumerate(head(b)+core):y[j]=f[9+i];z[j]=f[15+i]
        F.append((f[:9],y,z))
for t in range(6):
    f=marks[t*17:(t+1)*17];F.append((f[:9],[0]*8+f[9:13],[0]*8+f[13:]))
def coords(ys,zs):return [(i,j,k) for i in range(a) for j in ys for k in zs]
def eqs(ts,ys,zs):return [(t,arm,d) for t in ts for arm,ds in enumerate((range(a),ys,zs)) for d in ds]
def entry(e,v):
    t,arm,d=e;i,j,k=v;x,y,z=F[t]
    return ((y[j]*z[k] if i==d else 0) if arm==0 else (x[i]*z[k] if j==d else 0) if arm==1 else (x[i]*y[j] if k==d else 0))%p
def mat(es,vs):return [[entry(e,v) for v in vs] for e in es]
def replay(A,order,n):
    M=[A[i][:] for i in order];u=0
    for j in range(n):
        pivot=M[j][j];assert pivot
        for i in range(j+1,len(M)):
            z=M[i][j]
            if z:M[i][j:]=[(pivot*x-z*y)%p for x,y in zip(M[i][j:],M[j][j:])];u+=1
    assert all(not any(row[:min(i,n)]) for i,row in enumerate(M));return M,u
def independent_rank(A):
    M=[r[:] for r in A];n=len(M[0]);k=0
    for j in range(n):
        i=next((i for i in range(k,len(M)) if M[i][j]),None)
        if i is None:continue
        M[i],M[k]=M[k],M[i];iv=pow(M[k][j],-1,p)
        for i in range(k+1,len(M)):
            z=M[i][j]*iv%p
            if z:M[i][j:]=[(x-z*y)%p for x,y in zip(M[i][j:],M[k][j:])]
        k+=1
        if k==len(M):break
    return k
S=mat(eqs(mp,core,core),coords(core,core));T=[r[:] for r in S];choose=arr(old,'stackOrder');before,after=orders(old),orders(new);result=[]
assert len(before)==len(after)==4
for b in range(4):
    hd=head(b);idx=hd+core;vs=[(i,j,k) for i in range(a) for j,k in ([(j,k) for j in hd for k in idx]+[(j,k) for j in core for k in hd])]+coords(core,core)
    es=eqs(range(9*b,9*b+9),idx,idx)+[(t,arm,d) for t in mp for arm in (1,2) for d in hd];A=mat(es,vs)
    keep={180+i-102-33*b for i in choose if 102+33*b<=i<102+33*(b+1)}
    assert after[b]==[v if i<180 or i in keep else before[b][0] for i,v in enumerate(before[b])]
    R,u=replay(A,before[b],180);N,w=replay(A,after[b],180)
    assert all(R[i]==N[i] if i<180 or i in keep else not any(N[i]) for i in range(213))
    S.extend(r[180:] for r in R[180:]);T.extend(r[180:] for r in N[180:]);result.append([b,len(keep),33-len(keep),u,w])
assert [S[i] for i in choose]==[T[i] for i in choose]
_,u=replay(T,choose,144);assert independent_rank([T[i] for i in choose])==144
print(json.dumps({'blocks':result,'old_updates':sum(x[3] for x in result),'new_updates':sum(x[4] for x in result),'selected_stack_identical':True,'stack_rank':144,'stack_updates':u}))
