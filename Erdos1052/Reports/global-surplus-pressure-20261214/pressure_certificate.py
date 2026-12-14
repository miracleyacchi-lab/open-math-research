# Exact deterministic pressure certificate, standard library Python.
from math import comb
P=500
mod=625
U=[pow(2,i,mod) for i in range(P)]
assert len(set(U))==P and all(r%5 for r in U)
I={r:i for i,r in enumerate(U)}
O=[]
for r in U:
    y=r+1; w=0
    while y%5==0:
        y//=5; w+=1
    if w==4:
        O.append([(p,list(range(P))) for p in (0,1)])
    else:
        d=5**(4-w)
        O.append([(w%2,[I[v] for v in range(y%d,mod,d)])])
def rows(coeff,V):
    ans=[]
    for p in (0,1):
        terms=[(h,c) for h,c in enumerate(coeff,1) if (h+p)%2 and c]
        ans.append([sum(c*V[(i-h)%P] for h,c in terms) for i in range(P)])
    return ans
V=[10**6]*P
C=[10**12*16**h//25**h for h in range(1,61)]
for _ in range(120):
    B=rows(C,V)
    W=[max(B[p][j] for p,js in case for j in js) for case in O]
    m=max(W)
    V=[(v*10**6+m//2)//m for v in W]
assert min(V)==379829 and max(V)==10**6 and 3*min(V)>=10**6
B=rows([16**h*25**(P-h) for h in range(1,P+1)],V)
D=25**P-16**P
cases=0
for i,case in enumerate(O):
    for p,js in case:
        for j in js:
            assert 200*B[p][j]<=199*D*V[i]
            cases+=1
assert cases==2875
thresholds={}
for K in range(1,5):
    r=6
    while 2*(K+1)**15*sum(comb(r,j) for j in range(6))>2**r:
        r+=1
    thresholds[K]=r
assert thresholds=={1:35,2:46,3:53,4:59}
print("Exact pressure certificate:",P,cases,min(V),max(V),"thresholds:",thresholds)
