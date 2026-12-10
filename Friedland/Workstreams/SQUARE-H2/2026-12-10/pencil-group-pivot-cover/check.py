from itertools import product
import random
P=101
def rank_piv(A):
    M=[r[:] for r in A]; rows=list(range(len(M))); R=[]; C=[]
    if not M:return R,C
    for j in range(len(M[0])):
        k=next((i for i in range(len(R),len(M)) if M[i][j]%P),None)
        if k is None:continue
        t=len(R);M[t],M[k]=M[k],M[t];rows[t],rows[k]=rows[k],rows[t]
        v=pow(M[t][j]%P,-1,P);M[t]=[x*v%P for x in M[t]]
        for i in range(t+1,len(M)):
            v=M[i][j]%P
            if v:M[i]=[(a-v*b)%P for a,b in zip(M[i],M[t])]
        R.append(rows[t]);C.append(j)
        if len(R)==len(M):break
    return R,C
def recover(A,x,r):
    rows,cols=rank_piv(A);assert len(rows)>=r
    rows,cols=rows[:r],cols[:r];free=[j for j in range(len(x)) if j not in cols]
    M=[[A[i][j]%P for j in cols]+[sum(A[i][j]*x[j] for j in cols)%P] for i in rows]
    for j in range(r):
        k=next(i for i in range(j,r) if M[i][j]);M[j],M[k]=M[k],M[j];v=pow(M[j][j],-1,P);M[j]=[v*t%P for t in M[j]]
        for i in range(r):
            if i!=j:
                v=M[i][j];M[i]=[(a-v*b)%P for a,b in zip(M[i],M[j])]
    y=[0]*len(x)
    for j in free:y[j]=x[j]
    for j,i in enumerate(cols):y[i]=M[j][-1]
    assert y==x
count=0;minslack=10**9
for g in range(2,61):
 for h in range(g+1):
  for q in range(h+1):
   for s in range(q,min(g,q+g-h)+1):
    loss=(g-h)*(2*g-1-h)+q*(g+1-h)+(s-q)*(h-q)
    slack=loss-g*(g-h)-s
    assert slack>=0
    minslack=min(minslack,slack);count+=1
print('arithmetic profiles',count,'minimum slack',minslack)
rng=random.Random(20261210);checks=0
for g in range(2,9):
 m=2*g+1;p=g+1
 for h in range(1,g+1):
  for q in range(h+1):
   for mode in range(4):
    coeff=[[rng.randrange(P) if mode==0 else (int(i==j) if mode==1 else (j+1 if mode==2 else 0)) for j in range(h)] for i in range(q)]
    A=[[(((l+1)*int(b==k)-coeff[b][k])*int(l==v))%P for k in range(h) for v in range(m)] for b in range(q) for l in range(m)]
    if q:
      assert len(rank_piv(A)[0])>=q*p
      recover(A,[rng.randrange(P) for _ in range(h*m)],q*p)
    checks+=1
print('block pencil pivot profiles',checks)
