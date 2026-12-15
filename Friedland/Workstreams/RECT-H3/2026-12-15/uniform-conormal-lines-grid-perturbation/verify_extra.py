"""Additional exact regressions. Reuse elimination routines without repeating prior tests."""
from pathlib import Path
import numpy as np
src=Path(__file__).with_name('verify.py').read_text()
exec(src[:src.index('for l,m in [(3,3)')])

def normals(a,b,n):
    X=rng.integers(1,P,(n,a));Z=rng.integers(1,P,(n,b))
    U=null(np.einsum('ni,nj->nij',X,Z).reshape(n,a*b))
    E=len(U);F=U.reshape(E,a,b); Vs=[]; Rs=[]
    for x,z in zip(X,Z):
        C=np.concatenate([np.einsum('i,kij->jk',x,F),np.einsum('j,kij->ik',z,F)],axis=0)%P
        Vs.append(null(C));R,piv=rref(C);Rs.append(R[:len(piv)])
    return U,Vs,Rs

for a,b,p in [(4,5,2),(4,8,3),(5,8,4),(5,11,7),(6,9,10),(6,6,3)]:
    n=(a-1)*(b-1)-p+1;E=a*b-n;U,V,R=normals(a,b,n);L=a+b-2
    assert len(U)==E and all(len(v)==p for v in V)
    for K in sorted({1,2,min(a,n),min(L+1,n),n}):
        ids=rng.choice(n,K,replace=False)
        assert rank(np.concatenate([V[i] for i in ids]))>=min(E,K+p-1)
    print(f'p-general bound {a}x{b}, p={p}, n={n}: checked')

for a,b in [(4,4),(4,7),(5,5)]:
    n=(a-1)*(b-1);E=a+b-1;L=E-1;U,V,R=normals(a,b,n)
    for c in range(1,n+3):
        Y=np.zeros((n,c),dtype=np.int64)
        if c>=n:
            for i in range(n):Y[i,i]=1
        elif n>=2*c:
            for i in range(n):Y[i,i%c]=1
        else:
            D=n-c;S=2*c-n
            for j in range(D):Y[2*j:2*j+2,j]=1
            for i in range(S):Y[2*D+i,D+i]=1
            for i in range(min(S,D*(L-1))):Y[2*(i//(L-1)),D+i]=1
        M=np.concatenate([np.einsum('ik,j->ikj',rr,y).reshape(L,E*c) for rr,y in zip(R,Y)],axis=0)
        assert rank(M)==min(c*E,n*L),(a,b,c)
    print(f'exact rank {a}x{b}: all c=1,...,{n+2} passed')

# Compare ONLY the earlier direct donor rule, not all repository proofs.
count=old=perfect=0
for a in range(4,51):
    for b in range(a,51):
        L=a+b-2;n=(a-1)*(b-1)
        lo=max(b+1,(n-1)*L//(L+2)+1);hi=min(n-1,n*L//(L+1))
        for c in range(lo,hi+1):
            count+=1;old+=2*c-n<=(n-c)*(a-2);perfect+=n*L==c*(L+1)
assert (count,old,perfect)==(12966,46,55)
print(f'earlier donor rule: {old}/{count}; difference {count-old}; perfect {perfect}')

# Observed verify.py log (integer arithmetic in F_1000003):
# grid 4x4: base 5, perturbed 7/7
# grid 5x5: base 7, perturbed 9/9
# grid 7x7: base 11, perturbed 13/13
# grid 4x5: base 6, perturbed 8/8
# grid 4x6: base 6, perturbed 9/9
# grid 4x13: base 6, perturbed 16/16
# grid 4x20: base 6, perturbed 23/23
# grid 5x12: base 8, perturbed 16/16
# grid 6x19: base 10, perturbed 24/24
# grid 8x21: base 14, perturbed 28/28
# generic 4x4: 36 full-rank E-subsets
# generic 4x7: 12 full-rank E-subsets
# generic 5x9: 12 full-rank E-subsets
# generic 6x6: 12 full-rank E-subsets
# global 4x4x7: r=9, quotient 49/49, full 112/112
# global 4x8x17: r=21, quotient 187/187, full 544/544
# global 4x8x19: r=21, quotient 209/209, full 608/608
# global 5x5x13: r=16, quotient 117/117, full 325/325
# global 5x5x14: r=16, quotient 126/126, full 350/350
# global 5x10x31: r=36, quotient 434/434, full 1550/1550
# global 5x10x33: r=36, quotient 462/462, full 1650/1650
# global 6x8x30: r=35, quotient 390/390, full 1440/1440
# global 6x8x32: r=35, quotient 416/416, full 1536/1536
# arithmetic audit: 12966 p=1 triples / 726620 strict H3 triples (4<=a<=b<=50)
# Observed additional log:
# p-general bound 4x5, p=2, n=11: checked
# p-general bound 4x8, p=3, n=19: checked
# p-general bound 5x8, p=4, n=25: checked
# p-general bound 5x11, p=7, n=34: checked
# p-general bound 6x9, p=10, n=31: checked
# p-general bound 6x6, p=3, n=23: checked
# exact rank 4x4: all c=1,...,11 passed
# exact rank 4x7: all c=1,...,20 passed
# exact rank 5x5: all c=1,...,18 passed
# earlier donor rule: 46/12966; difference 12920; perfect 55
