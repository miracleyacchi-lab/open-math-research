from random import Random
from collections import Counter

def generalized(q,b,K,w,v):
    assert q>=2 and 1<=b<q and K>=16*q*q and w>=8*q*K and 0<=v<=K-b-3
    s=q*(w+1)//b; x=s-w-1; A=2*s; B=K+w*(K-2)+v; m=2*B-K
    L=A+B-2; R=s*m+q; E=A*B-R
    p=v+b; C=(R-1)*L//(E+1)+1
    assert A<B<C and L<C<(A-1)*(B-1) and 0<q<s
    assert (R-1)*(L+C)<A*B*C<=R*(L+C)
    for a in [b,b+1]:
        ell=C-(w+1)*m-a; N=x*m+q-a
        assert ell>=m+1 and N>=ell
        assert K*ell-2*N<=p*(m-p)
        assert p<=K-3 and B>=2*K-1
    t=(q+b-1)//b-1
    assert t*L<E<(t+1)*(L-t)
    return A,B,C,R,p,t

def relaxed(q,b,K,w,v):
    if not(q>=2 and 1<=b<q and K>=4 and w>=2 and 0<=v<=K-b-3):return
    s=q*(w+1)//b;x=s-w-1;A=2*s;B=K+w*(K-2)+v;m=2*B-K;L=A+B-2;R=s*m+q;E=A*B-R
    if not(0<q<s and x>=1 and B>=2*K-1):return
    C=(R-1)*L//(E+1)+1
    if not L<C<(A-1)*(B-1) or not (R-1)*(L+C)<A*B*C<=R*(L+C):return
    p=v+b
    for a in ([b] if q*(w+1)%b==0 else [b,b+1]):
        ell=C-(w+1)*m-a;N=x*m+q-a
        if ell<=0:continue
        if K*ell-2*N>p*min(m-p,ell-1):return
    return A,B,C,R,p

def explicit(q,b,K,w,v):
    ret=relaxed(q,b,K,w,v);assert ret
    A,B,C,R,p=ret;s=A//2;m=R//s
    z=[(i+1)*q//s-i*q//s for i in range(s)]
    M=[m+u for u in z];assert sum(M)==R
    F=[{(h+j)%s for j in range(1,w+1)} for h in range(s)]
    tags=[{(h-1)%s:p} for h in range(s)]
    for h in range(s):
        assert M[h]-B-sum(2*B-M[g]-2 for g in F[h])>=p
        assert (h-1)%s not in F[h] and p<=M[h]
    for g in range(s):
        S=[h for h in range(s) if g in F[h]]
        ell=C-M[g]-sum(M[h] for h in S);N=R-M[g]-sum(M[h] for h in S)
        if ell>0:
            k=2*B-M[g];h=(g+1)%s
            assert k*ell-2*N<=p*min(M[h]-p,ell-1)
    return A,B,C,M,F,tags

if __name__=='__main__':
    rng=Random(4704);co=Counter()
    for j in range(16000):
        q=rng.randrange(2,10**5);b=rng.randrange(1,q);K=16*q*q+rng.randrange(10**10);w=8*q*K+rng.randrange(10**11);v=rng.randrange(K-b-2)
        t=generalized(q,b,K,w,v)
        co['nondivisible']+=q%b!=0;co['nonzero remainder']+=v>0;co['floor window not exact']+=q*(w+1)%b!=0
    print('generalized arbitrary q,b,K,w,v integer arithmetic PASS 16000',co,flush=True)
    best=[];count=0
    for q in range(2,12):
      for b in range(1,q):
       for K in range(4,24):
        for w in range(2,16):
         for v in range(min(K-b-2,5)):
          z=relaxed(q,b,K,w,v)
          if z:
           count+=1
           A,B,C,R,p=z
           if A!=B and p>=2:best.append((A*B*C,q,b,K,w,v,z))
    print('relaxed graph gate passes',count,flush=True)
    print('smallest rectangular multi-mark families',sorted(best)[:6],flush=True)
    for z in sorted(best)[:12]:explicit(*z[1:6])
    print('explicit balanced window checks PASS 12',flush=True)
