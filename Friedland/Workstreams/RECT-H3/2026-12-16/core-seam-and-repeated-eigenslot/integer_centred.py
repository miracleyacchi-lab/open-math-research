#!/usr/bin/env python3
"""Exact scalar gates for integer-centred packets. No sampled linear algebra."""
from math import floor
from collections import Counter
def test(a,b,c,q):
    L=a+b-2
    E=a*b*L//(L+c)
    if E<a*max(40*a*a,6*a*(q+1)**2) or (q+1)*E<a*(b+q-1):
        return None
    R=a*b-E
    sig=R*L-c*E
    assert 0<=sig<L+c
    assert 5<=a<=b<c<(a-1)*(b-1) and c>L and c>=q*b and 2<=q<=a-3
    K=[(i+1)*E//a-i*E//a for i in range(a)]
    M=[b-k for k in K]
    d=[]; h=[]; m=[]; ell=[]; inc=[]; J=range(a)
    for i in J:
        g=(i+q)%a
        s=(g+1)%a
        di=M[i]-1-sum(K[(i+t)%a]-1 for t in range(1,q))
        assert 1<=di<=K[g]-1 and di<=K[s]
        d.append(di);h.append(min(di,K[s]-1));m.append(M[i]-K[s])
        S=sum(M[(i+t)%a] for t in range(1,q+1))
        ell.append(c-S)
        inc.append(M[i]*di-K[g]*(c-S)+(R-S))
    assert sum(inc)==sig
    y=[]; ss=[]; cur=0
    for x in inc:
        charge=min(sig,max(x,0))
        sig-=charge;ss.append(charge)
        cur+=x-charge;y.append(cur)
    assert cur==sig==0
    y=[v-min(y) for v in y]
    if (a,q,c)==(5,2,2*b):
        lam=E//(2*a)
    else:
        lo,hi=(24,24*a) if q==2 else (1,5*(q+1)**2)
        lam=next(l for l in range(min(h)) if all(lo<=(y[i]+l)%h[i]<=h[i]-hi for i in J))
    y=[v+lam for v in y]
    whole=[y[i]//h[i] for i in J];p=[y[i]%h[i] for i in J];r=[w+1 for w in whole]
    n=[M[i]-r[i] for i in J]
    ret=empty=0
    for i in J:
        g=(i+q)%a
        s=(g+1)%a
        j=i-1
        assert 0<K[i]<b and 0<p[i]<h[i]
        assert n[i]>=max(max(K),K[s]+d[i]-p[i])
        fresh=ell[i]-(M[i]-whole[i]+whole[j]+1)
        assert fresh>=0
        empty+=fresh==0
        if q>=3:
            assert min(m)>=max(K) and K[g]-p[j]-1>=2*whole[i]
        else:
            exc=whole[i]+sum(r[(g+t)%a] for t in range(1,a-q-1))
            assert p[j]+1+exc<=min(K[g],min(m)) and K[g]-p[j]-1>=exc+whole[i]
        rowcount=(n[i]*(d[i]+1)+d[i]-p[i]+1+
                  whole[i]*(1+d[i]-h[i])+whole[j]*(1+h[j])+p[j]+1+
                  n[j]+sum(M[(g+t)%a] for t in range(1,a-q-1)))
        assert rowcount==K[g]*ell[i]+ss[i]
        ret+=whole[i]*(d[i]-h[i])
    return ret,empty
def main():
    stats=Counter()
    for a in range(5,13):
        for q in range(2,a-2):
            base=(q+1)*max(40*a*a,6*a*(q+1)**2)
            for b in range(base,base+q+2):
                for gap in range(q*(a-q-2)+2):
                    z=test(a,b,q*b+gap,q)
                    if gap==0:
                        assert z is not None
                    if z is None:
                        continue
                    stats['formats']+=1
                    stats['exact_ray']+=gap==0
                    stats['q2']+=q==2
                    stats['returned_lines']+=z[0]
                    stats['no_spare_targets']+=z[1]
    print('PASS integer scalar gates',dict(stats))
if __name__=='__main__':
    main()
