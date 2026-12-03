import json,sys,math
rows=json.load(open(sys.argv[1]))

def valuations(n,p):
    t=0
    while n%p==0:n//=p;t+=1
    return t

def odd_comps(k):
    yield ()
    for h in range(1,k,2):
        for tail in odd_comps(k-h):yield (h,)+tail

def prime(q):
    return q>=2 and all(q%d for d in range(2,math.isqrt(q)+1))

checks=0; exact=0
for row in rows:
    m,b,k,K,D,qmin=(row[z] for z in ('m','b','k','K','D','qmin'))
    B=5**b; C=B+1;mod=1<<k
    # Independent budget via comparing exact powers.
    assert D==sum(sum(5**t<=2*C*(1<<j) for t in range(1,j+6)) for j in range(K))
    assert b*(qmin-1)>=K+D+1 and b*(qmin-2)<K+D+1
    residues=set(); n=0
    for odd in odd_comps(k):
        for bad in range(1+(b!=1 and bool(odd))):
            H=W=0;M=1;S=0;blocks=[]
            for i,v in enumerate(odd):
                # Calculate t using the entire affine numerator, not R-state recurrence.
                V=1+C*(S+M)
                W2=valuations(V,5);t=W2-W
                assert t>=0
                h=v+int((v+t)%2!=(0 if bad and i==len(odd)-1 else 1))
                H+=h;W=W2;S+=M;M*=2**h*5**t;blocks.append((h,t))
            if H>=k:continue
            assert W<=D
            p=-1
            for h,t in reversed(blocks):p=2**h*5**t*p-1
            residues.add(p%mod);n+=1
    assert n==row['words'] and len(residues)==row['residues']
    eligible=passed=0;first=[]
    for q in range(max(qmin,(41+b-1)//b)|1,2**m,2):
        if b==1 and q%6!=1:continue
        if not prime(q):continue
        eligible+=1
        z=(pow(B,q,2*mod)+1)//2*pow(C//2,-1,mod)%mod
        if z in residues:
            passed+=1
            if len(first)<10:first.append(q)
        checks+=1
    assert (eligible,passed,first)==(row['eligible'],row['passed'],row['first'])
    # Exact integer tests of valuation determinism on unrestricted (not necessarily prime) chains.
    for q in range(qmin|1,(qmin|1)+100,2):
        p=(B**q+1)//C;H=W=0;M=1;S=0
        while H<K and p>1:
            h=valuations(p+1,2);t=valuations(p+1,5)
            assert t==valuations(1+C*(S+M),5)-W
            assert t<=sum(5**v<=2*C*2**H for v in range(1,H+6))
            S+=M;M*=2**h*5**t;H+=h;W+=t;p=(p+1)//(2**h*5**t);exact+=1
        assert H>=K
print('INDEPENDENT_DETERMINISTIC_FIVE_PREFIX_ACCEPTED',len(rows),'rows',checks,'prime exponent checks',exact,'exact chain steps')
