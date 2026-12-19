#!/usr/bin/env python3
"""Arithmetic-only independent readback of a pinned CENTERED candidate generator.
Usage: python check_centered_acceptance.py path/to/centered.py
No Lean verification. Do not run untrusted scripts: only this audited pinned blob.
"""
import collections, hashlib, importlib.util, itertools, pathlib, sys
from functools import lru_cache
P=pathlib.Path(sys.argv[1])
RAW='--raw' in sys.argv[2:]
assert hashlib.sha256(P.read_bytes()).hexdigest()=="854d4d46dcd421e5ff2ecd5a37ed56b760e5ec8360c71b9ea55fbfffb822eac5"
spec=importlib.util.spec_from_file_location("centered_pinned",P)
G=importlib.util.module_from_spec(spec);spec.loader.exec_module(G)
H=hashlib.sha256()
N=collections.Counter()
def exact_bit(mask,i):
    assert i>=0
    return (mask>>i)&1

@lru_cache(maxsize=32768)
def incidence(m0,d0,k,mask):
    if not RAW:
        # Proven prefix version; --raw instead loops over the actual raw labels.
        return [(mask&((1<<min(v,d0))-1)).bit_count()+
                max(d0-v,0)*exact_bit(mask,v) for v in range(k)]+[
                ((mask>>k)&((1<<j)-1)).bit_count()+
                (d0-j)*exact_bit(mask,k+j) for j in range(m0-k)]
    z=[]
    for v in range(m0):
        if v<k:
            positions=(j+(j>=v) for j in range(d0))
            z.append(sum(exact_bit(mask,min(v,p)) for p in positions))
        else:
            ahead=v-k
            z.append(sum(exact_bit(mask,p) for p in range(k,k+ahead))+
                     (d0-ahead)*exact_bit(mask,v))
    return z

for a in range(25,48):
    G.packet.cache_clear()
    for b in range(a,4*a):
        l=a+b-2
        for c in range(max(b+1,l+5),min((a-1)*(b-1),2*l-5)):
            t=c-l
            r=-((-a*b*c)//(l+c))
            E=a*b-r
            m=max(j for j in range(1,min(a,(l+1)//2)+1) if j*(l-j+1)<=E)
            assert m*(l+1-m)<=E<(m+1)*(l-m)
            # Canonical is the first exit, even if the Hall inequality also holds.
            if E<=m*l:
                N["canonical"]+=1
                continue
            if t*(t+a+3)<=2*(a-7)*l:
                N["hall"]+=1
                continue
            M=[((i+1)*r)//a-(i*r)//a for i in range(a)]
            K=[b-x for x in M]
            d=[M[i]-K[(i+1)%a] for i in range(a)]
            e=[c-M[i]-M[i-1] for i in range(a)]
            X=[K[i]*e[i]-(r-M[i]-M[i-1]) for i in range(a)]
            T=[m0*d0 for m0,d0 in zip(M,d)]
            assert a>=4 and r>0 and sum(M)==r and min(M)>0 and max(M)<=b
            assert min(M)>=max(K)>0 and min(d)>0 and min(e)>0
            sig=sum(T)-sum(X)
            assert sig>=0
            eps=[((i+1)*sig)//a-(i*sig)//a for i in range(a)]
            U=list(itertools.accumulate(T[i]-X[(i+2)%a]-eps[(i+2)%a] for i in range(a)))
            assert U[-1]==0
            lam=(min(ti-ui for ti,ui in zip(T,U))-min(U))//2
            y=[ui+lam for ui in U]
            sec=[]; descriptor=[]
            for i in range(a):
                m0,d0=M[i],d[i];ka,kb=K[(i+2)%a],K[(i+3)%a]
                A,B,q,mask=G.packet(m0,d0,ka,kb,y[i])
                k=m0-q
                assert 0<=q<=d0<k and q==min(d0,m0-d0-1)-int(min(d0,m0-d0-1)==d0-1 and y[i]%2==1)
                token={j:k+d0-1-2*j for j in range(d0)}
                token.update({k+j:d0+q-1-2*j for j in range(q)})
                assert 0<=mask<1<<m0 and all(j in token for j in range(m0) if exact_bit(mask,j))
                if min(ka,kb)<=d0:
                    assert all(exact_bit(mask,j)==int(ka<=d0) for j in (0,k) if j in token)
                assert sum(token.values())==T[i]
                # Same literal rawPick/rawColor incidence as pinned Lean definition,
                # implemented independently from generator's closed prefix sums.
                z=incidence(m0,d0,k,mask)
                assert sum(z)==sum(w*exact_bit(mask,j) for j,w in token.items())==y[i]
                # Do not use the candidate generator's sorted lists as evidence.
                assert len(z)==m0 and min(z)>=0 and max(z)<=d0
                sec.append(sorted(z,reverse=True)); descriptor.append(f"{q}:{mask}")
                N["donor"]+=1
            for g in range(a):
                i,j=(g-2)%a,(g-3)%a
                m0,n0=M[i],M[j]; k0,e0=K[g],e[g]
                assert max(m0,n0)<=e0
                z,w=sec[i],sec[j]
                assert d[i]+1-z[-1]<=k0 and 1+w[0]<=k0
                # Independent exact reverse-pair criterion: check only the overlap.
                for h in range(max(0,m0+n0-e0)):
                    assert d[i]+2+w[e0-m0+h]<=k0+z[h],(a,b,c,g,h)
                    N["overlap-tests"]+=1
                demand=T[i]-sum(z)+sum(w)
                assert demand==X[g]+eps[g]>=max(0,X[g])
                N["receiver"]+=1
            N["paired"]+=1
            H.update((f"{a},{b},{t},"+','.join(descriptor)+'\n').encode('ascii'))
assert N['paired']==28335 and N['canonical']==259730 and N['hall']==4495
print(dict(sorted(N.items())))
print("paired descriptor SHA256",H.hexdigest())
