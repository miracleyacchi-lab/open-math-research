"""Exact integer checks for the one-sided arm theorem; no floating arithmetic."""
from random import Random
import json
import numpy as np

def rank_mod(rows, prime):
    if not rows:
        return 0
    a = np.array(rows, dtype=np.int64) % prime
    r = 0
    for j in range(a.shape[1]):
        ix = np.flatnonzero(a[r:, j])
        if not len(ix):
            continue
        z = r + int(ix[0])
        a[[r,z]] = a[[z,r]]
        a[r,j:] = a[r,j:] * pow(int(a[r,j]), -1, prime) % prime
        if r+1 < len(a):
            a[r+1:,j:] = (a[r+1:,j:] - a[r+1:,j,None] * a[r,j:]) % prime
        r += 1
        if r == len(a):
            break
    return r

def literal_matrix(n,p,q,k,s,seed):
    rng = Random(seed)
    def v(d):
        return np.array([rng.randrange(1,97) for _ in range(d)],dtype=np.int64)
    def prod(x,y,z):
        return np.einsum('i,j,k->ijk',x,y,z).ravel()
    en,ep,eq = (np.eye(d,dtype=np.int64) for d in (n,p,q))
    rows=[]
    for _ in range(k):
        x,y=v(n),v(p)
        rows.extend(prod(x,y,e) for e in eq)
    for _ in range(s):
        y,z=v(p),v(q)
        rows.extend(prod(e,y,z) for e in en)
    return rows

def coordinate_matrix(n,p,q,k,s):
    en,ep,eq=(np.eye(d,dtype=np.int64) for d in (n,p,q))
    def prod(x,y,z):
        return np.einsum('i,j,k->ijk',x,y,z).ravel()
    rows=[]
    for i in range(k):
        rows.extend(prod(en[i],ep[0],z) for z in eq)
    pairs=[(j,l) for j in range(1,p) for l in range(q)]
    pairs.extend((0,l) for l in range(q))
    for j,l in pairs[:s]:
        rows.extend(prod(x,ep[j],eq[l]) for x in en)
    return rows

def theorem_cases():
    cases=set()
    for n in range(1,7):
        for p in range(1,5):
            for q in range(1,6):
                for k in set((0,1,n//2,n)):
                    for s in set((0,1,max(0,(p-1)*q-1),(p-1)*q,min(p*q,(p-1)*q+1),p*q)):
                        cases.add((n,p,q,k,s))
    return sorted(cases)

def run():
    result={"theorem_count":0,"coordinate_count":0,"coordinate_prime":2,"primes":[1009,1013],"failures":[],"retry_cases":[]}
    for cs in theorem_cases():
        n,p,q,k,s=cs
        target=n*s+k*min(q,p*q-s)
        coordinate_rank=rank_mod(coordinate_matrix(*cs),2)
        assert coordinate_rank==target,(cs,coordinate_rank,target)
        result['coordinate_count']+=1
        for seed in range(3):
            mat=literal_matrix(*cs,seed)
            ranks=[rank_mod(mat,P) for P in result['primes']]
            if all(r==target for r in ranks):
                if seed: result['retry_cases'].append([cs,seed])
                break
        else:
            result['failures'].append([cs,target,ranks])
        result['theorem_count']+=1
    critical=[]
    for n in range(2,9):
        for p in range(1,n):
            for u in range(1,n):
                k=(n-u)*p
                if k>n:continue
                for q in range(1,8):
                    t=k*q//n;s=p*q-t
                    exact=n*s+k*min(q,t)
                    assert n*p*q-exact==(n-k)*t
                    critical.append((n,p,q,u,k,t,(n-k)*t))
    result['critical_arithmetic_count']=len(critical)
    # Controls outside the theorem, used only to explore the balanced range.
    result['outside_controls']=[]
    for n,p,q,u in [(5,3,5,3),(5,3,5,2),(7,3,7,4),(7,3,7,3),(8,3,8,5),(8,3,8,3)]:
        k=(n-u)*p;s=(u*p*q+n-1)//n
        mat=literal_matrix(n,p,q,k,s,0)
        ranks=[rank_mod(mat,P) for P in result['primes']]
        result['outside_controls'].append(dict(n=n,p=p,q=q,u=u,k=k,s=s,ranks=ranks,ambient=n*p*q))
    print(json.dumps(result,indent=2))

if __name__=='__main__':run()
