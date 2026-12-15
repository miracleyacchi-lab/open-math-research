from math import gcd, prod, isqrt

# Forward exhaustive graph: the saturated predecessor must be unique.
sets = [(2,), (2,5), (2,3,5), (2,7), (2,3,11)]
graphs = edges = 0
for T in sets:
    for d in range(1,81):
        if gcd(d,prod(T)) != 1: continue
        graphs += 1
        incoming = {}
        for z in range(1,d+1):
            if gcd(z,prod(T)) != 1: continue
            for m in range(2,2*d+1):
                t=m
                for q in T:
                    while t%q==0: t//=q
                if t!=1: continue
                zz=m*z-d
                if 1<=zz<=d and gcd(zz,prod(T))==1:
                    assert zz not in incoming
                    incoming[zz]=(z,m)
                    edges += 1
        for zz,(z,m) in incoming.items():
            t=d+zz
            for q in T:
                while t%q==0: t//=q
            assert t==z and (d+zz)//t==m
print('saturated_graphs',graphs,'edges',edges)

# Small exact finite-band examples, not a bound for the open conjecture.
def prime(p): return p>=2 and all(p%d for d in range(2,isqrt(p)+1))
cases=nodes=0
for p in (3,7,11):
    for d in range(1,7):
        for z in range(1,d+1):
            cases+=1
            todo=[(p,z)]
            while todo:
                x,t=todo.pop();nodes+=1
                for m in range(2,2*d//t+1):
                    y=m*t-d; q=m*x-1
                    if 0<y<=d and prime(q):todo.append((q,y))
print('finite_band_cases',cases,'nodes',nodes)

# Affine maps invertible modulo a starting prime return to zero.
count=0
for p in (3,5,7,11,13,17,19,23):
    for u in range(2,30):
        if gcd(u,p)!=1: continue
        for v in range(1,20):
            x=0
            for i in range(1,p+1):
                x=(u*x-v)%p
                if x==0: break
            assert x==0
            count+=1
print('affine_returns',count)
