"""Finite exact controls for universal coset-gap and period-witness lemmas."""
from math import isqrt, prod, gcd
import hashlib,sys
import sympy as sp
sys.set_int_max_str_digits(0)
print("SymPy",sp.__version__)
def cosets(p,H):
    left=set(range(1,p))
    while left:
        a=min(left); V={a*h%p for h in H}
        left-=V
        yield sorted(V)
def gaps(V,p):
    return [y-x for x,y in zip(V,V[1:]+[V[0]+p])]
ng=0; large=0; gmax=0
for p in sp.primerange(3,3000):
    H={pow(2,j,p) for j in range(int(sp.n_order(2,p)))}
    for V in cosets(p,H):
        gs=gaps(V,p); g=max(gs); ng+=1
        assert g<=(p+1)//2
        assert g<=p-len(H)+1
        if 2*g>p:
            assert p&(p+1)==0 and g==(p+1)//2
            large+=1
        gmax=max(gmax,g)
print("doubling cosets",ng,"large-gap cases",large,"largest gap",gmax)
# Index-two inverse pair: exhaustive nontrivial subgroups and multiplicative cosets.
pairs=0; groups=0; forbidden=0
for p in sp.primerange(7,3000):
    d=int(sp.n_order(2,p))
    if 2*d!=p-1 or d%2==0: continue
    H={pow(2,j,p) for j in range(d)}
    assert p-1 not in H
    if p%3!=1 or p%5!=1: forbidden+=1
    cs=list(cosets(p,H))
    for z in sp.divisors(d):
        if z<=1: continue
        B={pow(2,d//z*j,p) for j in range(z)}
        S={(1-b)%p for b in B if b!=1}
        assert all(S.intersection(V) for V in cs)
        groups+=1
        for b in B-{1}:
            x=(1-b)%p; y=(1-pow(b,-1,p))%p
            assert x and y and y*pow(x,-1,p)%p not in H
            pairs+=1
print("index-two groups",groups,"inverse pairs",pairs,"forbidden-label primes",forbidden)
# Exact binomial drift at arbitrary p|G, including prime powers.
n=0
for G in range(3,400,2):
    T=int(sp.n_order(2,G)); C=(2**T-1)//G
    for p in sp.factorint(G):
        for m in range(1,9):
            Cm=(pow(2,T*m)-1)//G
            assert (Cm-m*C)%p==0;n+=1
print("canonical drift identities",n)
# Same independently factored auxiliary set as the preceding report.
N=1000000
spf=list(range(N+1))
for p in range(2,isqrt(N)+1):
    if spf[p]==p:
        for j in range(p*p,N+1,p):
            if spf[j]==j:spf[j]=p
def factor(n):
    d={}
    while n>1:
        p=spf[n];d[p]=d.get(p,0)+1;n//=p
    return d
def extend(m,f):
    for p,e in f.items():m[p]=max(m.get(p,0),e)
f={2:2,3:1,5:1}; hit=0; witnesses={}
for p in range(3,N+1,2):
    if spf[p]!=p:continue
    x=factor(p-1)
    if all(pow(2,(p-1)//q,p)!=1 for q in x):
        hit+=1
        extend(f,x)
        for q,e in x.items():
            if q not in witnesses or e>witnesses[q][0]:
                witnesses[q]=(e,p)
B=prod(q**e for q,e in f.items())
assert hashlib.sha256(str(B).encode()).hexdigest()=="87ae6978e1bcc796d6425cbc4f169415b443a2c1547ce2b4acf3a0f96156a667"
Bstar=prod(q**e for q,e in f.items() if q not in (2,5))
v,q=max((q**e,q) for q,e in f.items() if q not in (2,3,5))
assert v==q**witnesses[q][0]
assert v>10**5
print("prior primitive primes",hit,"B-star digits",len(str(Bstar)),"bits",Bstar.bit_length(),"SHA256",hashlib.sha256(str(Bstar).encode()).hexdigest())
print("largest prime power",v,"base",q,"exponent",witnesses[q][0],"auxiliary probe",witnesses[q][1],"forced side-prime minimum",6*v+1)
print("PASS")
# Drop factors 2,3,5: every side prime r=1 mod3 and odd.
B235=prod(q**e for q,e in f.items() if q not in (2,3,5))
print("B235 bits",B235.bit_length(),"digits",len(str(B235)),
      "SHA256",hashlib.sha256(str(B235).encode()).hexdigest())
P=[p for p in range(7,1000) if spf[p]==p]
# Strong pseudoprime tests are used only as necessary tests for primality;
# any failure proves composite, regardless of the size of n.
BASES=(2,3,5,7,11,13,17)
smallP=[p for p in P if p<1000]
def strong_tests(n):
    d=n-1;t=0
    while d%2==0:d//=2;t+=1
    for a in BASES:
        if a%n==0:continue
        z=pow(a,d,n)
        if z in (1,n-1):continue
        for _ in range(t-1):
            z=z*z%n
            if z==n-1:break
        else:return False
    return True
def candidates_mr(b,independent=False):
    M=(1<<b)+1; eligible=[]
    if independent:
        for h in range(1,b+1):
            x=1<<h;w=0
            while x<=M:
                y=x-1
                if (h+w)%2==1 and (gcd(h,w)==1 if w else sp.isprime(h)) and y>=7 and y not in (79,157,313):
                    eligible.append((h,w,y))
                x*=5;w+=1
    else:
        w=0;p5=1
        while 2*p5<=M:
            for h in range(1,(M//p5).bit_length()):
                if (h+w)%2!=1 or (w and gcd(h,w)>1) or (not w and spf[h]!=h):continue
                y=(p5<<h)-1
                if y>=7 and y not in (79,157,313):eligible.append((h,w,y))
            w+=1;p5*=5
    ps=list(sp.primerange(7,1000)) if independent else smallP
    filt=[(h,w,y) for h,w,y in eligible if all(y==p or y%p for p in ps)]
    test=(lambda y: sp.ntheory.primetest.mr(y,list(BASES))) if independent else strong_tests
    hits=sorted((h,w,y) for h,w,y in filt if test(y))
    return len(eligible),len(filt),hits
best=None
for b in (325,326,327,328,329,330,331,332):
    d,c,hits=candidates_mr(b);n=len(hits)
    impossible=B235*6**n >= (1<<(b*n))
    print("MR side cap 2^",b,"eligible",d,"trial survivors",c,"strong-test survivors",n,"excluded",impossible,flush=True)
    if impossible:best=b; best_data=(d,c,hits)
assert best is not None and best==326
assert candidates_mr(best,independent=True)==best_data
print("independent MR and reverse-enumeration agreement at",best,"survivors",len(best_data[2]))
print("FINAL ALL CHECKS PASS")
