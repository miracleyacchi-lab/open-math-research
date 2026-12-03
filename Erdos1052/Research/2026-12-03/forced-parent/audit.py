from fractions import Fraction as F
from itertools import product
from math import prod
import json

counts = {}
def check(key, assertion):
    assert assertion, key
    counts[key] = counts.get(key, 0)+1

for d in range(6,513):
    x=F(1,2**d); ell=2**(d+1)-1
    lo=1+x-x**3/(1-x)
    U=1/((1-x/3)*(1-5*x/8))
    path=F(ell+1,ell)*F(8*ell,8*ell-2)
    check('parent_path_identity',path==1/(1-5*x/8))
    check('parent_gap',U<1+F(63,64)*x<=lo)
    check('leaf_gap',1/(1-F(2,3)*x)<lo)
    check('geometric_coefficient',U-1<=F(1472,1513)*x)
    for q in (3,5,7,11,23):
        W=(1+x)/(1+x**q)
        check('prime_power_normalization',lo<=W<1+x and F(1,2)<1/W<1)

# Independent construction of C_v using exact proper-divisor products.
for b in (8,16,32):
    cv={}
    for v in range(1,202,2):
        proper=[w for w in cv if v%w==0]
        divisor=prod(cv[w] for w in proper)
        C,rem=divmod(2**(b*v)+1,divisor)
        check('cyclotomic_factorization',rem==0)
        cv[v]=C
        if v==1: continue
        tmp=v; ps=[]
        for q in range(3,v+1,2):
            if tmp%q==0:
                ps.append(q)
                while tmp%q==0: tmp//=q
        rad=prod(ps); s=v//rad; d=b*s; N=b*s*prod(q-1 for q in ps)
        x=F(1,2**d); W=F(1)
        for mask in range(1<<len(ps)):
            js=[q for i,q in enumerate(ps) if mask>>i&1]
            factor=1+x**prod(js)
            W*=factor if len(js)%2==0 else 1/factor
        norm=F(C,2**N)
        check('cyclotomic_parity',norm==(1/W if len(ps)%2 else W))
        check('cyclotomic_W_bounds',1+x-x**3/(1-x)<=W<1+x)
        check('normalized_range',F(256,257)<=norm<=F(257,256))
        for T in (1,2,3):
            values=[(j, F(2)**j*5**T/norm) for j in range(-12,3)]
            valid=[(j,z) for j,z in values if 1<z<2]
            check('unique_charge_exponent',len(valid)==1 and valid[0][0]==-2*T)
            z=valid[0][1]
            check('charge_weight_gap',z>F(40,33) if T==1 else z>F(3,2))

# Cover every modular class of the prime-power argument; residues exclude multiples of 3 or 5 except the actual primes 3,5.
for t in range(3,35):
    for q in range(3,100,2):
        if (q%3==0 and q!=3) or (q%5==0 and q!=5): continue
        for m in range(1,41):
            hits=0
            for j in range(m):
                dm3=pow(2,t,3)*pow(q,j,3)%3
                dm5=pow(2,t,5)*pow(q,j,5)%5
                charged=dm3==2 or dm5 in (1,4) or q==3
                hits+=charged
            check('uniform_count',m<=2*hits)
for d in range(6,5000,2):
    if d%5==1:
        check('parent_divisibility_11',d%10==6 and (pow(2,d+2,11)-3)%11==0)
    if d%5!=0 and d>=10:
        check('q3_orbit',any((1+pow(2,i,11)*2*(pow(2,d,11)-1))%11==0 for i in range(10)))

# Divisor-core counts checked against explicit enumeration, independent of the closed formulas.
primes=(3,5,7,11,13)
for r in range(1,6):
    for ms in product(range(1,5),repeat=r):
        cores=set(); sq=[set(),set()]; tau=prod(m+1 for m in ms)
        for exps in product(*(range(m+1) for m in ms)):
            if sum(e>0 for e in exps)%2!=1: continue
            core=tuple(max(0,e-1) for e in exps)
            cores.add(core)
            for i,excluded in enumerate((3,5)):
                if all(j%2==0 for j in core) and all(j==0 or p!=excluded for j,p in zip(core,primes)):
                    sq[i].add(core)
        C=prod(ms)-(prod(m-1 for m in ms) if r%2==0 else 0)
        check('odd_core_count',len(cores)==C)
        for idx,exc in enumerate((3,5)):
            A=[1 if p==exc else (m+1)//2 for p,m in zip(primes,ms)]
            E=prod(A)-(prod(a-1 for a in A) if r%2==0 else 0)
            check('square_core_count',len(sq[idx])==E)
        if r>=2:
            D=tau-prod(ms)
            check('divisor_bound',D>=sum(ms)+1 and D>=2**r-1 and 4*tau<=(D+1)**2)
            if r==2: check('two_factor_bound',tau-C==ms[0]*ms[1]+2)

for X in range(2,201):
    for B in range(0,X+1):
        for E in (0,1):
            if 2+4*B-3*E<=X:
                K=(X+1)//4 if E else (X-2)//4
                check('weighted_budget',B<=K and 2*B<=2*K)
assert F(320,257)>F(40,33) and F(400,257)>F(3,2) and F(500,257)>F(3,2)
assert F(320,313)>1+F(1,256)
print(json.dumps({'status':'PASS','counts':counts},sort_keys=True,indent=2))
