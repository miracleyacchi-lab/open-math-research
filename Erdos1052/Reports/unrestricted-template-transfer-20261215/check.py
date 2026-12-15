from fractions import Fraction as F
from math import prod, gcd, isqrt

def factor(n):
    result={}
    d=2
    while d*d<=n:
        while n%d==0:
            result[d]=result.get(d,0)+1
            n//=d
        d+=1 if d==2 else 2
    if n>1:result[n]=result.get(n,0)+1
    return result
def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

# (A) Exact zero-target denominator, without any protected odd prime.
for x in range(1,301):
    y=(5**x).bit_length()-1
    vals=[F(2**y,5**x),F(5**x,2**(y+1)),F(2**(y+2),3*5**x)]
    assert [v.denominator for v in vals]==[5**x,2**(y+1),3*5**x]
    assert all(v.denominator>=5**x for v in vals)
    assert vals[0]*F(5**x,2**y)==vals[1]*F(2**(y+1),5**x)==vals[2]*F(3*5**x,2**(y+2))==1
print('exact zero-target controls: 900')

# (B) Affine-order bound, all residues of V for each modulus and each smooth M.
checks=0
for q in range(3,100):
    if q==5 or not prime(q):continue
    for M in [2**h*5**w for h in range(1,5) for w in range(3)]:
        assert gcd(q,M)==1
        for V in range(q):
            a,b=1,0
            for r in range(1,q+1):
                a,b=M*a%q,(M*b-V)%q
                if (a,b)==(1,0):break
            assert (a,b)==(1,0) and r<=q
            if M%q!=1:assert (q-1)%r==0
            else:assert q%r==0
            checks+=1
print('affine-order controls:',checks)

# (C) Genuine increasing prime block, attached to a locally admissible tree.
# NOT an actual UPN and not an odd-H2 candidate (79 belongs to its local tree).
ps=[88339,176677,8833849,17667697,883384849]
ms=[2,50,2,50]
assert all(prime(p) and p%3==1 for p in ps)
assert all(p*m-1==q for p,m,q in zip(ps,ms,ps[1:]))
q=ps[0];M=prod(ms[:2]);P=ps[2]
assert M==100 and q<=P and M*(q-1)+1<=P
assert len(ms)//2<q
assert ps[-1]<q*M**2
assert M-1==99 and (M-1)%3==0
# Re-evaluate the normalized tree exactly using the four base rows and even template.
assert factor(88340)=={2:2,5:1,7:1,631:1}
assert factor(632)=={2:3,79:1}
assert factor(80)=={2:4,5:1}
Ds=[8,80,8*80,20*8*8*80]
D0=Ds[-1]
D1=D0*M**2
atoms=[(d,-1,i) for i,d in enumerate(Ds)]
# j=1 of t=2: -1/(D0*2)-1/(D0*2*99)+1/(D0*100*2*99)
atoms += [(D0*2,-1,4),(D0*2*99,-1,5),(D0*M*2*99,1,6),
          (D0*99,-1,7),(D1*99,1,8)]
def evalf(S):
    f7=1-F(int(0 in S),Ds[0])
    f79=1-F(int(1 in S),Ds[1])
    f631=f79-F(int(2 in S),Ds[2])
    fbase=f7*f631-F(int(3 in S),D0)
    return fbase+sum((F(s,d) for d,s,i in atoms if i>=4 and i in S),F(0))
atoms.sort()
S=set();last=F(1);den=1;loss=0
for d,s,i in atoms:
    S.add(i);den*=d
    f=evalf(S)
    assert 0<f<=1 and den%f.denominator==0 and abs(f-last)<=F(1,d)
    # Old 3-protection: would have 3*D1*f a 3-adically divisible integer.
    v=3*D1*f
    if v.numerator%3!=0:loss+=1
    last=f
assert last==F(ps[-1],D1) and loss>0
print('even-template actual prime chain controls:',len(ps),'labels,',len(atoms),'prefixes,',loss,'without guaranteed factor 3')

# (D) Source closures for a small exact exponent rectangle, with multiplicity.
def closure(a,e):
    roots=[];seen=set();rows={}
    def insert(p,color):
        if p in seen:return False
        seen.add(p)
        ff=factor(p+1)
        h=ff.pop(2,0);w=ff.pop(5,0)
        if any(k!=1 for k in ff.values()):return False
        rows[p]=(color,h,w,tuple(ff))
        return all(insert(q,color) for q in ff)
    c=factor(2**a+1).get(5,0)
    for color,src in [(2,2**a+1),(5,5**e+1)]:
        ff=factor(src);ff.pop(2,None);ff.pop(5,None)
        if any(k!=1 for k in ff.values()):return
        roots += [(color,p) for p in ff]
        if not all(insert(p,color) for p in ff):return
    n=2**a*5**e*prod(rows)
    if (2**a+1)*(5**e+1)*prod(p+1 for p in rows)!=2*n:return
    X=c+sum(w for co,h,w,ch in rows.values() if co==2)
    Y=sum(h for co,h,w,ch in rows.values() if co==5)
    return n,X,Y,c,rows,roots

actual=[];frontiers=0
for a in range(1,13):
    for e in range(1,7):
        z=closure(a,e)
        if z is None:continue
        n,X,Y,c,rows,roots=z
        actual.append((a,e,n,X,c))
        assert X>=1 and 2**Y<5**X<2**(Y+1) and e<5**X
        for color in (2,5):
            D=prod(2**h*5**w for co,h,w,ch in rows.values() if co==color)
            R=prod(p for co,p in roots if co==color)
            f=F(R,D)
            rho=F(5**X,2**Y) if color==2 else F(2**(Y+1),5**X)
            E=a if color==2 else e
            assert rho*f==1+F(1,color**E)
            assert F(1,color**E)<=F(2,5**X)
        Ls=sorted(p for p,v in rows.items() if v[0]==2)
        active=set();H=W=0
        for P in Ls:
            A=prod(active);r=len(active);L0=X-W
            dd=5**L0*A-2**(Y+H)
            assert dd>=1
            C0=2*r+4*(L0+1)
            assert P<=1+F(2*C0*5**L0*A,2*dd-1)
            assert P<=1+2*C0*5**X*A
            co,h,w,ch=rows[P];assert set(ch)<=active
            active.difference_update(ch);active.add(P)
            H+=h;W+=w;frontiers+=1
        assert a==Y+H and X==W+c
        assert 2**a+1==5**c*prod(active)
assert (2,1,60,1,1) in actual and (6,1,87360,1,1) in actual
print('small exact source identities:',actual)
print('actual binary prefix controls:',frontiers)
assert 14**2*30**12*3**9*4 < 100*10**24
print('PASS; finite controls check identities only, not general UPN finiteness')
