"""Exact finite checks on the size relaxation (no conjectural primality assumptions)."""
from decimal import Decimal, localcontext
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import gcd,lcm,prod

SEED = (3,7,13,19,31,37,61,73,79,103,127,157,199,313,397,487,499,823,
        997,1249,1279,1459,1993,1999,2503,2539,2557,2917,4999,49999,1249999,7812499)
TESTED = (3,7,11,13,17,19,23,29,31)
KNOWN = {
    6:{2:1,3:1},60:{2:2,3:1,5:1},90:{2:1,3:2,5:1},
    87360:{2:6,3:1,5:1,7:1,13:1},
    146361946186458562560000:{2:18,3:1,5:4,7:1,11:1,13:1,19:1,37:1,79:1,109:1,157:1,313:1}
}

@lru_cache(None)
def factors(value):
    out={}
    p=2
    while p*p<=value:
        while value%p==0:
            value//=p
            out[p]=out.get(p,0)+1
        p+=1 if p==2 else 2
    if value>1:
        out[value]=1
    return out


def controls():
    for n,fac in KNOWN.items():
        assert prod(p**t for p,t in fac.items())==n
        assert all(factors(p)=={p:1} for p in fac)
        assert prod(p**t+1 for p,t in fac.items())==2*n
        hubs={2,5}|{p for p,t in fac.items() if t>1}
        root_count=0
        for base in hubs&fac.keys():
            f=factors(base**fac[base]+1)
            roots=set(f)-hubs
            assert all(f[q]==1 and q in fac and fac[q]==1 for q in roots)
            stripped=(base**fac[base]+1)//prod(q**f[q] for q in f.keys()&hubs)
            assert stripped==prod(roots)
            root_count+=len(roots)
        print('known',n,'ordinary-source-roots',root_count)


def check_seed():
    assert all(factors(p)=={p:1} and (p==3 or p%3==1) for p in SEED)
    arrivals={}
    for p in SEED:
        for q,t in factors(p+1).items():
            arrivals[q]=arrivals.get(q,0)+t
    assert arrivals[2]==81 and arrivals[5]==42
    assert all(q in SEED and v==1 for q,v in arrivals.items() if q not in (2,5))
    assert 3 not in arrivals
    binary=prod(Fraction(p+1,p) for p in SEED if p!=3)
    assert binary>Fraction(3,2)
    return binary


def poly_rows(count,k):
    v=[-1,k]
    out=[]
    for _ in range(count):
        out.append(v)
        v=[-1]+v
    return out


def resultant(f,g):
    # Sylvester determinant by fraction-free elimination.
    m,n=len(f)-1,len(g)-1
    mat=[]
    for poly,rows in ((f,n),(g,m)):
        for i in range(rows):
            mat.append([0]*i+poly[::-1]+[0]*(rows-i-1))
    prev=1; sign=1
    for i in range(m+n-1):
        if mat[i][i]==0:
            j=next((j for j in range(i+1,m+n) if mat[j][i]),None)
            if j is None:return 0
            mat[i],mat[j]=mat[j],mat[i];sign=-sign
        for j in range(i+1,m+n):
            for k in range(i+1,m+n):
                z=mat[i][i]*mat[j][k]-mat[j][i]*mat[i][k]
                assert z%prev==0
                mat[j][k]=z//prev
        prev=mat[i][i]
    return sign*mat[-1][-1]


def log_bounds(x,terms):
    z=(x-1)/(x+1); z2=z*z; zp=z
    total=0
    for i in range(terms):
        total+=zp/(2*i+1)
        zp*=z2
    return 2*total,2*(total+zp/((2*terms+1)*(1-z2)))


def approximate_rotation(n,d,b,period,upper_ratio):
    # Decimal values select integer exponents; rigorous Fraction bounds check them.
    with localcontext() as c:
        c.prec=230
        l2=Decimal(2).ln();l5=Decimal(5).ln()
        middle=((Decimal(3)/2).ln()+(Decimal(upper_ratio.numerator)/upper_ratio.denominator).ln())/2
        alpha=Decimal(n)*l5/(Decimal(d)*l2)
        beta=(middle/l2-43*l5/l2+2+b+d)/(d*period)
        num,den=Fraction(alpha).as_integer_ratio()
        p0,p1,q0,q1=0,1,1,0
        while q1<10**7*d*period:
            q,rem=divmod(num,den)
            p0,p1,q0,q1=p1,q*p1+p0,q1,q*q1+q0
            num,den=den,rem
        index=(pow(p1,-1,q1)*round(beta*q1))%q1+q1
        t=round(alpha*index-beta)
        h=1+period*t; w=period*index
    assert h>1 and w>0 and gcd(h,period)==1 and w%period==0
    digits=max(len(str(43+n*w)),len(str(2+b+d*h)))
    two=log_bounds(Fraction(2),4*digits+38)
    five=log_bounds(Fraction(5),4*digits+38)
    zlo=(43+n*w)*five[0]-(2+b+d*h)*two[1]
    zhi=(43+n*w)*five[1]-(2+b+d*h)*two[0]
    assert log_bounds(Fraction(3,2),18)[1]<zlo<=zhi<log_bounds(upper_ratio,18)[0]
    return h,w


def check_numeric_paths():
    roots=(7,19)
    for t in (10,20,50):
        for bottom in roots:
            x=bottom; power=1; acc=Fraction(1)
            for k in range(1,102):
                x=t*x-1
                power*=t
                acc*=(1+Fraction(1,x))
                assert x==power*bottom-(power-1)//(t-1)
                assert Fraction(power*bottom,x)==acc
                assert power*(bottom-1)<x<power*bottom


def main():
    controls()
    upper_ratio=check_seed()
    check_numeric_paths()
    banned=set(SEED)|set(TESTED)
    base_period=lcm(60,*(q-1 for q in banned))
    for n,d,b in ((2,3,12),(26,27,base_period),(266,267,base_period)):
        period=base_period
        if (n,d)==(2,3):
            polys=poly_rows(n,1)+poly_rows(d,2**b)
            at_two=[sum(c*2**j for j,c in enumerate(p)) for p in polys]
            assert all(gcd(v,prod(banned))==1 for v in at_two)
            assert all(gcd(x,y)==1 for x,y in combinations(at_two,2))
            bad=set()
            for f,g in combinations(polys,2):
                det=abs(resultant(f,g))
                assert det
                bad.update(factors(det))
            period=lcm(base_period,*(q-1 for q in bad-{2,5}))
        else:
            assert b%base_period==0
        h,w=approximate_rotation(n,d,b,period,upper_ratio)
        a=81+b+(n+d)*h
        e=43+(n+d)*w
        assert a%4==2 and a%5 and e%6==1
        assert a%60 in (14,38) and e%60==43
        h2,h5=79+n*h,2+b+d*h
        w2,w5=42+n*w,d*w
        direct2,direct5=1,1
        assert (direct2+h2+h5,direct5+w2+w5)==(a+1,e)
        for r in banned-{2,5}:
            assert pow(2,h,r)*pow(5,w,r)%r==2
        print('path lengths',n,d,'digits(a,e)',len(str(a)),len(str(e)),
              'root product inequalities exact; all-label coprimality',
              'resultant-certified' if (n,d)==(2,3) else 'not tested in this witness')
    print('SCALAR_FORESTS_PASS')

if __name__=='__main__':main()
