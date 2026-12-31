"""U2 residual census (superset): main arithmetic filters of after1325, then the
existential model band of after1326 (closed_by_bandModel=1 means removed by r1326).
Unported filters (12 negated hits, pencil gates, base1030, before1241 chain,
usableStrongZ, ready1241) are not applied, so this over-approximates the residual."""

import math, collections, csv, time
def cdiv(x,y): return -(-x//y)
def expected(a,b,c): return cdiv(a*b*c, a+b+c-2)
def L(a,b): return a+b-2
def Upper(a,b): return (a-1)*(b-1)
def srh(a,b,r): return min(Upper(a,b)-1, r*L(a,b)//(a*b-r))
def right_ends(a,b):
    out=[]
    lo=b+1; hi=Upper(a,b)-1
    if hi<lo: return out
    rlo=expected(a,b,lo); rhi=expected(a,b,hi)
    for r in range(rlo,rhi+1):
        if a*b-r<=0: continue
        c=srh(a,b,r)
        if b<c<Upper(a,b) and expected(a,b,c)==r: out.append((c,r))
    return out
def gcd(x,y): return math.gcd(x,y)
def nsub(x,y): return max(0,x-y)

def range1030(a,b,E,d):
    if d==0: return False
    m,s=E//d,E%d
    return 5<=a and 5<=d and d<nsub(b+2,a) and nsub(E,b)<=2*m and 2<=s and 2<=d-s
def band1017(a,b,E,d):
    if not(11<=a and 600<=b and (12<=a or 2*E<=3*L(a,b))): return False
    for j in range(5,a-2):
        if 3*j*j+5*j<=2*b and L(a,b)<=(j-2)*d: return True
    return False
def shortWidth1034(a,b,E,d):
    if d==0: return False
    m,s=E//d,E%d
    if not(5<=a and 5<=d and d<nsub(b+2,a) and s<=(a-3)*m): return False
    for q in range(1,(d+1)//2+1):
        if not 2*q<d: continue
        # q*E = p*d+1
        if (q*E-1)%d==0 and q*E>=1:
            p=(q*E-1)//d
            if not nsub(E,b)<=p: return False
        if (q*E+1)%d==0:
            p=(q*E+1)//d
            if not nsub(E,b)<=p: return False
    return True
def region1062_simple(a,b,E,d):
    if d==0: return False
    m,s=E//d,E%d; H=d+nsub(a,3)
    if 6<=a and 2*a<=m and m<=d and nsub(E,b)<=(a-4)*m: return True
    if 5<=d and 2*b<=E and d*(d-1)<=E and E+1!=d*d: return True
    if 5<=a and 5<=d and d<nsub(b+2,a):
        for u in range(2,nsub(a,3)+1):
            if u*H<=E and 3*nsub(E,b)+u<=E:
                if (2<=s and s<=(a-3)*m and nsub(E,b)<=(u-1)*m) or (u<=s and 2<=d-s and s<=(a-2)*m and nsub(E,b)<=(u-1)*(2*m)): return True
    return False
def single_ratio(b,E,d,r,c):
    for p in range(1,b+1):
        qlo=max(1,cdiv(p*d,E)); qhi=(p*(r-c))//r
        if qlo<=qhi: return (p,qlo)
    return None
def wider1074(a,b,E,d,r,c):
    if d==0: return False
    m,s=E//d,E%d; H=d+nsub(a,3)
    if not(2<=d and d<nsub(b+2,a) and s<=nsub(a,3)*m): return False
    if gcd(d,E)!=1: return True
    if single_ratio(b,E,d,r,c): return True
    if 3<=d:
        for q in range(1,d):
            for (p,ok) in [((q*E-1)//d,(q*E-1)%d==0),((q*E+1)//d,(q*E+1)%d==0)]:
                if not ok: continue
                for k in range(2,d):
                    if k*q>=d: break
                    if nsub(E,b)<=(k-1)*p and k*H<=E and k<=p and k<=nsub(E,k*p) and k<=s: return True
        for w in range(2,E//max(H,1)+1):
            if w*H<=E and 3*nsub(E,b)+w<=E and (nsub(E,b)<=(w-1)*(m+1) or (2<=d-s and nsub(E,b)<=(w-1)*(2*m+1))): return True
    return False
def region1074(a,b,E,d,r,c):
    if region1062_simple(a,b,E,d) or wider1074(a,b,E,d,r,c): return True
    if d>0:
        m=E//d
        for j in range(2,a-2):
            if j+3<=a and a<=d and 4*j+2<=m and d<=j*m+1: return True
    if a==4 and 2<=d and d>0 and E%d==1: return True
    return False
def slim1078(a,b,E,d):
    if d==0: return False
    m,s=E//d,E%d
    if not(3<=d and d<nsub(b+2,a)): return False
    for v in range(1,nsub(a,3)+1):
        if s>v*m: continue
        for w in range(2,E//(d+v)+1):
            if 3*nsub(E,b)+w<=E and nsub(E,b)<=(w-1)*(m+1): return True
    return False
def bounds1086(a,d,E):
    return d*d<=2*E or (5<=a and d*d+d<=3*E) or (6<=a and d*d+2*d<=4*E) or (7<=a and d*d<=4*E) or (d>0 and d*d<=4*E and E%d<=nsub(a,2)*(E//d))
def region1086(a,b,E,d,r,c):
    if region1074(a,b,E,d,r,c) or slim1078(a,b,E,d): return True
    if E<d*d and 4*a<b and 25000<=b and bounds1086(a,d,E): return True
    if d>0 and 3<=d and d<nsub(b+2,a):
        m,s=E//d,E%d
        for v in range(1,nsub(a,3)+1):
            if s>v*m: continue
            for w in range(2,E//(d+v)+1):
                if 3*nsub(E,b)+w<=E and 2<=d-s and nsub(E,b)<=(w-1)*(2*m+1): return True
    return False
def further1094(a,b,E,d):
    if d==0: return False
    m,s=E//d,E%d
    return s<=nsub(a,2)*m and ((4*a+1<=d and 2*a<=m) or (4*m+1<=d and 3<=m and ((8<=m and a<=m+4 and s<=nsub(m,3)*m) or (m<=7 and a<=11 and 2500<=d and s<nsub(m,2)*m))))
def bigRem1105(a,d,E):
    if d==0: return False
    m,s=E//d,E%d
    if not((a-2)*m<s and 3<=m and ((8<=m and s<=nsub(m,3)*m) or (m<=7 and 2500<=d and s<nsub(m,2)*m))): return False
    den=nsub(s,m*nsub(a,3))
    return s*s<=E or (4*m+1<=d and den>0 and d<=((d+nsub(a,3))//den)*nsub(s,1))
def extra1105(a,b,E,d):
    if d==0: return bigRem1105(a,d,E) if d else False
    m,s=E//d,E%d
    return bigRem1105(a,d,E) or ((a-2)*m<s and ((4*(a-2)+2<=m and s<=2*(a-3)*m+(a-2)) or (5<=a and 4*(a-2)<=m and s<=2*(a-3)*m))) or (5<=a and 2<=d and 4*a<b and 25000<=b and d*d<=4*E)
def price1263(l,E,r,k,d): return E<r and E*E<=k*d*l and E*r<=k*min(d,l)*(r-E)
def active1263(a,b,l,E,r):
    d=nsub(E,l)
    if not 0<d: return False
    if a==5:
        return (501<=b and b<=5*d and 3*d+30<=2*b) or (3*d+8<=b and price1263(l,E,r,9,d)) or (2*d+9<=b and price1263(l,E,r,7,d)) or (3*d+30<=2*b and price1263(l,E,r,6,d))
    if a==6:
        return 2*d+7<=b and ((501<=b and b<=4*d) or price1263(l,E,r,7,d))
    return False
def covers1292(a,b,d):
    return (a==5 and 77<=b and (15<=d or b<=6*d) and 3*d+30<=2*b) or (a==6 and 55<=b and (15<=d or b<=6*d) and 2*d+7<=b) or (a==7 and ((37<=b and b<=3*d) or (215<=b and 15<=d)) and 2*d<=b)
def new1314(a,b,E,d):
    return (a==5 and 94<=b and E<d*d and 3*d+30<=2*b) or (a==6 and ((55<=b and E<d*d and 2*d+7<=b) or (71<=b and (15<=d or b<=6*d or E<d*d) and d<=b+2) or (501<=b and b+4<=d+1 and 20*d<=21*(b+4)))) or (a==7 and ((((37<=b and b<=3*d) or (215<=b and 15<=d) or (96<=b and E<d*d)) and d<=b+3) or (501<=b and b+5<=d+1 and 3*d<4*(b+5))))
def band5(a,b,d): return a==5 and 15<=d and b<6*d and 5*d<=4*b+8
def band1325(a,b,c,E,d):
    l=L(a,b)
    if not l<c: return False
    return ((a==5 and 98<=b and E<d*d and 5*d<=4*b+8) or (a==6 and 71<=b and E<d*d and d<=b+2) or
     (a==6 and 501<=b and 15<=d and 20*d<=21*l) or (a==6 and 25000<=b and 15<=d and 10000*E<=21688*l) or
     (a==7 and 96<=b and E<d*d and d<=b+3) or (a==7 and 501<=b and l<=d+1 and 50*E<=129*b) or
     (8<=a and 57<=b and l<=3*d and 4*d<=5*l and E<=3*b) or (12<=a and 57<=b and l<=3*d and E<=3*b) or
     (8<=a and a<=11 and 57<=b and 4*l<=3*E and E<=3*b and (a!=8 or 3*E<=a*b)))
def residual(a,b,c,r):
    E=a*b-r; l=L(a,b); d=nsub(E,l)
    if not(E<=3*b and l+5<=c): return False
    if E%a==0 or E%b==0: return False
    if not E<d*d: return False
    if range1030(a,b,E,d) or band1017(a,b,E,d) or shortWidth1034(a,b,E,d): return False
    if region1086(a,b,E,d,r,c): return False
    if further1094(a,b,E,d): return False
    if extra1105(a,b,E,d): return False
    if active1263(a,b,l,E,r): return False
    if covers1292(a,b,d) or new1314(a,b,E,d) or band5(a,b,d) or band1325(a,b,c,E,d): return False
    return True


def star_ok(a,b,E,d):
    if not(2<=d and d<b-a+2): return False
    m,s=E//d,E%d
    if not(2<=m and (a-2)*m<s): return False
    t=s-m*(a-3)
    if s<2: return False
    R=cdiv(d,s-1)
    return R>0 and R*t<=d+a-3
def precut_ok(a,b,E,d):
    if not(2<=d and d<b-a+2): return False
    m=E//d
    # exists m', w<=a-3: m'd+w<=E<=m'(d+a-3)
    for mm in range(1,E//d+1):
        if E<=mm*(d+a-3) and mm*d<=E: return True
    return False

def owner_ok(a,b,E,d):
    if not(2<=d and d<b-a+2): return False
    H=d+a-3
    mm=E//(H+1)
    for m2 in (mm, mm+1, cdiv(E,H+1)):
        if m2>=0 and m2*H<E and E<=m2*(H+1): return True
    return False
def multi_ok(a,b,E,d):
    if not(2<=d and d<b-a+2): return False
    m,s=E//d,E%d
    return 3<=m and (a-2)*m<s and s<=(m-2)*m
def flex_ok(a,b,E,d):
    if d<3: return False
    H=d+a-3
    for q in range(1,d):
        for (p,ok) in [((q*E-1)//d,(q*E-1)%d==0 and q*E>=1),((q*E+1)//d,(q*E+1)%d==0)]:
            if not ok: continue
            for k in range(2,d):
                if k*q>=d: break
                if nsub(E,b)<=(k-1)*p and k*H<=E and k<=p and k<=nsub(E,k*p) and k-1<=d-k*q: return True
    return False


def closed_by_model(a,b,c,r,E,d):
    if not(2<=d and d<b-a+2): return False
    m84 = owner_ok(a,b,E,d) or star_ok(a,b,E,d) or multi_ok(a,b,E,d)
    m63 = m84 or precut_ok(a,b,E,d)
    rat = single_ratio(b,E,d,r,c) is not None and b<=r and c<=r
    return (m63 and rat) or (m84 and flex_ok(a,b,E,d))

if __name__=="__main__":
    rows=[]
    for a in range(5,25):
        bmax = 400 if a<=11 else 120
        for b in range(a,bmax):
            for (c,r) in right_ends(a,b):
                if residual(a,b,c,r):
                    E=a*b-r; d=E-L(a,b)
                    rows.append((a,b,c,r,E,d,E//d,E%d,int(d>=b-a+2),int(d>=b-1),int(closed_by_model(a,b,c,r,E,d))))
    with open('census_after1326.csv','w',newline='') as f:
        w=csv.writer(f); w.writerow(['a','b','c','r','E','d','m','s','d_ge_b_a_2','d_ge_b_1','closed_by_bandModel'])
        w.writerows(rows)
    print(len(rows), sum(r[-1] for r in rows))
