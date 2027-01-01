# Rational root, exact integral seed, and physical strict-gate classification
Research sequel to the exact conservative slope classification and affine generator, 2027-01-01. Reuses general physical theorem; no new arbitrary matrix assumption. NOT full AOP, no Lean. All final certificates exact; bounded search absence is not impossibility except for explicitly proved congruence cases.

## 1. Universal lower-room rational root and genuine integer obstruction
Put (u=m/(\delta+1)>0). For room (R=+1), if (u\ne1) the triple
    A*=−(u−1)²/u, B*=−1/[u(u−1)], C*=u/(u−1)
has sum (3-u) and product (1/u), directly by expansion. Hence the required rational triple always exists except possibly (u=1), where this formula is singular. For room R=0 and u=1 the triple (1,1,1) works. For R=0 or −1 and other ratios fixed rational triples were found by exact bounded denominator search, not a universal claim.

Independently, any exact integer star profile with R=±1 has (D=(\delta+1)(mp+1)-mR), (d=mp+1,c=mr+1), (a+b=m(p\delta-r-R)+\delta+2), (abcd\equiv R\pmod D). For every prime ℓ dividing gcd(m,δ+1), reduction yields c=d=1, a+b=1, ab=R modℓ, so (X^2-X+R\) has a root modℓ. If no root, NO such integer star profile at all. In particular m even, δ odd is impossible for either R=±1 (equivalently odd product forces a,b both odd although their sum is odd). For (6,2,−1), square disc 5≡2 mod3 impossible; for (5,4,+1), −3≡2 mod5 impossible. This obstruction is about this exact star count arithmetic, not Segre defectivity.

## 2. Seed verification and what is completely classified
The strict capacity classification permits exactly 28 (m,δ) pairs. We consider 84 triples with R∈{−1,0,1}. The exact congruence obstruction rules out 24; exact rational-root plus exact integer seed plus STRICT positive slopes accepted for 30; remaining 30 have no root found within common denominator bound Q≤1000 (no impossibility implication). Counts by R: `{"0":{"PASS":10,"root?":18},"1":{"IMP":12,"PASS":16},"-1":{"IMP":12,"root?":12,"PASS":4}}`.
In particular R=+1 within this conservative gate is completely classified: 12 of 28 are excluded by the proven congruence, all other 16 have valid rational root and one exact seed with positive strict margins. No positive R+1 pair remains undecided inside this geometric slope region. Other rooms remain incomplete only as this affine-root method; nonaffine profiles may exist. The formerly singular root cases (4,3,+1),(5,4,+1) are both ruled out by integer obstruction, so the singular rational-root question is unnecessary here.
Each accepted seed data (p,r,a,b,c,d,s,h) satisfies exact rank divisibility and integral h. Set p*=(mR−δ−1)/(m(δ+1)); slope x=(a−A*)/(p−p*), y=(b−B*)/(p−p*), z=(c−C*)/[m(p−p*)]. This gives x+y=m(δ−z). Reserve slope w=max(z,δ−z); choose exact reserve ρ=max(r,g0,4). All four strict asymptotic margins are checked positive as rational numbers (nonreserve slopes positive also explicitly checked). Thus for sufficiently large points on the generated integer progression all physical integer gates hold, including variable reserve w≠z. No explicit finite onset claimed here.
For each seed choose integer T=lcm(denominators of x,y,z). Along p=p0+Tt the dimensions and r are integer and their sum relation holds identically. Exact polynomial division computes coefficients s(t),h(t); all are rational with integer constants. P=lcm(their coefficient denominators), so t=Pn gives integral s,h for EVERY n integer; for sufficiently large integer n the strict gate applies and proves both critical ranks by earlier R±1 argument (R0 perfect), hence all ordinary ranks. Source check actually divides both polynomials, rejecting nonzero remainder.
All-axis blocked condition for nonzero room: check each affine factor size ≤D/2 for sufficiently large p, comparing leading and then constant coefficients exactly. Those flagged 'yes' genuinely defeat every initial same-sign split. For room zero no such flag. The table contains 30 accepted parameter profiles, not a claim of pairwise disjoint or wholly new compared with earlier examples; previous family proofs need no rerun.

|m|δ|R|seed p,r,a,b|root A*,B*,C*|T × P|eventual all-axis blocked|
|--|--|--|--|--|--|--|
|4|1|0|3, 1, 5, 6|1/2, 1/2, 2|13 × 13|N/A|
|4|2|0|11, 8, 29, 31|1/2, 1, 3/2|30 × 15|N/A|
|4|2|1|15, 11, 35, 41|-9/4, -1/12, 4|179 × 179|yes|
|4|3|0|20, 27, 64, 73|1, 1, 1|9 × 9|N/A|
|4|4|-1|16, 31, 69, 73|-9/2, -1/30, 25/3|141 × 47|yes|
|4|4|1|7, 12, 28, 38|-4, 25/4, -1/20|564 × 141|yes|
|5|1|-1|10, 5, 11, 22|-5/3, 36/5, -1/30|1605 × 107|yes|
|5|1|0|8, 4, 11, 12|5/12, 9/20, 32/15|2460 × 82|N/A|
|5|1|1|4, 1, 6, 7|-9/10, -4/15, 5/3|111 × 37|no|
|5|2|-1|19, 18, 53, 56|-5/2, -1/30, 36/5|2930 × 293|yes|
|5|2|1|19, 18, 42, 57|-9/10, 5/2, -4/15|2830 × 283|yes|
|5|3|1|14, 21, 50, 55|-16/5, -1/20, 5|279 × 279|yes|
|5|4|0|152, 310, 740, 756|1, 1, 1|761 × 761|N/A|
|6|1|0|15, 9, 19, 20|1/6, 4/3, 3/2|182 × 91|N/A|
|6|2|0|19, 21, 48, 58|1/2, 2, 1/2|230 × 115|N/A|
|6|2|1|11, 12, 29, 29|-1/2, -1/2, 2|65 × 65|yes|
|7|1|1|12, 6, 16, 22|-25/14, -4/35, 7/5|815 × 163|no|
|7|2|1|83, 99, 218, 248|-16/21, -9/28, 7/4|6956 × 1739|yes|
|9|1|-1|17, 12, 23, 34|-4/5, -1/30, 25/3|4755 × 317|yes|
|9|1|1|19, 13, 24, 24|-49/18, -4/63, 9/7|2345 × 335|no|
|11|1|1|14, 10, 17, 19|-81/22, -4/99, 11/9|207 × 23|no|
|13|1|1|25, 18, 38, 43|-121/26, -4/143, 13/11|7029 × 639|no|
|15|1|1|69, 51, 125, 133|-169/30, -4/195, 15/13|26741 × 2057|no|
|16|1|0|74, 58, 113, 146|1/12, 9/4, 2/3|711 × 237|N/A|
|17|1|1|71, 55, 124, 134|-225/34, -4/255, 17/15|35985 × 2399|no|
|19|1|1|326, 261, 577, 642|-289/38, -4/323, 19/17|210307 × 12371|no|
|20|1|0|102, 82, 199, 204|1/10, 2/5, 5/2|4082 × 2041|N/A|
|21|1|0|148, 120, 288, 303|-289/42, 168/17, -1/714|2219826 × 6218|N/A|
|21|1|1|484, 395, 921, 930|-361/42, -4/399, 21/19|385871 × 20309|no|
|23|1|1|1095, 905, 2165, 2185|-441/46, -4/483, 23/21|1057329 × 50349|no|

## 3. Exact search method and reproducibility
Root search enumerates all possible integral numerators with common denominator Q≤1000; fixing one numerator dividing product reduces remaining pair to exact integer quadratic. Absence here is only bounded absence. Seed discovery uses a symmetric open slope planning grid and bounded modular quadratic solver, not a completeness claim about seed absence. All accepted witnesses are independently checkable without search by substituting the table or JSON into the exact equations/margins. R=0 combined congruence includes integral h; R±1 automatic h but checked. Seed search caps p≤400 except (21,1,+1),(23,1,+1) extended to p≤5000. Environment Python3 sympy; all source/log below. Run root source and seed source separately. Final seed source output exit0.

### Bounded root search source
```python

from fractions import Fraction as F
from math import isqrt
from sympy import divisors
pairs = [(m,de) for m in range(4,24) for de in range(1,m+1)
         if (m in (4,5) and de<=4) or (m in (6,7) and de<=2) or (8<=m<=23 and de==1)]
def smallest_roots(m,de,R,Qmax=1000):
    T=F(de+1,m); S=F(3)-F(m*R,de+1)
    for Q in range(1,Qmax+1):
        P=T*Q**3; SP=S*Q
        if P.denominator!=1 or SP.denominator!=1:continue
        P=int(P); SP=int(SP)
        D=divisors(P)
        for x in D+[-v for v in D]:
            rem=SP-x
            yz=P//x
            disc=rem*rem-4*yz
            if disc<0:continue
            z0=isqrt(disc)
            if z0*z0!=disc or (rem+z0)%2:continue
            y=(rem+z0)//2;z=(rem-z0)//2
            answer=tuple(sorted((F(x,Q),F(y,Q),F(z,Q))))
            assert sum(answer)==S and answer[0]*answer[1]*answer[2]==T
            return Q,answer
    return None
if __name__=='__main__':
    import json
    for m,de in pairs:
        ans=[]
        for R in (-1,0,1):
            v=smallest_roots(m,de,R)
            ans.append(None if v is None else (v[0],[str(x) for x in v[1]]))
        print(m,de,json.dumps(ans,separators=(',',':')),flush=True)

```
### Seed+progression exact source
```python

from fractions import Fraction as F
from math import gcd,lcm
from itertools import permutations
from collections import defaultdict
import json
from sympy import sqrt_mod

# Bounded root table retained from the earlier exact denominator search.
RT={
(4,1,-1):("1/12","9/4","8/3"),(4,1,0):("1/2","1/2","2"),
(4,2,0):("1/2","1","3/2"),(4,3,0):("1","1","1"),
(4,4,-1):("-9/2","-1/30","25/3"),
(5,1,-1):("-5/3","-1/30","36/5"),(5,1,0):("5/12","9/20","32/15"),
(5,2,-1):("-5/2","-1/30","36/5"),
(5,4,0):("1","1","1"),
(6,1,0):("1/6","4/3","3/2"),
(6,2,-1):("1/12","9/4","8/3"),(6,2,0):("1/2","1/2","2"),
(9,1,-1):("-4/5","-1/30","25/3"),
(14,1,-1):("1/42","9/14","28/3"),
(16,1,0):("1/12","2/3","9/4"),
(20,1,0):("1/10","2/5","5/2"),
(21,1,0):("-289/42","-1/714","168/17")}
pairs=[(m,de) for m in range(4,24) for de in range(1,m+1)
       if (m in (4,5) and de<=4) or (m in (6,7) and de<=2) or (8<=m<=23 and de==1)]
for m,de in pairs:
    u=F(m,de+1)
    if u!=1:RT[m,de,1]=(-(u-1)**2/u,-1/(u*(u-1)),u/(u-1))
RT={key:tuple(map(F,v)) for key,v in RT.items()}
for (m,de,R),abc in RT.items():
    assert sum(abc)==3-F(m*R,de+1)
    assert abc[0]*abc[1]*abc[2]==F(de+1,m)

def margins(m,de,x,y,z):
    if not 0<z<de:return None
    w=max(z,de-z); nA=x-w; nB=y-w
    if min(nA,nB)<=0:return None
    eta=x*y/(de+1); T=z*eta
    return (min(eta/2,w)-max(0,eta-nB),
            min(eta/2,w)-max(0,eta-nA),
            nA*nB/2-T+min(T/2,nA*w/2)+min(T/2,nB*w/2),
            T/2-max(0,T-nA*nB))

def exact_seed(m,de,R,p,r,bounds=(0,1)):
    d=m*p+1;c=m*r+1;g=p*de-r-R;S=m*g+de+2
    if r<1 or g<2 or S<4:return
    D=(de+1)*d-m*R
    if R:
        if gcd(c,D)>1:return
        v=R*pow((c*d)%D,-1,D)%D
        # Quadratic discriminant modulo 4D always valid; filter residue
        # classes against actual S and required positivity.
        roots=sqrt_mod(S*S-4*v,4*D,all_roots=True)
        candidates=sorted({((S+x)//2)%D for x in roots if (S+x)%2==0})
    else:
        # c a(S-a) congruence reduced by gcd before using inverse.
        t=(de+1)*((m-1)*p+1);gcd0=gcd(c,D)
        if t%gcd0:return
        mod=D//gcd0
        v=(t//gcd0)*pow((c//gcd0)%mod,-1,mod)%mod if mod>1 else 0
        roots=sqrt_mod(S*S-4*v,4*mod,all_roots=True)
        candidates=sorted({((S+x)//2)%mod+i*mod for x in roots if (S+x)%2==0
          for i in range(1+(S-2)//mod)})
    for a in candidates:
        b=S-a
        if min(a,b)<2:continue
        N=a*b*c*d
        if (N-R)%D!=0:continue
        s=(N-R)//D
        if (s-(m-1)*p-1)%d!=0:continue
        h=(s-(m-1)*p-1)//d
        if h<1:continue
        yield a,b,c,d,s,h

def run(key,Pmax=400):
    m,de,R=key;abc=RT[key];pr=F(m*R-de-1,m*(de+1))
    # Search over a symmetric slope interval. This planning grid is NOT a
    # proof of absence; every final candidate is verified exactly below.
    good=[]
    for i in range(1,5000):
        z=F(de*i,5000);x=m*(de-z)/2
        mm=margins(m,de,x,x,z)
        if mm is not None and min(mm)>0:good.append(float(z))
    if not good:raise AssertionError(key)
    zlo,zhi=min(good),max(good)
    roots=sorted(set(permutations(abc)))
    for p in range(2,Pmax+1):
      # For each p and possible root C*, allowable exact-sloped r lives
      # near this open grid interval. Extra width admits edge rounding.
      candr=set()
      for A,B,C in roots:
        for r in range(max(1,int(zlo*float(p-pr)+float(C-1)/m)-2),min(p*de-R-1,int(zhi*float(p-pr)+float(C-1)/m)+3)+1):
            candr.add(r)
      # Closer to interval midpoint first, deterministic.
      for r in sorted(candr,key=lambda z:(abs(z-p*(zlo+zhi)/2),z)):
       for a,b,c,d,s,h in exact_seed(m,de,R,p,r):
        for A,B,C in roots:
            x=(a-A)/(p-pr);y=(b-B)/(p-pr);z=(c-C)/(m*(p-pr))
            mm=margins(m,de,x,y,z)
            if mm is None or min(mm)<=0:continue
            assert x+y==m*(de-z)
            if x<y:pass
            return {"m":m,"delta":de,"room":R,"seed":[p,r,a,b,c,d,s,h],
                    "root":[str(A),str(B),str(C)],"slopes":[str(x),str(y),str(z)],
                    "margins":[str(v) for v in mm],"allaxis_blocked_eventual":max(x,y,m*z,m)<F(m*(de+1),2)}
    return {"m":m,"delta":de,"room":R,"seed":None,"limit_p":Pmax,"slope_interval":[zlo,zhi]}


from sympy import factorint
def obstruction(key):
    m,de,R=key
    if R==0:return []
    return [ell for ell in factorint(gcd(m,de+1)) if all((a*a-a+R)%ell for a in range(ell))]

def progression(data):
    if 'seed' not in data or data['seed'] is None:return data
    m,de,R=data['m'],data['delta'],data['room']
    p,r,a,b,c,d,s,h=data['seed']; A,B,C=map(F,data['root'])
    x,y,z=map(F,data['slopes'])
    pr=F(m*R-de-1,m*(de+1)); D=(de+1)*d-m*R
    T=lcm(x.denominator,y.denominator,z.denominator)
    def mul(A,B):
        ans=[F(0)]*(len(A)+len(B)-1)
        for i,x in enumerate(A):
            for j,y in enumerate(B):ans[i+j]+=x*y
        return ans
    def div(A,B):
        A=list(map(F,A));B=list(map(F,B));Q=[F(0)]*(len(A)-len(B)+1)
        for i in range(len(Q)-1,-1,-1):
            Q[i]=A[i+len(B)-1]/B[-1]
            for j,b in enumerate(B):A[i+j]-=b*Q[i]
        assert all(t==0 for t in A)
        return Q
    N=[F(1)]
    for mark in [(a,T*x),(b,T*y),(c,m*T*z),(d,m*T)]:N=mul(N,mark)
    N[0]-=R
    S=div(N,[D,(de+1)*m*T]); assert S[0]==s
    numer=S[:];numer[0]-=(m-1)*p+1;numer[1]-=(m-1)*T
    H=div(numer,[d,m*T]);assert H[0]==h
    P=lcm(*(u.denominator for u in S+H))
    data['step_TP']=[int(T),int(P)]
    data['s_poly']=[str(v) for v in S];data['h_poly']=[str(v) for v in H]
    # Exact eventual half-total test, including equal leading slopes.
    ds=F(m*(de+1),2);di=F(de+1-m*R,2)
    lines=[(x,A-x*pr),(y,B-y*pr),(m*z,C-m*z*pr),(F(m),F(1))]
    data['allaxis_blocked_eventual']=None if R==0 else all(t<ds or(t==ds and k<=di) for t,k in lines)
    return data
if __name__=='__main__':
    stats=defaultdict(int)
    for key in sorted((m,de,R) for m,de in pairs for R in (-1,0,1)):
        obs=obstruction(key)
        if obs:
            stats['arith_impossible']+=1
            print(json.dumps(dict(key=key,obstruction=obs),separators=(',',':')),flush=True)
        elif key in RT:
            v=run(key,5000 if key in ((21,1,1),(23,1,1)) else 400)
            stats['seed_pass' if v['seed'] is not None else 'seed_missing']+=1
            print(json.dumps(progression(v),separators=(',',':')),flush=True)
        else:
            stats['root_missing']+=1
            print(json.dumps(dict(key=key,root_missing=True),separators=(',',':')),flush=True)
    print(json.dumps(stats),flush=True)

```
### Exact seed/progression run log (JSON lines)
```json
{"key":[4,1,-1],"obstruction":[2]}
{"m":4,"delta":1,"room":0,"seed":[3,1,5,6,5,13,75,5],"root":["1/2","1/2","2"],"slopes":["18/13","22/13","3/13"],"margins":["57/169","5/169","48/169","297/2197"],"allaxis_blocked_eventual":null,"step_TP":[13,13],"s_poly":["75","725","2298","2376"],"h_poly":["5","426/13","594/13"]}
{"key":[4,1,1],"obstruction":[2]}
{"key":[4,2,-1],"root_missing":true}
{"m":4,"delta":2,"room":0,"seed":[11,8,29,31,33,45,9889,219],"root":["1/2","1","3/2"],"slopes":["38/15","8/3","7/10"],"margins":["13/54","29/270","1517/1800","532/675"],"allaxis_blocked_eventual":null,"step_TP":[30,15],"s_poly":["9889","76608","197808","170240"],"h_poly":["219","5582/5","4256/3"]}
{"m":4,"delta":2,"room":1,"seed":[15,11,35,41,45,61,22006,360],"root":["-9/4","-1/12","4"],"slopes":["447/179","493/179","123/179"],"margins":["18907/64082","2439/64082","9673153/11470678","9035211/11470678"],"allaxis_blocked_eventual":true,"step_TP":[179,179],"s_poly":["22006","139706622/179","1648288275/179","36140844"],"h_poly":["360","1532319/179","9035211/179"]}
{"key":[4,3,-1],"obstruction":[2]}
{"m":4,"delta":3,"room":0,"seed":[20,27,64,73,109,81,127312,1571],"root":["1","1","1"],"slopes":["28/9","32/9","4/3"],"margins":["41/81","5/81","221/486","215/243"],"allaxis_blocked_eventual":null,"step_TP":[9,9],"s_poly":["127312","167571","73520","10752"],"h_poly":["1571","12332/9","896/3"]}
{"key":[4,3,1],"obstruction":[2]}
{"m":4,"delta":4,"room":-1,"seed":[16,31,69,73,125,65,124394,1913],"root":["-9/2","-1/30","25/3"],"slopes":["210/47","626/141","250/141"],"margins":["506/2209","1706/6627","377924/934407","449108/311469"],"allaxis_blocked_eventual":true,"step_TP":[141,47],"s_poly":["124394","150906060/47","1296467700/47","78876000"],"h_poly":["1913","1541175/47","6573000/47"]}
{"key":[4,4,0],"root_missing":true}
{"m":4,"delta":4,"room":1,"seed":[7,12,28,38,49,29,10723,369],"root":["-4","25/4","-1/20"],"slopes":["640/141","635/141","327/188"],"margins":["15805/79524","18625/79524","16579945/29901024","23242555/14950512"],"allaxis_blocked_eventual":true,"step_TP":[564,141],"s_poly":["10723","357038720/141","9291591872/47","5103083520"],"h_poly":["369","8255956/141","106314240/47"]}
{"m":5,"delta":1,"room":-1,"seed":[10,5,11,22,26,51,2999,58],"root":["-5/3","36/5","-1/30"],"slopes":["380/321","148/107","781/1605"],"margins":["14060/34347","14944/57245","14578444/55126935","2196172/11025387"],"allaxis_blocked_eventual":true,"step_TP":[1605,107],"s_poly":["2999","138362580/107","19427233350/107","8235645000"],"h_poly":["58","1722990/107","109808600/107"]}
{"m":5,"delta":1,"room":0,"seed":[8,4,11,12,21,41,1386,33],"root":["5/12","9/20","32/15"],"slopes":["635/492","231/164","283/615"],"margins":["668447/1613760","478207/1613760","21148589/66164160","2767457/13232832"],"allaxis_blocked_eventual":null,"step_TP":[2460,82],"s_poly":["1386","2347635/2","662405775/2","31133891250"],"h_poly":["33","1516155/82","207559275/82"]}
{"m":5,"delta":1,"room":1,"seed":[4,1,6,7,6,21,143,6],"root":["-9/10","-4/15","5/3"],"slopes":["69/37","218/111","26/111"],"margins":["545/4107","46/1369","8113/12321","32591/151959"],"allaxis_blocked_eventual":false,"step_TP":[111,37],"s_poly":["143","443172/37","12128436/37","2933190"],"h_poly":["6","14454/37","195546/37"]}
{"m":5,"delta":2,"room":-1,"seed":[19,18,53,56,91,96,88493,921],"root":["-5/2","-1/30","36/5"],"slopes":["1665/586","1681/586","1257/1465"],"margins":["52111/343396","42735/343396","5494096987/5030751400","234544887/201230056"],"allaxis_blocked_eventual":true,"step_TP":[2930,293],"s_poly":["88493","11613372250/293","1731335546050/293","293181108750"],"h_poly":["921","79756165/293","5863622175/293"]}
{"key":[5,2,0],"root_missing":true}
{"m":5,"delta":2,"room":1,"seed":[19,18,42,57,91,96,73901,769],"root":["-9/10","5/2","-4/15"],"slopes":["1287/566","1635/566","1369/1415"],"margins":["223995/320356","27027/320356","2868884253/4533037400","192047427/181321496"],"allaxis_blocked_eventual":true,"step_TP":[2830,283],"s_poly":["73901","9295653930/283","1376688311550/283","240059283750"],"h_poly":["769","64719045/283","4801185675/283"]}
{"key":[5,3,-1],"root_missing":true}
{"key":[5,3,0],"root_missing":true}
{"m":5,"delta":3,"room":1,"seed":[14,21,50,55,106,71,74181,1044],"root":["-16/5","-1/20","5"],"slopes":["1064/279","367/93","404/279"],"margins":["4771/25947","1330/25947","12631099/14478426","19480600/7239213"],"allaxis_blocked_eventual":true,"step_TP":[279,279],"s_poly":["74181","1241845340/279","8270187188/93","591589320"],"h_poly":["1044","11763436/279","39439288/93"]}
{"key":[5,4,-1],"root_missing":true}
{"m":5,"delta":4,"room":0,"seed":[152,310,740,756,1551,761,173538288,228039],"root":["1","1","1"],"slopes":["3695/761","3775/761","1550/761"],"margins":["83050/579121","22170/579121","138453625/881422162","1469930750/440711081"],"allaxis_blocked_eventual":null,"step_TP":[761,761],"s_poly":["173538288","2600194584","12986589475","21620368750"],"h_poly":["228039","1732503145/761","4324073750/761"]}
{"key":[5,4,1],"obstruction":[5]}
{"key":[6,1,-1],"obstruction":[2]}
{"m":6,"delta":1,"room":0,"seed":[15,9,19,20,55,91,10450,114],"root":["1/6","4/3","3/2"],"slopes":["113/91","16/13","107/182"],"margins":["617/2366","643/2366","122363/861224","84271/430612"],"allaxis_blocked_eventual":null,"step_TP":[182,91],"s_poly":["10450","363320","4209256","16250304"],"h_poly":["114","237922/91","193456/13"]}
{"key":[6,1,1],"obstruction":[2]}
{"key":[6,2,-1],"obstruction":[3]}
{"m":6,"delta":2,"room":0,"seed":[19,21,48,58,127,115,117856,1024],"root":["1/2","2","1/2"],"slopes":["57/23","336/115","11/10"],"margins":["1344/2645","171/2645","7627/21160","62599/52900"],"allaxis_blocked_eventual":null,"step_TP":[230,115],"s_poly":["117856","4173748","49265256","193818240"],"h_poly":["1024","2759478/115","140448"]}
{"m":6,"delta":2,"room":1,"seed":[11,12,29,29,73,67,21094,314],"root":["-1/2","-1/2","2"],"slopes":["177/65","177/65","71/65"],"margins":["1062/4225","1062/4225","112907/274625","719227/549250"],"allaxis_blocked_eventual":true,"step_TP":[65,65],"s_poly":["21094","24492706/65","145790121/65","4448718"],"h_poly":["314","246443/65","741453/65"]}
{"key":[7,1,-1],"root_missing":true}
{"key":[7,1,0],"root_missing":true}
{"m":7,"delta":1,"room":1,"seed":[12,6,16,22,43,85,7893,92],"root":["-25/14","-4/35","7/5"],"slopes":["249/163","1548/815","416/815"],"margins":["59598/132845","10209/132845","12558722/21653735","40087008/108268675"],"allaxis_blocked_eventual":false,"step_TP":[815,163],"s_poly":["7893","274056280/163","19413245550/163","2806090560"],"h_poly":["92","2208318/163","80174016/163"]}
{"key":[7,2,-1],"root_missing":true}
{"key":[7,2,0],"root_missing":true}
{"m":7,"delta":2,"room":1,"seed":[83,99,218,248,694,582,12557149,21575],"root":["-16/21","-9/28","7/4"],"slopes":["4594/1739","20859/6956","8307/6956"],"margins":["4331719/12096484","6891/6048242","15879749817/168286285408","87113969445/84143142704"],"allaxis_blocked_eventual":true,"step_TP":[6956,1739],"s_poly":["12557149","5499703129580/1739","461704439752324/1739","7429600504872"],"h_poly":["21575","6310582568/1739","265342875174/1739"]}
{"key":[8,1,-1],"obstruction":[2]}
{"key":[8,1,0],"root_missing":true}
{"key":[8,1,1],"obstruction":[2]}
{"m":9,"delta":1,"room":-1,"seed":[17,12,23,34,109,154,41409,268],"root":["-4/5","-1/30","25/3"],"slopes":["2142/1585","3063/1585","604/951"],"margins":["1574382/2512225","114597/2512225","1969388993/7167377925","330234282/796375325"],"allaxis_blocked_eventual":true,"step_TP":[4755,317],"s_poly":["41409","10591940106/317","2845127518209/317","802469305260"],"h_poly":["268","45092139/317","5944217076/317"]}
{"key":[9,1,0],"root_missing":true}
{"m":9,"delta":1,"room":1,"seed":[19,13,24,24,118,172,34897,202],"root":["-49/18","-4/63","9/7"],"slopes":["481/335","3032/2345","1634/2345"],"margins":["103732/785575","30851/112225","71240726/1842173375","215862758/1842173375"],"allaxis_blocked_eventual":false,"step_TP":[2345,335],"s_poly":["34897","4535393598/335","585434453228/335","75064894632"],"h_poly":["202","18028684/335","1191506264/335"]}
{"key":[10,1,-1],"obstruction":[2]}
{"key":[10,1,0],"root_missing":true}
{"key":[10,1,1],"obstruction":[2]}
{"key":[11,1,-1],"root_missing":true}
{"key":[11,1,0],"root_missing":true}
{"m":11,"delta":1,"room":1,"seed":[14,10,17,19,111,155,18586,119],"root":["-81/22","-4/99","11/9"],"slopes":["35/23","290/207","152/207"],"margins":["1273/9522","2423/9522","13429/985527","131662/985527"],"allaxis_blocked_eventual":false,"step_TP":[207,23],"s_poly":["18586","20653684/23","330724595/23","76368600"],"h_poly":["119","92735/23","771400/23"]}
{"key":[12,1,-1],"obstruction":[2]}
{"key":[12,1,0],"root_missing":true}
{"key":[12,1,1],"obstruction":[2]}
{"key":[13,1,-1],"root_missing":true}
{"key":[13,1,0],"root_missing":true}
{"m":13,"delta":1,"room":1,"seed":[25,18,38,43,235,326,195901,600],"root":["-121/26","-4/143","13/11"],"slopes":["1109/639","4102/2343","5144/7029"],"margins":["346619/1497177","323828/1497177","1469475331/10523657133","4912279082/10523657133"],"allaxis_blocked_eventual":false,"step_TP":[7029,639],"s_poly":["195901","110919100174/639","10899413430889/213","5019442211784"],"h_poly":["600","232611227/639","11700331496/213"]}
{"key":[14,1,-1],"obstruction":[2]}
{"key":[14,1,0],"root_missing":true}
{"key":[14,1,1],"obstruction":[2]}
{"key":[15,1,-1],"root_missing":true}
{"key":[15,1,0],"root_missing":true}
{"m":15,"delta":1,"room":1,"seed":[69,51,125,133,766,1036,6413807,6190],"root":["-169/30","-4/195","15/13"],"slopes":["3919/2057","51878/26741","19886/26741"],"margins":["389085/4231249","3143038/55006237","290121214169/1470921783617","1010755078363/1470921783617"],"allaxis_blocked_eventual":false,"step_TP":[26741,2057],"s_poly":["6413807","1420338429856/187","6165688320149456/2057","394194480561570"],"h_poly":["6190","922746888/187","2021510156726/2057"]}
{"key":[16,1,-1],"obstruction":[2]}
{"m":16,"delta":1,"room":0,"seed":[74,58,113,146,929,1185,7663321,6466],"root":["1/12","9/4","2/3"],"slopes":["1084/711","460/237","557/711"],"margins":["70391/168507","239/168507","3261547/239616954","33356257/119808477"],"allaxis_blocked_eventual":null,"step_TP":[711,237],"s_poly":["7663321","219462846","2094947864","6665819520"],"h_poly":["6466","9726331/79","138871240/237"]}
{"key":[16,1,1],"obstruction":[2]}
{"key":[17,1,-1],"root_missing":true}
{"key":[17,1,0],"root_missing":true}
{"m":17,"delta":1,"room":1,"seed":[71,55,124,134,936,1208,7831393,6482],"root":["-225/34","-4/255","17/15"],"slopes":["4441/2399","68348/35985","28046/35985"],"margins":["4066706/28776005","8042651/86328015","87125217028/1035504539925","320159898496/621302723955"],"allaxis_blocked_eventual":false,"step_TP":[35985,2399],"s_poly":["7831393","29178346250302/2399","15099934351817692/2399","1085394704549820"],"h_poly":["6482","16278258044/2399","4256449821764/2399"]}
{"key":[18,1,-1],"obstruction":[2]}
{"key":[18,1,0],"root_missing":true}
{"key":[18,1,1],"obstruction":[2]}
{"key":[19,1,-1],"root_missing":true}
{"key":[19,1,0],"root_missing":true}
{"m":19,"delta":1,"room":1,"seed":[326,261,577,642,4960,6195,920087269,148520],"root":["-289/38","-4/323","19/17"],"slopes":["22215/12371","4660/2363","168602/210307"],"margins":["5887910/29232673","733095/29232673","183039328672/6147835760611","164051087688/361637397683"],"allaxis_blocked_eventual":false,"step_TP":[210307,12371],"s_poly":["920087269","22143217639186906/12371","161334352121157140/139","250875060143049300"],"h_poly":["148520","2389259617120/12371","8726999691900/139"]}
{"key":[20,1,-1],"obstruction":[2]}
{"m":20,"delta":1,"room":0,"seed":[102,82,199,204,1641,2041,33309018,16319],"root":["1/10","2/5","5/2"],"slopes":["306/157","4072/2041","3277/4082"],"margins":["16288/320437","1530/320437","320131067/5232095336","1533689369/2616047668"],"allaxis_blocked_eventual":null,"step_TP":[4082,2041],"s_poly":["33309018","3991770360","159458594912","2123288369280"],"h_poly":["16319","2659409642/2041","4083246864/157"]}
{"key":[20,1,1],"obstruction":[2]}
{"key":[21,1,-1],"root_missing":true}
{"m":21,"delta":1,"room":0,"seed":[148,120,288,303,2521,3109,109996272,35379],"root":["-289/42","168/17","-1/714"],"slopes":["12385/6218","104643/52853","1799995/2219826"],"margins":["313929/38663524","13165255/657279908","338261950101395/7659996902544042","35609474264247475/61279975220352336"],"allaxis_blocked_eventual":null,"step_TP":[2219826,6218],"s_poly":["109996272","9866933595603/2","147474868990697955/2","367269020844804557325"],"h_poly":["35379","6568365392295/6218","48988798298626725/6218"]}
{"m":21,"delta":1,"room":1,"seed":[484,395,921,930,8296,10165,3556560211,349882],"root":["-361/42","-4/399","21/19"],"slopes":["39043/20309","742148/385871","315206/385871"],"margins":["584441550/7836654139","577719271/7836654139","14884823364668/3023937569270069","1415716369280912/3023937569270069"],"allaxis_blocked_eventual":false,"step_TP":[385871,20309],"s_poly":["3556560211","173390379618661098/20309","138741150485470843484/20309","1822095258344977308"],"h_poly":["349882","11393038287544/20309","4566654782819492/20309"]}
{"key":[22,1,-1],"obstruction":[2]}
{"key":[22,1,0],"root_missing":true}
{"key":[22,1,1],"obstruction":[2]}
{"key":[23,1,-1],"root_missing":true}
{"key":[23,1,0],"root_missing":true}
{"m":23,"delta":1,"room":1,"seed":[1095,905,2165,2185,20816,25186,49257795451,1955760],"root":["-441/46","-4/483","23/21"],"slopes":["100031/50349","2110718/1057329","874226/1057329"],"margins":["703924453/53235457821","197061070/53235457821","89787535379525/56287393382420109","30207066733688323/56287393382420109"],"allaxis_blocked_eventual":false,"step_TP":[1057329,50349],"s_poly":["49257795451","7196671899591093346/50349","6961058303572881874282/50349","44576470408927727382"],"h_poly":["1955760","190661788759114/50349","92290829003991154/50349"]}
{"arith_impossible": 24, "seed_pass": 30, "root_missing": 30}

```

## 4. Remaining obligations
- R=0 and R=−1 for 30 profiles: rational root-seed method did not give a witness; may require elliptic rational point search or non-affine integral constructions. No claim of nonexistence.
- Geometric slope pairs outside exact strict classification: improve actual packing/fiber/owner transfer, not assume capacity gate is necessary for all AOP.
- The 24 congruence-impossible profiles cannot be repaired by a rational root or a better seed within this arithmetic count. Need different receiver/donor widths or more flexible room profiles. Other axes/shapes and general tensor order remain open.
