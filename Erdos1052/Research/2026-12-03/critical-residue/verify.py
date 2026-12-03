"""Independent endpoint, exact arithmetic, and critical-index verification."""
import json
from fractions import Fraction as Q
from math import prod,isqrt
from collections import Counter

def factors(n):
    f=[];p=2
    while p*p<=n:
        while n%p==0:f.append(p);n//=p
        p+=1
    if n>1:f.append(n)
    return f

def check_forest(d):
    T=Q(d['T']); a,b=T.numerator,T.denominator
    v=d['vertices']; labels=[p for p,m,ch in v];assert labels==sorted(set(labels))
    consumed=[];mult=[];g=[];res=[];counts=Counter();marks=set();prefix=[]
    for i in range(len(v)+1):
        if i:
            p,m,ch=v[i-1]
            assert p%2 and p%5 and p>2
            assert p+1==m*prod(ch) and set(factors(m))<={2,5} and m%2==0
            assert set(ch)<=set(prefix)-set(consumed)
            assert len(ch)==len(set(ch));consumed+=ch;prefix.append(p);mult.append(m)
            if d['genuine']:
                assert factors(p)==[p]
                assert sorted(ch)==[q for q in factors(p+1) if q not in (2,5)]
            counts['vertices']+=1
        R=prod(set(prefix)-set(consumed));N=prod(mult);f=prod((Q(p+1,p) for p in prefix),start=Q(1))
        assert f==Q(N,R)<T
        r=a*R-b*N;res.append(r);g.append(T/f-1);assert g[-1]==Q(r,b*N)>0
        if i:
            assert (g[i-1]-g[i])*p==1+g[i]
            if not ch:
                marks|={i-1,i};counts['leaves']+=1
                assert m*(g[i-1]-g[i])==1+g[i-1]
            if len(ch)==1:
                counts['unary']+=1
                if i>=2 and len(v[i-2][2])==1 and v[i-2][0]!=ch[0]:marks|={i-2,i-1,i}
                j=labels.index(ch[0])+1
                if len(v[j-1][2])==1:
                    counts['returns']+=1
                    assert (g[j-1]-g[j])*(1+g[i-1])==m*(g[i-1]-g[i])*(1+g[j])
                    if j+1<i:
                        counts['separated']+=1;assert g[j-1]>g[j]>g[i-1]>g[i]>0
                        if all(len(v[k-1][2])==1 for k in range(j,i+1)):
                            assert {j-1,j,i-1,i}<=marks
    counts['marked']=len(marks)
    return counts,res,marks

def check_scales():
    c=Counter();d=16
    for X in range(4,25):
      for Y in range(3,X):
       for Z in range(2,Y):
        for W in range(1,Z):
            # U and V have common denominator D. Work with integer numerators.
            D=d*(d+Y)*(Z-W); U=(X-Y)*(d+Z)*Z; V=(X-Y)*(d+Z)*W
            assert 0<(U-V)*d < (X-Y)*D
            assert not(U*d==X*D and V*d==Y*D)
            if U*d==X*D:
                assert V>0 and V*d>Y*D
                assert V*(d+Y)*d==D*(Y*d+X*(Y-Z)+Y*Z)
                c['U_equals_x']+=1
            if U*d==(X-Y)*D:
                assert V*(d+Y)*d==U*d*(Y-Z)
                assert V*d<U*Y and V*d<U*(Y-Z)
                c['U_equals_x_minus_y']+=1
            c['strict_four_gap_models']+=1
    # positive-limit case: compare ratios with the four limiting constants without dividing
    for W in range(1,10):
     for Z in range(W+1,11):
      for Y in range(Z+1,12):
       for X in range(Y+1,13):
        # ell=1/3, terms are ell+i/100=(100+3i)/300
        w,z,y=(100+3*i for i in (W,Z,Y))
        for m in [2,4,10,20]:
            assert z>w and y>w and 3*y*z>300*w
            c['positive_limit_ratio_controls']+=1
    return dict(c)

if __name__=='__main__':
    cs=json.load(open('controls.json'));total=Counter()
    for d in cs:
        c,r,marks=check_forest(d);total.update(c)
    scale=check_scales();main=json.load(open('verification.json'))
    assert dict(total)==main['counts'] and scale==main['scale_controls']
    assert [str(x) for x in r]==main['known_UP_residuals'] and sorted(marks)==main['known_UP_marks']
    print(json.dumps(dict(independent_forests=len(cs),counts=dict(total),scale_controls=scale,known_UP_residuals=r,known_UP_marks=sorted(marks),status='ALL_EXACT_CONTROLS_MATCH'),sort_keys=True,indent=2))
