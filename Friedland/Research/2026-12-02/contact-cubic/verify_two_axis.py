import numpy as np
from verify import rank,tp,expected,chart_jac,null,local_data,random_points,fourier_points,check_case
from pathlib import Path
import json

def ceildiv(x,y):return -(-x//y)

def cond(a,b,c,r):return r+(b-1)*ceildiv(r,a)<=b*c

def arithmetic():
    count=0;shortmiss=0;advantage=0;middle_square_boundary=0
    # Exhaustive finite arithmetic check, not exhaustive secant ranks.
    for a in range(3,21):
      for b in range(a,41):
       for c in range(b,(a-1)*(b-1)+1):
        r=expected(a,b,c);count+=1
        assert cond(a,b,c,r),(a,b,c,r,'long')
        # use first axis if a<b or c<=...; otherwise group by longest
        if a<b:assert cond(a,c,b,r),(a,b,c,r,'middle unequal')
        else:
          assert cond(c,a,b,r),(a,b,c,r,'middle square')
          middle_square_boundary+=int(c>(a-1)*(a-2))
        shortmiss+=int(not(cond(b,c,a,r) or cond(c,b,a,r)))
        advantage+=int((cond(a,b,c,r) or cond(b,a,c,r)) and ceildiv(r,a)+ceildiv(r,b)>c)
    print('ARITHMETIC',dict(formats=count,longest_and_middle_pass=count,shortest_sufficient_condition_not_met=shortmiss,longest_beyond_ceil_sum=advantage,middle_square_boundary=middle_square_boundary),flush=True)

def two_axis(a,b,c,r,p,seed):
    rng=np.random.default_rng(seed)
    E=np.eye(a,dtype=np.int64);F=np.eye(b,dtype=np.int64)
    groups=[i%a for i in range(r)]
    sizes=[groups.count(i) for i in range(a)]
    assert r<=b*c and max(sizes)<=c
    y=np.column_stack((np.ones(r,dtype=np.int64),rng.integers(0,p,size=(r,b-1),dtype=np.int64)))
    z=np.column_stack((np.ones(r,dtype=np.int64),rng.integers(0,p,size=(r,c-1),dtype=np.int64)))
    cols=[]
    for i,k in enumerate(groups):
        cols.extend(tp(x,y[i],z[i]) for x in E)
        cols.extend(tp(E[k],v,z[i]) for v in F[1:])
    J=np.array(cols,dtype=np.int64).T%p
    bound=r*(a+b-1)-sum(max(0,r+(b-1)*m-b*c) for m in sizes)
    actual=rank(J,p)
    return actual,bound,r*(a+b-1)

def verify_cases():
    samples=[(3,3,3),(3,6,6),(4,4,6),(4,4,9),(5,8,9),(6,7,10)]
    total=0;passfull=0;defic=0
    for a,b,c in samples:
        r=expected(a,b,c)
        for idx,(x,y,z) in enumerate([(a,b,c),(a,c,b),(b,c,a)]):
            # Choose better of both groupings. Also test the worse grouping when it fails,
            # to check exact specialized formula, not generic deficiency.
            for X,Y in [(x,y),(y,x)]:
                for p in [101,103]:
                    for attempt in range(3):
                        actual,bound,full=two_axis(X,Y,z,r,p,seed=20261202+1000*idx+p+attempt)
                        if actual==bound:break
                    assert actual==bound,(X,Y,z,r,p,actual,bound)
                    total+=1;passfull+=int(actual==full);defic+=int(actual<full)
                    print('TWO_AXIS',dict(grouped=X,other=Y,fixed=z,r=r,p=p,rank=actual,formula=bound,full=full,attempt=attempt+1),flush=True)
    print('TWO_AXIS_SUMMARY',dict(cases=total,full=passfull,specialized_deficit=defic),flush=True)

def replay():
    for path in sorted(Path(__file__).parent.glob('certificate_*.json')):
        data=json.loads(path.read_text());sh=tuple(data['shape']);r=data['r'];p=data['p'];P=[tuple(np.array(x,dtype=np.int64) for x in t) for t in data['points']]
        v=check_case(sh,r,p,P,'replay_contact_certificate');assert v['defect']==1 and v['cubic_nonzero']
if __name__=='__main__':
    arithmetic(); verify_cases();replay()

# Additional isolated-point support certificate: selected points have full
# tangents; every remaining point has only first/second-axis variations.
def isolated_test(a,b,c,r,k,p):
    A=a-k;B=b-k;R=r-k
    assert A>0 and B>0 and R<=min(A,B)*(c-1)
    assert cond(A,B,c,R) or cond(B,A,c,R)
    rng=np.random.default_rng(20261203+p+k)
    X=np.eye(a,dtype=np.int64);Y=np.eye(b,dtype=np.int64);Z=np.eye(c,dtype=np.int64)
    # Use the guaranteed first grouping if possible, otherwise the exchanged one.
    assert cond(A,B,c,R)
    points=[]
    for i in range(k):points.append((X[i],Y[i],np.r_[1,rng.integers(0,p,c-1,dtype=np.int64)]))
    for j in range(R):
        x=X[k+j%A];y=np.r_[np.zeros(k,dtype=np.int64),1,rng.integers(0,p,B-1,dtype=np.int64)]
        z=np.r_[1,rng.integers(0,p,c-1,dtype=np.int64)];points.append((x,y,z))
    cols=[]
    for i,(x,y,z) in enumerate(points):
        cols.extend(tp(u,y,z) for u in X)
        pivot=int(np.flatnonzero(y)[0]);cols.extend(tp(x,Y[j],z) for j in range(b) if j!=pivot)
        if i<k:cols.extend(tp(x,y,w) for w in Z[1:])
    J=np.array(cols,dtype=np.int64).T%p
    full=r*(a+b-1)+k*(c-1);actual=rank(J,p)
    assert actual==full,(a,b,c,r,k,p,actual,full)
    print('ISOLATED',dict(shape=(a,b,c),r=r,k=k,p=p,rank=actual,full=full),flush=True)

def isolated_scan():
    total=0
    for a in range(3,21):
      for b in range(a,41):
       for c in range(b,(a-1)*(b-1)+1):
        r=expected(a,b,c);R=r-1;A=a-1;B=b-1
        assert R<=min(A,B)*(c-1) and cond(A,B,c,R),(a,b,c,r)
        total+=1
    print('ISOLATED_ARITHMETIC',dict(formats=total,k1_pass=total),flush=True)
    for sh,k in [((3,3,3),1),((4,4,6),1),((5,8,9),1),((6,7,10),2),((6,6,18),2),((4,4,9),2)]:
        r=expected(*sh)
        for p in [101,103]:isolated_test(*sh,r,k,p)
