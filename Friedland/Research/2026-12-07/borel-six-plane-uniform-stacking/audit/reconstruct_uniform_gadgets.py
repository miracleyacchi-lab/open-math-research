"""Independent exact reconstruction from literal nodes and factors only.
No producer H/Q/L/B/family coefficient is used as an acceptance input.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations, permutations
from math import gcd, lcm
from functools import reduce
import json, sys, hashlib

BASE=Path(__file__).resolve().parent

def determinant3(m):
    ans=0
    for p in permutations(range(3)):
        inv=sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
        v=(-1)**inv
        for i in range(3):v*=m[i][p[i]]
        ans+=v
    return ans

def right_pivot_rref(rows):
    m=[[F(v) for v in r] for r in rows]
    nr=len(m);nc=len(m[0]);rank=0;piv=[]
    for c in range(nc-1,-1,-1):
        cand=[i for i in range(rank,nr) if m[i][c]]
        if not cand:continue
        j=max(cand,key=lambda i:abs(m[i][c]))
        m[rank],m[j]=m[j],m[rank]
        v=m[rank][c];m[rank]=[z/v for z in m[rank]]
        for i in range(nr):
            if i==rank or not m[i][c]:continue
            v=m[i][c];m[i]=[m[i][j]-v*m[rank][j] for j in range(nc)]
        piv.append(c);rank+=1
        if rank==nr:break
    return m,piv

def kernel(rows):
    red,piv=right_pivot_rref(rows);nc=len(rows[0]);free=[j for j in range(nc) if j not in piv]
    vecs=[]
    for f in free:
        v=[F(0)]*nc;v[f]=F(1)
        for i,p in enumerate(piv):v[p]=-red[i][f]
        d=reduce(lcm,[x.denominator for x in v],1);ints=[int(x*d) for x in v]
        g=abs(reduce(gcd,ints));ints=[x//g for x in ints]
        if next(x for x in ints if x)<0:ints=[-x for x in ints]
        vecs.append(ints)
    return vecs,piv

def determinant(rows):
    m=[[F(x) for x in r] for r in rows];n=len(m);ans=F(1)
    for j in range(n):
        piv=next((i for i in range(j,n) if m[i][j]),None)
        if piv is None:return F(0)
        if piv!=j:m[j],m[piv]=m[piv],m[j];ans=-ans
        p=m[j][j];ans*=p
        for i in range(j+1,n):
            if not m[i][j]:continue
            q=m[i][j]/p
            for c in range(j+1,n):m[i][c]-=q*m[j][c]
            m[i][j]=0
    return ans

def mm(A,B):
    return [[sum(A[i][j]*B[j][k] for j in range(len(B))) for k in range(len(B[0]))] for i in range(len(A))]

def transpose(A):return [list(x) for x in zip(*A)]

def serialize(v):
    if isinstance(v,F):return str(v)
    if isinstance(v,dict):return {str(k):serialize(x) for k,x in v.items()}
    if isinstance(v,list):return [serialize(x) for x in v]
    return v

def audit(path):
    raw=path.read_bytes();data=json.loads(raw)
    kind=data['kind'];t=list(map(int,data['nodes']));X=data['X'];A=data['A']
    a=len(t);k=len(X[0]);nu=data['nu']
    assert a==data['a0'] and k==data['k0'] and 4*k-a*nu==3
    assert len(set(t))==a and all(x>0 for x in t)
    assert all(v==0 for row in mm(transpose(X),A) for v in row)
    assert len(right_pivot_rref(transpose(A))[1])==3
    assert len(right_pivot_rref(transpose(X))[1])==k
    if nu==1: Y=[[1,0] for _ in range(k)];Z=[[1,0] for _ in range(k)]
    else:
        Y=data['Y'];Z=data['Z']
    H0=[];E=[]
    for j in range(k):
        if nu==1:
            H0.extend([[F(X[i][j]) for i in range(a)],
                       [F(X[i][j]*t[i]) for i in range(a)],
                       [F(X[i][j],t[i]**3) for i in range(a)],
                       [F(X[i][j],t[i]) for i in range(a)]])
        else:
            H0.extend([[F(X[i][j]*Z[j][0]) for i in range(a)]+[F(X[i][j]*Z[j][1]) for i in range(a)]+[F(0)]*a,
                       [F(X[i][j]*Z[j][0]*t[i]) for i in range(a)]+[F(X[i][j]*Z[j][1]*t[i]) for i in range(a)]+[F(0)]*a,
                       [F(X[i][j]*Y[j][0],t[i]**3) for i in range(a)]+[F(0)]*a+[F(X[i][j]*Y[j][1]) for i in range(a)],
                       [F(X[i][j]*Y[j][0],t[i]) for i in range(a)]+[F(0)]*a+[F(X[i][j]*Y[j][1]*t[i]**2) for i in range(a)]])
        E.extend([[0]*a,[0]*a,[X[i][j]*Y[j][0] for i in range(a)],[X[i][j]*Y[j][0]*t[i]**2 for i in range(a)]])
    # Explicit nonzero column scaling v_i=t_i^3*v_i': actual H0, integer H.
    scale=t and [x**3 for x in t]+[1]*(a*(nu-1))
    H=[[int(H0[i][j]*scale[j]) for j in range(a*nu)] for i in range(4*k)]
    assert all(F(H[i][j])==H0[i][j]*scale[j] for i in range(4*k) for j in range(a*nu))
    L,piv=kernel(transpose(H0))
    assert len(piv)==a*nu and len(L)==3
    assert all(v==0 for row in mm(L,H0) for v in row)
    assert all(v==0 for row in mm(L,H) for v in row)
    minor=determinant([H[j] for j in piv]);assert minor
    B=mm(L,E)
    alpha=[[A[i][j] for i in range(a)] for j in range(3)]
    a0,a1,a2=alpha
    ta0=[t[i]*a0[i] for i in range(a)];t2a0=[t[i]**2*a0[i] for i in range(a)]
    families={'AA':transpose([a0,a1,a2]),'BB':transpose([a0,ta0,t2a0]),
              'CC':transpose([a0,[2*x for x in t2a0],ta0]),'AB':transpose([a0,a1,ta0]),
              'AC':transpose([a0,a1,[2*x for x in t2a0]]),'BC':transpose([a0,ta0,[2*x for x in t2a0]])}
    outcomes={};coefficient_tables={};s0=(a-1)//2
    for name,D in families.items():
        co={}
        for ids in combinations(range(a),3):
            cb=determinant3([[B[r][i] for i in ids] for r in range(3)])
            cd=determinant3([D[i] for i in ids])
            value=cb*cd
            if value:
                p=t[ids[0]]*t[ids[1]]*t[ids[2]]
                co[p]=co.get(p,0)+value
        co={p:v for p,v in co.items() if v}
        top=max(co)
        for cutoff in range(s0,2001):
            lead=abs(co[top])*top**cutoff
            rest=sum(abs(v)*p**cutoff for p,v in co.items() if p!=top)
            if lead>rest:break
        else:raise AssertionError((kind,name,'No dominance certificate'))
        finite_prefix={str(s):sum(v*p**s for p,v in co.items()) for s in range(s0,cutoff)}
        assert all(finite_prefix.values()),(kind,name,'Zero in exact prefix')
        # Independent direct determinant checks of the expansion, not used as uniform proof.
        direct_values={}
        for s in sorted(set((s0,s0+1,cutoff))|set(range(s0,cutoff))):
            BD=mm(B,[[t[i]**s*v for v in D[i]] for i in range(a)])
            d=determinant3(BD);c=sum(v*p**s for p,v in co.items())
            assert d==c and d!=0
            direct_values[str(s)]=d
        outcomes[name]={'coefficient_groups':len(co),'largest_base':top,'dominance_cutoff':cutoff,'finite_prefix':finite_prefix,'strict_margin_at_cutoff':lead-rest,
                        'dominant_at_cutoff':lead,'other_absolute_terms_at_cutoff':rest,'direct_values':direct_values}
        coefficient_tables[name]=co
    # Scalar formula: independent convolution count; s cancels once s>=6.
    scalar=[]
    for j,l,expected in ((1,4,1),(2,4,1),(3,4,1),(1,6,2),(1,5,1)):
        high=[min(l,j+l-1-r) for r in range(1,j+l-1)]
        c=-1+sum((-1)**(r-1)*high[r-1] for r in range(1,j+l-1))
        assert c==expected
        scalar.append({'p_offset':j,'z_power':l,'coefficient':c,'maximum_extra_degree':j+l-2})
    output={'status':'pass','input':str(path),'input_sha256':hashlib.sha256(raw).hexdigest(),
            'kind':kind,'dimensions':{'a0':a,'k0':k,'nu':nu,'homogeneous_rows':4*k,'homogeneous_columns':a*nu},
            'reconstruction':'Actual rational head rows from literal X, nodes, Y, Z; independent right-pivot Fraction elimination; no saved H,Q,L,B or coefficient data used.',
            'v_column_scaling':[x**3 for x in t], 'maximal_minor_rows_zero_based':piv,
            'integer_maximal_minor':minor,'alpha_kernel':'X^T A=0; rank(A)=3','X_rank':k,
            'scalar_identity_convolution':scalar,'dominance_start_exponent':s0,'families':outcomes,
            'uniform_conclusion':f'All six determinant families are nonzero for every integer s>={s0}, by exact finite prefixes and strict permanent dominance of their largest positive exponential base.'}
    outpath=BASE/(kind+'_independent_reconstruction.json')
    outpath.write_text(json.dumps(serialize(output),indent=2)+'\n')
    (BASE/(kind+'_independent_coefficients.json')).write_text(json.dumps(serialize(coefficient_tables),indent=2)+'\n')
    summary={k:v for k,v in output.items() if k not in ('families','v_column_scaling','maximal_minor_rows_zero_based','scalar_identity_convolution')}
    summary['families']={n:{'groups':v['coefficient_groups'],'largest_base':v['largest_base'],'cutoff':v['dominance_cutoff'],'prefix_count':len(v['finite_prefix']),'margin_positive':v['strict_margin_at_cutoff']>0} for n,v in outcomes.items()}
    print(json.dumps(serialize(summary),indent=2),flush=True)

if __name__=='__main__':
    for name in sys.argv[1:]:audit(Path(name))
