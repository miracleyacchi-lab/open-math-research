from fractions import Fraction as F
from math import gcd, prod
from itertools import combinations
import json
from sympy import factorint


def val(n,p):
    v=0
    while n%p==0:
        n//=p; v+=1
    return v


def forest(beta,n):
    gamma=7-beta; source=beta**n+1
    fs=factorint(source); c=int(fs.pop(gamma,0))
    if beta in fs or any(e!=1 for e in fs.values()): return None
    roots=set(map(int,fs)); seen=set(); children={}
    def walk(p):
        if p in seen: return False
        seen.add(p); f=factorint(p+1); f.pop(2,None); f.pop(5,None)
        if any(e!=1 for e in f.values()): return False
        ch=set(map(int,f)); children[p]=ch
        return all(walk(q) for q in sorted(ch))
    if not all(walk(p) for p in sorted(roots)): return None
    return dict(beta=beta,n=n,c=c,roots=roots,seen=seen,children=children)


def abundance(s): return prod((F(p+1,p) for p in s),start=F(1))

def H(s,b): return sum(val(p+1,b) for p in s)

def closure(f,S):
    r=set(S); todo=list(S)
    while todo:
        for q in f['children'][todo.pop()]:
            if q not in r:r.add(q);todo.append(q)
    return r


def params(f,I):
    b=f['beta']; g=7-b; n=f['n']; S=f['seen']; U=S-I
    assert closure(f,I)==I
    R=prod(I-set().union(*(f['children'][p] for p in I)))
    assert abundance(I)==F(b**H(I,b)*g**H(I,g),R)
    h=H(U,b); d=n-h
    if d<0:return None
    M=g**(f['c']+H(U,g))*R; delta=M-b**d
    assert gcd(M,b)==1 and delta>=1
    assert abundance(U)==F(b**h*M,b**n+1)
    return d,M,delta,h,U


def check_gap(f,I,g):
    p=params(f,I)
    if p is None:return None
    d,M,delta,h,U=p; b=f['beta']; n=f['n']
    assert M%(b**g+1)==0
    E=(F(delta)-F(1,b**h))/b**g
    assert E==F(b**d,b**g)*(1+F(1,b**n))*(abundance(U)-1)
    if delta==1:
        assert d>=g and d%g==0 and d//g%2==1 and E<=F(1,b**g)
        if d<3*g:
            assert d==g
            gf=forest(b,g); assert gf is not None and I==gf['seen']
    else:
        assert delta>=(b-1)*b**(g-1)+1 and E>=F(b-1,b)
    return p,E


def check_slack(f,I,t,L):
    b=f['beta']; n=f['n']; assert b==2
    x=params(f,I)
    if x is None:return False
    d,M,delta,h,U=x; roots=f['roots'] & U; r=len(roots)
    if r<2 or abundance(U)-1>=F(1,2**t) or M>2**(t+L): return False
    s=n-r*t; assert s>=1
    C=5**f['c']*prod(f['roots']&I)
    bs=[]; hs=[]; ds=[]; As=[]
    for p in sorted(roots):
        T=closure(f,{p}); J=T&I
        B=T-U.intersection(T) # == J
        assert B==J
        bs_i=5**H(T-I,5)*prod(J-set().union(*(f['children'][q] for q in J)))
        hh=H(T-I,2); mm=2**hh*bs_i; dd=mm-p
        assert abundance(T-I)==F(mm,p)
        bs.append(bs_i);hs.append(hh);ds.append(dd);As.append(F(mm,2**t))
    assert C*prod(bs)==M and C*prod(ds)<=2**s
    assert not all(hh>s for hh in hs)
    assert t<s+1+min(r*(s+max(1,L)),F(r*(2*s+L+1),r-1))
    return True


def main():
    c={k:0 for k in ('local_source_attempts','admitted_local_sources','closed_cores','gap_pairs','gap_sides','exact_sides','nonexact_sides','changed_charge_pairs','changed_charge_gap','small_height_exact','virtual_slack_checks','known_exact_balances','known_reconstruction','incomparable_pairs')}
    local={}
    for b,cap in [(2,46),(5,27)]:
        fs=[]
        for n in range(1,cap+1):
            c['local_source_attempts']+=1
            f=forest(b,n)
            if f is None:continue
            fs.append(f);c['admitted_local_sources']+=1
            S=sorted(f['seen']); subsets={frozenset(),frozenset(S)}
            # Exact complete root-component unions, individual descendant trees,
            # and all downsets in small forests.
            for p in S:subsets.add(frozenset(closure(f,{p})))
            for mask in range(1<<min(len(S),10)):
                if len(S)>10 and mask>=128:break
                subsets.add(frozenset(closure(f,{p for i,p in enumerate(S[:10]) if mask>>i&1})))
            for I in sorted(subsets,key=lambda x:(len(x),sorted(x))):
                x=params(f,set(I));c['closed_cores']+=1
                if b==2 and x:
                    d,M,Dlt,h,U=x
                    for t in range(1, min(15,n)+1):
                        L=max(0,(M-1).bit_length()-t)
                        if check_slack(f,set(I),t,L):c['virtual_slack_checks']+=1
        local[b]=fs
    for b,fs in local.items():
        for f,j in combinations(fs,2):
            g=gcd(f['n'],j['n'])
            if f['n']//g%2==0 or j['n']//g%2==0:continue
            I=f['seen']&j['seen']; x=check_gap(f,I,g);y=check_gap(j,I,g)
            if x is None or y is None:continue
            c['gap_pairs']+=1
            if f['seen']-I and j['seen']-I:c['incomparable_pairs']+=1
            for p,E in (x,y):
                c['gap_sides']+=1;c['exact_sides' if p[2]==1 else 'nonexact_sides']+=1
                if p[2]==1 and p[0]<3*g:c['small_height_exact']+=1
            Kf=f['c']+H(f['seen'],7-b);Kj=j['c']+H(j['seen'],7-b)
            if Kf!=Kj:
                c['changed_charge_pairs']+=1
                assert max(x[1],y[1])>=F(b-1,b)
                c['changed_charge_gap']+=1
            if x[0][2]==y[0][2]==1:assert Kf==Kj and x[0][0]==y[0][0]
    # Three actual balances with squarefree ordinary part (not H2: e<41).
    known=[]
    for a,e in [(2,1),(6,1),(18,4)]:
        f=forest(2,a);j=forest(5,e);assert f and j
        assert not(f['seen']&j['seen'])
        assert (1+F(1,2**a))*(1+F(1,5**e))*abundance(f['seen']|j['seen'])==2
        c['known_exact_balances']+=1;known.append((f,j))
    f,j=known[1];I=known[0][0]['seen']&f['seen'];x=check_gap(f,I,2)
    assert x and x[0][2]==1 and x[0][0]==2
    assert (1+F(1,2**x[0][0]))*(1+F(1,5**j['n']))*abundance(I|j['seen'])==2
    c['known_reconstruction']+=1
    print(json.dumps(c,sort_keys=True,indent=2))

if __name__=='__main__':main()
