"""Exact controls for the binary representative cap. Standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod
import json, random


def factor(n):
    f=Counter(); d=2
    while d*d<=n:
        while n%d==0: f[d]+=1; n//=d
        d=3 if d==2 else d+2
    if n>1:f[n]+=1
    return f


def closure(roots):
    """Construct a complete unique-supplier ordinary-prime forest or reject."""
    pending=list(roots); ns={}
    while pending:
        p=pending.pop()
        if p in ns or p in (2,5) or factor(p)!=Counter({p:1}):return None
        c=factor(p+1); h=c.pop(2,0); t=c.pop(5,0)
        if h<1 or any(v!=1 for v in c.values()):return None
        cs=tuple(sorted(c));assert all(q<p for q in cs)
        assert p+1==2**h*5**t*prod(cs)
        ns[p]=(h,t,cs);pending.extend(cs)
    return ns


def markers(ns,h1,h3):
    assert h1%4==1 and h3%4==3
    parents={q:p for p,(_,_,cs) in ns.items() for q in cs}
    assert len(parents)==sum(len(cs) for _,_,cs in ns.values())
    roots=set(ns)-set(parents)
    leaves={p for p,(_,_,cs) in ns.items() if not cs}
    branches={p for p,(_,_,cs) in ns.items() if len(cs)>=2}
    mixed={p for p,(_,t,_) in ns.items() if t>0}
    bad={p for p,(h,t,cs) in ns.items() if not t and len(cs)<=1 and h%2 and h not in (h1,h3)}
    exceptional={p for p in ns if p==3 or p%3==2}
    assert len(exceptional)<=2
    E=exceptional|{parents[p] for p in exceptional if p in parents}
    X=sum(t for _,t,_ in ns.values());B=len(bad);L=len(leaves)
    assert len(E)<=4 and len(branches)<=L
    assert L<=X+B+3
    A=leaves|branches|mixed|bad|E
    assert len(A)<=2*L+X+B+4
    good=set(ns)-A
    for p in good:
        h,t,cs=ns[p];assert t==0 and len(cs)==1 and h in (h1,h3)
        assert p%3==cs[0]%3==1 and p%5 in (1,2,3)
    bottoms={p for p in good if ns[p][2][0] not in good}
    assert len(bottoms)<=len(A)
    marked=set(A)
    paths=[]; seen=set()
    for p in sorted(bottoms):
        seq=[]
        while p in good:
            assert p not in seen;seen.add(p);seq.append(p)
            if p not in parents:break
            p=parents[p]
        hs=[ns[p][0] for p in seq]
        changes=[i for i in range(1,len(seq)) if hs[i]!=hs[i-1]]
        assert len(changes)<=4
        marked.add(seq[0]);marked.update(seq[i] for i in changes);paths.append(seq)
    assert seen==good and len(marked)<=6*len(A)
    # Independent definition of marks, rather than path traversal.
    mark2=A|{p for p in good if (q:=ns[p][2][0]) not in good or ns[p][0]!=ns[q][0]}
    assert mark2==marked
    for p in set(ns)-marked:
        q=ns[p][2][0];assert q in good and ns[p][0]==ns[q][0]
    return roots,leaves,marked,X,B,paths


def product_checks(ns,marked,L):
    ps=sorted(ns); parents={q:p for p,(_,_,cs) in ns.items() for q in cs}
    f=prod((F(p+1,p) for p in ps),start=F(1))
    # These are forest controls, not necessarily solutions of exact balance.
    # For the abundance-tail inequality use F_full<=2 only.
    prefixes=[];a=0;b=0;g=F(1);counts=Counter()
    for p in ps:
        a+=ns[p][0];b+=ns[p][1];g*=F(p+1,p)
        pre={q for q in ps if q<=p};R=prod(q for q in pre if parents.get(q) not in pre)
        assert g==F(2**a*5**b,R)
        counts['prefix_cancellation']+=1
        if f<=2:
            assert f-g<=F(4*L,p);counts['tail_bounds']+=1
        prefixes.append((p,g,R))
    # Independently check constant-multiplier extensions in every interval
    # containing only noncritical vertices.  Avoid constructing giant caps.
    for i,H in enumerate([2]+ps):
        if i>=len(ps):break
        for p in ps[i:]:
            if p in marked:break
            q=p;j=0;M=2**ns[p][0]
            while q>H:
                assert q not in marked and len(ns[q][2])==1 and 2**ns[q][0]==M
                child=ns[q][2][0];assert q==M*child-1
                q=child;j+=1
            assert q<=H and M<=q+1 and j<q and p<=q*M**j
            counts['critical_free_extensions']+=1
    return counts


def residue_checks():
    cnt=Counter()
    for h1,h3 in product((1,5,9,13),(3,7,11,15)):
        for x,h in product((1,2,3),(h1,h3)):
            y=(pow(2,h,5)*x-1)%5
            if y in (1,2,3):
                assert (x,y,h) in ((1,1,h1),(1,2,h3),(2,3,h1),(3,3,h3))
            cnt['transitions']+=1
        # Finite words with both endpoints good, direct enumeration.
        stack=[(r,(),0) for r in (1,2,3)]
        while stack:
            x,w,d=stack.pop()
            assert sum(a!=b for a,b in zip(w,w[1:]))<=3
            cnt['legal_words']+=1
            if d==12:continue
            for h in (h1,h3):
                y=(pow(2,h,5)*x-1)%5
                if y in (1,2,3):stack.append((y,w+(h,),d+1))
    return cnt


def exact_balance_controls():
    out=[]
    for a,e in ((2,1),(6,1),(18,4)):
        s=factor(2**a+1);w=s.pop(5,0);assert all(v==1 for v in s.values())
        ns=closure(s);sf=factor(5**e+1);assert sf.pop(2)==1 and all(v==1 for v in sf.values())
        nf=closure(sf);assert not set(ns)&set(nf)
        P=set(ns)|set(nf)
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in P)==2**(a+1)*5**e*prod(P)
        X=w+sum(t for _,t,_ in ns.values());Y=sum(h for h,_,_ in nf.values())
        T=F(5**X,2**Y);full=prod((F(p+1,p) for p in ns),start=F(1))
        assert 1<T<2 and T==(1+F(1,2**a))*full and 2**Y<5**X<2**(Y+1)
        roots,leaves,crit,_,B,_=markers(ns,1,3)
        for U in sorted({2,3,5,7,11,13,19,37,109,2**a}):
            S={p for p in ns if p<=U};children={q for p in S for q in ns[p][2]}
            R=prod(S-children);fs=prod((F(p+1,p) for p in S),start=F(1))
            assert T-fs>=F(1,2**Y*R)
            if U<=2**a:assert T-fs<=F(4*len(leaves)+2,U)
        out.append(dict(a=a,e=e,X=X,Y=Y,L=len(leaves),B=B,marked=len(crit)))
    return out


def main():
    r=random.Random(105220261202);pr=[];ns0={};cnt=Counter()
    for p in range(3,30000,2):
        if p==5 or factor(p)!=Counter({p:1}):continue
        c=closure([p]);cnt['single_root_attempts']+=1
        if c is not None:pr.append(p);ns0[p]=c
    cnt['valid_single_root_forests']=len(pr)
    for i in range(3000):
        ns={}
        for p in r.sample(pr,r.randrange(1,9)):
            if not set(ns)&set(ns0[p]):ns.update(ns0[p])
        h1=r.choice((1,5,9,13,17,101));h3=r.choice((3,7,11,15,19,103))
        roots,leaves,marked,X,B,paths=markers(ns,h1,h3)
        cnt['forests']+=1;cnt['vertices']+=len(ns);cnt['good_segments']+=len(paths)
        cnt.update(product_checks(ns,marked,len(leaves)))
    cnt.update(residue_checks())
    print(json.dumps(dict(status='BINARY_REPRESENTATIVE_CAP_EXACT_CONTROLS_ACCEPTED',counts=cnt,actual_balance_controls=exact_balance_controls()),indent=2,sort_keys=True))

if __name__=='__main__':main()
