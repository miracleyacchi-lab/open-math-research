from fractions import Fraction as F
from functools import lru_cache
from math import gcd,lcm,prod
@lru_cache(None)
def fac(n):
    out={};p=2
    while p*p<=n:
        while n%p==0:out[p]=out.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:out[n]=out.get(n,0)+1
    return out

def closure(Q):
    f=fac(Q)
    if any(v!=1 for p,v in f.items() if p not in (2,5)):return None
    roots=[p for p in f if p not in (2,5)]
    seen=set(roots);todo=roots[:];rows={}
    while todo:
        p=todo.pop();f=fac(p+1);C=tuple(s for s in f if s not in (2,5))
        if any(f[s]!=1 or s in seen for s in C):return None
        seen.update(C);todo.extend(C);rows[p]=(f[2],f.get(5,0),C)
    if prod(F(p+1,p) for p in rows)>=2:return None
    return roots,rows

def verify(beta,Q,M,m,data):
    roots,rows=data
    assert all(p%(2*M)==1 and pow(beta,M,p)==p-1 for p in roots)
    assert not m or all(pow(beta,m,p)!=p-1 for p in roots)
    clean=all(p%3==1 for p in rows)
    G=set();todo=roots[:]
    while todo:
        p=todo.pop();assert p not in G;G.add(p)
        todo.extend(s for s in rows[p][2] if s%(2*M)==1)
    A=5**fac(Q).get(5,0);bs=[];marked=[];J=0
    for p in sorted(G):
        h,w,C=rows[p];U=prod(s for s in C if s not in G)
        v=2**(h-1)*5**w*U
        assert (p+1)==2*v*prod(s for s in C if s in G)
        assert (v-1)%M==0
        if clean:assert (v-1)%3==0
        A*=5**w*U
        if M%2==0:
            assert h==1
            if M%5==0:assert w==0
            if U==1 and w:
                b=M&-M
                assert b<=4*w
                assert pow(5,w,M)==1%M
        if v>1:marked.append((v,h-1));bs.append(v-1)
    if not G:
        assert beta==2 and M==2 and not m and Q==5
        g=4;B=5;J=0
    else:
        assert bs
        g=gcd(*bs)
        B,J=min(marked)
        assert g<=B-1
        if clean:assert g%lcm(3,M)==0
        if M%2==0:assert B<=A
    assert g%M==0 and g>0
    return g,B,J,A,clean,len(G)

def packets(beta,E,all_layers=False):
    b=E&-E;u=E//b
    yield b,None,beta**b+1
    for q,j in fac(u).items():
        for k in (range(1,j+1) if all_layers else [j]):
            M=b*q**k;m=M//q
            yield M,m,(beta**M+1)//(beta**m+1)

count=good=rows=even=clean_count=0
for beta,lim in ((2,35),(5,17)):
    seen=set()
    for E in range(1,lim+1):
        for M,m,Q in packets(beta,E,True):
            key=(beta,M,m)
            if key in seen:continue
            seen.add(key);count+=1
            data=closure(Q)
            if data is None:continue
            if m and any(pow(beta,m,p)==p-1 for p in data[0]):continue
            result=verify(beta,Q,M,m,data)
            good+=1;even+=M%2==0;clean_count+=result[4];rows+=result[5]
print('distinct source packet candidates:',count)
print('admissible local packet instances:',good,'even M:',even,'3-clean:',clean_count)
print('verified retained row congruences:',rows)
# For actual examples, check both source aggregate selections independently.
for a,e in ((2,1),(6,1),(18,4)):
    for beta,E in ((2,a),(5,e)):
        used=set();records=[]
        for M,m,Q in packets(beta,E):
            data=closure(Q);assert data is not None and not used.intersection(data[1])
            used.update(data[1])
            records.append((M,*verify(beta,Q,M,m,data)))
        b=E&-E;r=len(records)-1
        G=[v[1] for v in records];B=[v[2] for v in records]
        At=prod(v[4] for v in records);J=sum(v[3] for v in records)
        s=sum(v[5] and v[0]%3!=0 for v in records[1:])
        assert lcm(*G)%E==0 and prod(G)%(b**r*E)==0
        assert prod(x-1 for x in B)%(3**s*b**r*E)==0
        if E%2==0:assert 3**s*b**r*E<At
        else:assert 3**r*E<=prod(x-1 for x in B)<2**J*At
        print('aggregate beta',beta,'E',E,'g',G,'chosen B',B,'A*',At,'J',J)
print('PASS; finite exact replay of all-size congruence proof')
# Additional source-blind row controls: arbitrary admissible complete prime trees,
# not asserted to be source packets. Test all divisors of (root-1)/2.
trees=cuts=vertices=exit_rows=charged_closed=0
for p in range(3,10001,2):
    if p==5 or fac(p)!={p:1}:continue
    data=closure(p)
    if data is None:continue
    roots,R=data;trees+=1
    u=(p-1)//2
    ds=[1]
    for q,j in fac(u).items():
        ds=[d*q**k for d in ds for k in range(j+1)]
    for M in ds:
        if M<2:continue
        cuts+=1;todo=roots[:];marked=[]
        while todo:
            z=todo.pop();vertices+=1
            h,w,C=R[z];inside=[s for s in C if s%(2*M)==1]
            outside=[s for s in C if s%(2*M)!=1]
            todo.extend(inside)
            U=prod(outside);v=2**(h-1)*5**w*U
            assert v==(z+1)//(2*prod(inside))
            assert (v-1)%M==0
            if v>1:marked.append(v-1)
            if outside:exit_rows+=1
            if M%2==0:
                assert h==1
                if M%5==0:assert w==0
                if w and not outside:
                    charged_closed+=1
                    assert (5**w-1)%M==0
                    assert (M&-M)<=4*w
        assert marked and gcd(*marked)%M==0
print('source-blind admissible single trees:',trees)
print('additional arbitrary-modulus cuts:',cuts,'retained rows:',vertices)
print('boundary exits:',exit_rows,'even-M charged no-exit rows:',charged_closed)
print('PASS additional row-wise controls')
