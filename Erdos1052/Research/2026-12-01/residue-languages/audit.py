"""Independent labelled SCC and arithmetic regression. No claim of H2 solution."""
import json,sys
from collections import Counter
from itertools import combinations
from math import prod,gcd
from recurrent import graph_setup,tarjan

def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0:f[p]=f.get(p,0)+1;n//=p
        p=3 if p==2 else p+2
    if n>1:f[n]=f.get(n,0)+1
    return f

def admissible_pairs():
    result=set()
    for line in open('certificates120.csv'):
        k,*a=map(int,line.strip().split(','))
        if k==2: result.add(tuple(a))
    return result

CERT=admissible_pairs()
OLD={(3,7),(3,31)}
def qualifies(a,b):
    return tuple(sorted((a%120,b%120))) in CERT or tuple(sorted((a%360,b%360))) in OLD

def best_mode(freq,old=False):
    hs=sorted(freq)
    modes=[(0,('empty',))]+[(freq[h],('rep',h)) for h in hs]
    for a,b in combinations(hs,2):
        if (tuple(sorted((a%360,b%360))) in OLD if old else qualifies(a,b)):
            modes.append((freq[a]+freq[b],('rep',a,b)))
    if not old:
        for d in sorted(set(q for h in hs for q in factor(h) if q>=3)):
            modes.append((sum(freq[h] for h in hs if h%d==0),('divisor',d)))
    return max(modes)

def allowed(h,mode):
    return h%mode[1]==0 if mode[0]=='divisor' else h in mode[1:]

def check(P):
    P=set(P);parent={};data={};freq={1:Counter(),3:Counter()}
    for p in sorted(P):
        assert p not in (2,5) and factor(p)=={p:1}
        f=factor(p+1);h,t=f.pop(2,0),f.pop(5,0)
        assert h>=1 and all(c in P and v==1 and c not in parent for c,v in f.items())
        for c in f:parent[c]=p
        data[p]=(h,t,tuple(f))
        if len(f)==1 and t==0 and h%2:freq[h%4][h]+=1
    L=sum(not c for h,t,c in data.values());B=sum(len(c)>1 for h,t,c in data.values());R=len(P)-len(parent)
    assert L==R+sum(len(c)-1 for h,t,c in data.values() if len(c)>1)
    choices={c:best_mode(freq[c])[1] for c in (1,3)}
    mixed=sum(t>0 and len(c)==1 for h,t,c in data.values())
    Dold=mixed+sum(sum(freq[c].values())-best_mode(freq[c],True)[0] for c in (1,3))
    bad=set(p for p,(h,t,c) in data.items() if len(c)==1 and (t>0 or (h%2 and not allowed(h,choices[h%4]))));D=len(bad)
    assert D==mixed+sum(sum(freq[c].values())-best_mode(freq[c])[0] for c in (1,3)) and D<=Dold
    even={p for p,(h,t,c) in data.items() if len(c)==1 and p not in bad and h%2==0}
    odd={p for p,(h,t,c) in data.items() if len(c)==1 and p not in bad and h%2==1}
    switches={p for p in odd if data[p][2][0] in odd and data[p][0]%4!=data[data[p][2][0]][0]%4}
    assert len(even)<=2*(L+B+D)
    assert len(switches)<=4*(L+B+D+len(even))
    markers=set()
    for c in (1,3):
        mode=choices[c];ps=[p for p in odd if data[p][0]%4==c]
        if mode[0]=='divisor' and ps:markers.add(min(ps))
        if mode[0]=='rep':
            for h in mode[1:]:
                ps1=[p for p in ps if data[p][0]==h]
                if ps1:markers.add(min(ps1))
    assert len(markers)<=4
    events={p for p,(h,t,c) in data.items() if len(c)!=1}|bad|even|switches|markers
    assert len(events)<=30*L+15*D+4
    # All unary vertices with multiplier 2^h and d|h: split into blocks.
    # Each block of r consecutive prime parents includes a multiple of r;
    # only one block in the whole forest can contain r itself.
    tests=[]
    for d in (3,5,7,9,11,15):
        r=min(factor(2**d-1));assert pow(2,d,r)==1
        S={p for p,(h,t,c) in data.items() if len(c)==1 and t==0 and h%d==0}
        blocks=[]
        for p in S:
            if data[p][2][0] in S:continue
            v=p;block=[]
            while v in S:
                block.append(v);v=parent.get(v)
            blocks.append(block)
        assert sum(map(len,blocks))==len(S)
        assert all(len(b)<= (2*r-1 if r in b else r-1) for b in blocks)
        not_good=sum(len(c)==1 for h,t,c in data.values())-len(S)
        assert len(S)<=(r-1)*(L+B+not_good)+r
        tests.append((d,r,len(S)))
    return dict(L=L,B=B,R=R,Dstar=Dold,Dnew=D,choices=choices,events=len(events),even=len(even),switches=len(switches),divisibility_tests=tests)

def main():
    M,T,V,maps=graph_setup((7,11,13,17));assert (M,T,len(V))==(17017,120,7425)
    verified=set();counts={};nontrivial=[]
    for c in (1,3):
        n=0
        for a,b in combinations(range(c,T,4),2):
            result=tarjan(maps,(a,b));good=not result['branching'];n+=1
            if good:
                verified.add((a,b))
                if a%3 or b%3:nontrivial.append(dict(pair=[a,b],cycles=[v['length'] for v in result['cycles']]))
        counts[c]=dict(tested=n,accepted=sum(a%4==c for a,b in verified))
    assert verified==CERT
    inp=json.load(open('conditional_inputs.json'));P=inp['prefix'];rem=inp['remaining'];assert len(P)==68 and len(rem)==69
    base=check(P);branches=[dict(extra=p,**check(P+[p])) for p in rem]
    controls=[]
    for a,e,S in [(2,1,[3]),(6,1,[3,7,13]),(18,4,[3,7,11,13,19,37,79,109,157,313])]:
        assert (2**a+1)*(5**e+1)*prod(p+1 for p in S)==2**(a+1)*5**e*prod(S)
        controls.append(dict(a=a,e=e,**check(S)))
    # A pattern-level strict inclusion, not a realizable prime forest claim.
    f=Counter({3+12*j:1 for j in range(100)})
    assert best_mode(f)[0]==100 and best_mode(f,True)[0]<=2
    print(json.dumps(dict(status='RESIDUE_LANGUAGE_AUDIT_ACCEPTED',modulus=M,period=T,states=len(V),counts=counts,nontrivial=nontrivial,base=base,branches=branches,controls=controls,pattern_example_distinct_exponents=100,scope='conditional forests; no H2 branch eliminated'),sort_keys=True,indent=2))
if __name__=='__main__': main()
