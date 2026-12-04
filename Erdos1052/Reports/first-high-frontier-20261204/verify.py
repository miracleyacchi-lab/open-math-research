"""Exact all-size low-part/first-high frontier certificate for odd-e H2.
Run with --fifo for independent reachability and reverse weight recurrence.
Miller-Rabin passes are retained, never used as primality certificates.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from collections import Counter,deque
from math import prod,isqrt
import heapq,json,sys
FIFO='--fifo' in sys.argv
SCALE=10**15
SMALL=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)
BASES=(2,3,5,7,11,13,17)
M=(2,8,20,32,50)
BASE=((31,61),(19,37,73),(7,13,103))
HIGH=((79,157,313),(199,397),(127,),(499,))
NEW_HIGH=((79,157,313,2503),(199,397),(127,2539),(499,997,1993),(1249,),(1279,),(1999,),(4999,),(5119,),(8191,))
NEW_BASE=((31,61,1951),(19,37,73,1459),(7,13,103,823))

def ceil_scaled(x):return -(-x.numerator*SCALE//x.denominator)
def floor_scaled(x):return x.numerator*SCALE//x.denominator
@lru_cache(None)
def admissible(p):
    if p<=5 or p%3!=1:return False
    for q in SMALL:
        if p%q==0:return p==q
    d=p-1;s=0
    while d%2==0:d//=2;s+=1
    for a in BASES:
        x=pow(a,d,p)
        if x in (1,p-1):continue
        for _ in range(s-1):
            x=x*x%p
            if x==p-1:break
        else:return False
    return True
@lru_cache(None)
def partitions(mask):
    if not mask:return ((),)
    k=mask&-mask;free=mask^k;sub=free;out=[]
    while True:
        out.extend((k|sub,)+t for t in partitions(free^sub))
        if not sub:break
        sub=(sub-1)&free
    return tuple(out)

def hw(m):
    h=w=0
    while m%2==0:m//=2;h+=1
    while m%5==0:m//=5;w+=1
    assert m==1
    return h,w

def v2(p):return ((p+1)&-(p+1)).bit_length()-1

# Stat = max F, intersection of mandatory tracked labels, max N,H,W.
def merge(a,b):
    return (max(a[0],b[0]),a[1]&b[1],max(a[2],b[2]),max(a[3],b[3]),max(a[4],b[4]))
def join(p,m,children):
    h,w=hw(m)
    tracked=frozenset((p,)) if p<=100000 else frozenset()
    return (F(p+1,p)*prod(z[0] for z in children),tracked.union(*(z[1] for z in children)),1+sum(z[2] for z in children),h+sum(z[3] for z in children),w+sum(z[4] for z in children))
def seed_stat(b):
    ms=[b[0]+1]+[(p+1)//q for q,p in zip(b,b[1:])]
    assert all((p+1)%q==0 for q,p in zip(b,b[1:])) and all(m in M for m in ms)
    hs=[hw(m) for m in ms]
    return (prod(F(p+1,p) for p in b),frozenset(b),len(b),sum(h for h,w in hs),sum(w for h,w in hs))

def build(blocks,forbid):
    D={};counts=Counter();sizes=[]
    ok=lambda p:p not in forbid and admissible(p)
    assert sorted(m-1 for m in M if ok(m-1))==[7,19,31]
    for mask in sorted(range(1,8),key=lambda m:(m.bit_count(),m)):
        seeds={}
        def offer(S,p,z):S[p]=merge(S[p],z) if p in S else z
        if mask.bit_count()==1:
            b=blocks[mask.bit_length()-1];seeds[b[-1]]=seed_stat(b)
        for par in partitions(mask):
            if len(par)<2:continue
            for rows in product(*(D[t].items() for t in par)):
                q=prod(p for p,z in rows);children=[z for p,z in rows]
                for m in M:
                    p=m*q-1;counts['branch_tests']+=1
                    if ok(p):offer(seeds,p,join(p,m,children))
        if FIFO:
            labels=set(seeds);todo=deque(labels)
            while todo:
                q=todo.popleft()
                for m in M:
                    p=m*q-1;counts['unary_tests']+=1
                    if p not in labels and ok(p):labels.add(p);todo.append(p)
            S={}
            for p in sorted(labels):
                if p in seeds:offer(S,p,seeds[p])
                for m in M:
                    q,r=divmod(p+1,m)
                    if r==0 and q in S:offer(S,p,join(p,m,[S[q]]))
                assert p in S
        else:
            S=dict(seeds);todo=list(S);heapq.heapify(todo);done=set()
            while todo:
                q=heapq.heappop(todo);assert q not in done;done.add(q)
                for m in M:
                    p=m*q-1;counts['unary_tests']+=1
                    if ok(p):
                        assert p>q and p not in done
                        if p not in S:heapq.heappush(todo,p)
                        offer(S,p,join(p,m,[S[q]]))
            assert done==set(S)
        # Independent forward closure and monotone-stat check.
        for q,z in S.items():
            for m in M:
                p=m*q-1;counts['closure_rechecks']+=1
                if ok(p):assert p in S and merge(S[p],join(p,m,[z]))==S[p]
        D[mask]=S;sizes.append(len(S))
    return D,sizes,dict(counts)

def small_closures(locked,forbid,cut):
    spf=list(range(cut+2))
    for p in range(2,isqrt(cut+1)+1):
        if spf[p]==p:
            for j in range(p*p,cut+2,p):
                if spf[j]==j:spf[j]=p
    G={}
    for p in range(7,cut+1,6):
        if p in forbid or spf[p]!=p:continue
        n=p+1;seen={p};ok=True
        while n>1:
            q=spf[n];v=0
            while n%q==0:n//=q;v+=1
            if q in (2,5):continue
            if v!=1 or q not in G or not seen.isdisjoint(G[q]) or (q in locked and locked[q]!=p):ok=False;break
            seen.update(G[q])
        if ok:G[p]=frozenset(seen)
    return G

def caps(blocks,high_blocks,forbid,MC,DEPTH,CUT=0):
    locks={q:p for b in blocks+high_blocks for q,p in zip(b,b[1:])}
    G=small_closures(locks,forbid,CUT) if CUT else {}
    if CUT:assert all(p in G for b in blocks+high_blocks for p in b)
    @lru_cache(None)
    def other_children(m):
        for p in (2,5):
            while m%p==0:m//=p
        out=[];p=3
        while p*p<=m:
            if m%p==0:
                if p%3!=1:return None
                m//=p
                if m%p==0:return None
                out.append(p)
            p+=2
        if m>1:
            if m%3!=1:return None
            out.append(m)
        if CUT:
            seen=set()
            for q in out:
                if q not in G or not seen.isdisjoint(G[q]):return None
                seen.update(G[q])
        return tuple(out)
    def permitted(q,m,A):
        ch=other_children(m);p=m*q-1
        if ch is None or q in ch or p in A or p in forbid or not admissible(p):return False
        if any(c in A or c in forbid or (c in locks and locks[c]!=p) for c in ch):return False
        if CUT:
            if p<=CUT and p not in G:return False
            if any(q in G[c] or (q in G and not G[q].isdisjoint(G[c])) for c in ch):return False
        return True
    next_m=next(m for m in range(MC+1,MC+7) if m%6==2)
    @lru_cache(None)
    def path(q,depth,A=frozenset()):
        if q in A or q in forbid:return F(0)
        if depth==0 or q>100000000:return F(q+1,q-1)
        if q in locks:return F(q+1,q)*path(locks[q],depth-1,A)
        best=F(next_m*q,next_m*q-2)
        for m in range(2,MC+1,6):
            if F(m*q,m*q-2)<=best:break
            if permitted(q,m,A):best=max(best,path(m*q-1,depth-1,A))
        return min(F(q+1,q-1),F(q+1,q)*best)
    @lru_cache(None)
    def cont(q):
        crude=F(80*q,80*q-2)
        if q>1000000:return crude
        best=F(next_m*q,next_m*q-2)
        for m in range(80,MC+1,6):
            if F(m*q,m*q-2)<=best:break
            if permitted(q,m,frozenset()):best=max(best,path(m*q-1,DEPTH-1))
        return min(crude,best)
    H,W=20,10
    leaves=sorted(2**h*5**w-1 for h in range(1,H+1) for w in range(W+1) if (h+w)%2 and 2**h*5**w>50 and admissible(2**h*5**w-1))
    tail=3*(F(5,4*2**H)+F(1,4*5**W))
    def high(A=frozenset()):
        return prod(max(F(1),path(p,DEPTH,A)) for p in leaves if p not in A)/(1-tail)
    return leaves,path,cont,high

def run(blocks,high_blocks,forbid,MC,DEPTH,CUT=0):
    core={p for b in blocks+high_blocks for p in b}|{3}
    # Every required label is prime; this is an exact small trial-division check.
    assert all(p>=2 and all(p%d for d in range(2,isqrt(p)+1)) for p in core)
    a_min=sum(v2(p) for p in core)
    required=F(3,2)/(1+F(1,2**a_min))/(1+F(1,5**41))
    D,sizes,counts=build(blocks,forbid)
    leaves,path,cont,high=caps(blocks,high_blocks,forbid,MC,DEPTH,CUT)
    Hcap=high();records=[];total=0;surv=0;by=Counter();common=None;largest=0;weightmax=[0,0,0];maxU=F(0)
    for par in partitions(7):
        for rows in product(*(D[t].items() for t in par)):
            total+=1;roots=tuple(p for p,z in rows)
            if len(set(roots))!=len(roots):continue
            f=prod(z[0] for p,z in rows);must=frozenset().union(*(z[1] for p,z in rows))
            lo=f*prod(cont(q) for q in roots);records.append((lo,must))
            U=lo*Hcap;maxU=max(maxU,U)
            if U<required:continue
            surv+=1;by[len(par)]+=1;largest=max(largest,*roots)
            common=must if common is None else common&must
            weightmax=[max(weightmax[i],sum(z[i+2] for p,z in rows)) for i in range(3)]
    def absent(A):
        A=frozenset(A)
        lo=max((v for v,must in records if not A&must),default=F(0))
        return lo*high(A)
    opt=sorted((p,path(p,DEPTH)) for p in leaves if p not in {b[0] for b in high_blocks})
    assert all(v>=1 for p,v in opt)
    order_caps={}
    for k in range(4):
        for i in range(len(opt)):
            pref=opt[:i+1];best=prod(sorted((v for p,v in pref),reverse=True)[:k])
            u=maxU*best/prod(v for p,v in pref)
            if u<required:
                order_caps[str(k+1)]={'label':pref[-1][0],'upper_scaled':ceil_scaled(u)};break
    all_opt=prod(v for p,v in opt);ranked=sorted((v for p,v in opt),reverse=True)
    counts_lower=0
    for k in range(len(ranked)+1):
        if maxU*prod(ranked[:k])/all_opt<required:counts_lower=k+1
        else:break
    result={'a_min':a_min,'required_lower_scaled':floor_scaled(required),'mask_state_counts':sizes,'checks':counts,'root_tuple_count':total,'survivors':surv,'survivors_by_root_count':dict(by),'max_surviving_label':largest,'N_H_W_upper_of_surviving_S50':weightmax,'mandatory_low_labels':sorted(common or []),'high_leaf_count':len(leaves),'high_leaf_cap_scaled':ceil_scaled(Hcap),'max_global_upper_scaled':ceil_scaled(maxU),'optional_leaf_count_lower':counts_lower,'optional_ordered_leaf_caps':order_caps}
    return result,absent,required,maxU

if __name__=='__main__':
    main,absent,req,U=run(BASE,HIGH,frozenset(),512,6)
    assert main['a_min']==38 and main['root_tuple_count']==114432 and main['survivors']==40001
    assert U<F(150266,100000)
    assert F(main['high_leaf_cap_scaled'],SCALE)<F(1047,1000)
    assert F(main['high_leaf_cap_scaled'],SCALE)*prod(F(80*q,80*q-2) for q in (61,73,103))<F(10481,10000)
    assert main['optional_ordered_leaf_caps']['1']['label']==1279 and main['optional_ordered_leaf_caps']['2']['label']==5119
    cases=[(487,1951),(1249,1279),(1279,1999)]
    exclusions=[]
    for A in cases:
        V=absent(A);assert V<req;exclusions.append({'absent':list(A),'upper_scaled':ceil_scaled(V)})
    forced=(823,1459,2503,2539,997,1993,1249,1279,1999,4999,5119,8191,1951)
    forced_checks=[]
    for p in forced:
        V=absent((487,p));assert V<req;forced_checks.append({'absent':[487,p],'upper_scaled':ceil_scaled(V)})
    main.update({'exclusions':exclusions,'forced_when_487_absent':list(forced),'forcing_checks':forced_checks})
    # The second pass uses ONLY consequences of the first pass.
    branch,_,req2,U2=run(NEW_BASE,NEW_HIGH,frozenset((487,)),4096,9,1000000)
    assert branch['a_min']==94 and branch['root_tuple_count']==19359 and branch['survivors']==820
    assert 2917 in branch['mandatory_low_labels'] and U2<F(150016,100000) and U2>=req2
    assert branch['optional_leaf_count_lower']>=3
    # Exact modular orders for the optional leaves <=5119. They cannot
    # be either source roots: both orders odd, or 1249 requires 3|a / 2|e.
    order_rows=[]
    for p in (1249,1279,1999,4999,5119):
        assert all(p%d for d in range(2,isqrt(p)+1))
        os=[]
        for b in (2,5):
            x=b%p;k=1
            while x!=1:x=x*b%p;k+=1
            os.append(k)
        if p==1249:assert os==[156,624]
        else:assert all(k%2 for k in os)
        order_rows.append([p,*os])
    print(json.dumps({'scale':SCALE,'odd_e':main,'no487_branch':branch,'orders':order_rows},sort_keys=True,indent=2))
