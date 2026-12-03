"""Independent sieve, full descendant sets and set-valued packing DP.
Rebuilds every row. Tail is summed in the opposite order.
"""
from fractions import Fraction as R
from functools import cache
from math import isqrt,prod
import json

def prepare(B):
    spf=list(range(B+2));spf[0]=0;spf[1]=1
    for d in range(2,isqrt(B+1)+1):
        if spf[d]==d:
            for q in range(d*d,B+2,d):
                if spf[q]==q:spf[q]=d
    ps=[p for p in range(3,B+1) if p!=5 and spf[p]==p]
    ch={}
    for p in ps:
        n=p+1;cs=[]
        while n>1:
            q=spf[n];n//=q
            if q not in (2,5):cs.append(q)
        ch[p]=cs
    return ps,ch

def tail(B):
    h=1;G=R(0)
    while 2**h<=B+1:
        t=0
        while 2**h*5**t<=B+1:t+=1
        G+=R(5,4*2**h*5**t);h+=1
    return G+R(5,2*2**h)

def T(a):return R(2)/((1+R(1,2**a))*(1+R(1,5**41)))

def cap(r,B,prepared):
    ps,ch=prepared;G=tail(B);U=R(B+2,B)
    desc={};leaf={}
    for p in ps:
        if p in (7,13) or (p%3==2 and p!=r):continue
        S={p};L=set()
        if not ch[p]:L.add(p)
        for q in ch[p]:
            if q not in desc or S&desc[q]:break
            S.update(desc[q]);L.update(leaf[q])
        else:desc[p]=frozenset(S);leaf[p]=frozenset(L)
    if r not in desc:return {'r':r,'status':'impossible_subtree'}
    weights={p:prod(R(q+1,q) for q in S)*U for p,S in desc.items()}
    leaves=frozenset(p for p in desc if not ch[p]);req=[p for p in desc if r in desc[p]]
    opts={}
    for p in desc:
        if 3 in desc[p]:continue
        opts[leaf[p]]=max(opts.get(leaf[p],R(0)),weights[p])
    by={b:[] for b in leaves}
    for m,f in opts.items():
        for b in m:by[b].append((m,f))
    @cache
    def best(S):
        if not S:return R(1)
        # choose the opposite extreme from the bitmask implementation
        b=max(S)
        return max([best(S-{b})]+[f*best(S-m) for m,f in by[b] if m<=S])
    C=R(16,13)*max(weights[p]*best(leaves-leaf[p]) for p in req)/(1-2*G)
    ub=next((a-1 for a in range(1,50) if C<T(a)),None)
    return {'r':r,'B':B,'status':'closed' if ub is not None and ub<14 else 'open','trees':len(desc),'leaves':len(leaves),'required_trees':len(req),'G':str(G),'cap':str(C),'a_upper':ub}

def main():
    small=prepare(16384);big=prepare(65536)
    rows=[cap(r,65536 if r==149 else 16384,big if r==149 else small) for r in small[0] if 7<=r<=664 and r%3==2]
    out={'cases':len(rows),'impossible_subtrees':sum(x['status']=='impossible_subtree' for x in rows),'closed':[x['r'] for x in rows if x['status']=='closed'],'open':[x['r'] for x in rows if x['status']=='open'],'threshold14':str(T(14)),'rows':rows}
    assert out['open']==[11,23,29,47,59]
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
