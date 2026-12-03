#!/usr/bin/env python3
"""L5=2 residual quotient certificates: e=b*q, b in {1,2,4}, q odd prime.
Assumes exact balance, v2(e)<=2, e>=41. Uses exact chain gap algorithm.
"""
from audit import Q, Limit, MAX_PRIME, MAX_NODES, prime, smooth, floor, ceil, ceil_log
import argparse,json

BASE={1:(3,),2:(7,13),4:(79,157,313)}

def target(b,h):
    n=(5**b+1)*2**h; den=1
    while den*5<=n:den*=5
    return Q(n,den)

def gap(b,h):
    B=5**b; base=BASE[b]; base_product=Q(1)
    for p in base:base_product*=Q(p+1,p)
    Tmax=2/base_product; T=target(b,h)
    assert 1<T<5 and T!=Tmax
    # F_res = T/(1+B^-q), q>=3; normalized T unique since F>=1, F<Tmax<=2.
    if T>Tmax:
        # T/(1+B^-q) >= Tmax if B^q >= Tmax/(T-Tmax).
        x=max(1,ceil(Tmax/(T-Tmax)))
        return dict(b=b,h=h,target=str(T),type='above_total',q_min=ceil_log(x,B))
    def ok(p):return p>2 and p!=5 and p not in base and (b!=1 or p%3==1) and prime(p)
    lc=floor(1+2/(T-1)); gamma=min(T-1,T-Q(lc+2,lc)); assert gamma>0
    if lc>MAX_PRIME:raise Limit('leaf limit')
    stack=[(p,Q(p+1,p),(p,)) for p in sorted(m-1 for m in smooth(lc+1)) if ok(p)]
    nodes=[]; leaves=len(stack)
    while stack:
        p,F,path=stack.pop()
        if len(nodes)>=MAX_NODES:raise Limit('node limit')
        U=F*p/(p-1); assert F!=T
        rec=dict(path=list(path),F=str(F),upper=str(U))
        if F>T:
            # F_res<T for every chain under consideration: a crossing is enough to reject.
            rec['status']='above';nodes.append(rec);continue
        if U<T:
            gamma=min(gamma,T-U);rec['status']='below';nodes.append(rec);continue
        gamma=min(gamma,T-F)
        cap=floor(1+2*F/(T-F))
        if cap>MAX_PRIME:raise Limit(f'parent cutoff {cap}')
        g=T-F*Q(cap+2,cap);assert g>0;gamma=min(gamma,g)
        children=[]
        for M in sorted(smooth((cap+1)//p)):
            q=M*p-1
            if ok(q):children.append(q);stack.append((q,F*Q(q+1,q),path+(q,)))
        rec.update(status='branch',cap=cap,children=children);nodes.append(rec)
    # Since T-F_res=T/(B^q+1)<T/B^q, B^q>=T/gamma rules out all F_res<T.
    return dict(b=b,h=h,target=str(T),type='gap',q_min=ceil_log(ceil(T/gamma),B),gap=str(gamma),leaf_cap=lc,leaf_count=leaves,nodes=nodes)

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--max-h',type=int,default=4096);args=ap.parse_args()
    rows=[]
    for b in BASE:
        for h in range(1,args.max_h+1):
            try:r=gap(b,h)
            except Limit as ex:r=dict(b=b,h=h,type='incomplete',reason=str(ex))
            rows.append(r)
    print(json.dumps(dict(status='EXACT_RESIDUAL_ONE_LEAF_GAP_CERTIFICATES',max_h=args.max_h,rows=rows),sort_keys=True,indent=2))
if __name__=='__main__':main()
