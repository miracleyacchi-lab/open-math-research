"""Independent integer-arithmetic verifier of fixed-X relaxed forests."""
import sys, json
from math import gcd, prod
# sieve, independent of the primary trial-division generator
flags=[True]*98;flags[:2]=[False,False]
for p in range(2,98):
    if flags[p]:
        for j in range(2*p,98,p):flags[j]=False
primes={i for i,v in enumerate(flags) if v}; wheel=prod(primes)
forceds={1:{3},2:{7,13},4:{79,157,313}}
root_lock={1:3,2:13,4:313}
C41=5**41+1

def check(X,c):
    den=5**X;Y=den.bit_length()-1;num=2**(Y+1)
    required=forceds[c];lock=root_lock[c]
    states=[0]*(Y+1); terminals=0;hits=[]
    def v2(n):
        k=0
        while n%2==0:n//=2;k+=1
        return k
    def visit(H,T,roots,D,labels,bad):
        nonlocal terminals
        states[H]+=1
        todo=required.difference(labels);left=Y-H
        if sum(v2(p+1) for p in todo)>left:return
        G=num*D-den*2**H*5**T
        if G<=0:return
        if H==Y:
            if todo:return
            terminals+=1
            e=X+T
            valid=e>=41 and (e%2==1 if c==1 else e%4==2 if c==2 else e%8==4)
            if valid and 2*D==5**e+1:hits.append((e,labels))
            return
        upper=(num*D*(left+1)-1)//G
        gc=G*C41-num*D
        if gc>0:upper=min(upper,num*D*left*C41//gc)
        if todo:upper=min(upper,min(todo))
        last=labels[-1] if labels else 1
        if upper<=last:return
        # binary masks generate all allowable child products
        eligible=tuple(p for p in roots if p!=lock)
        for mask in range(1<<len(eligible)):
            selected={p for i,p in enumerate(eligible) if mask>>i&1}
            mult=prod(selected)
            others=tuple(p for p in roots if p not in selected)
            # enumerate 5-powers first, then 2-powers; reverse order vs primary
            s=0;v=mult
            while 2*v<=upper+1:
                for h in range(1,left+1):
                    z=v<<h;p=z-1
                    if p>upper:break
                    if p<=last or p<3 or p==5:continue
                    isbad=p%3==2
                    if isbad and (c==1 or bad):continue
                    if p not in primes and gcd(p,wheel)!=1:continue
                    newD=D//mult*p
                    if den*2**(H+h)*5**(T+s)>=num*newD:continue
                    visit(H+h,T+s,tuple(sorted(others+(p,))),newD,labels+(p,),bad+int(isbad))
                v*=5;s+=1
    visit(0,0,(),1,(),0)
    return {'X':X,'cls':c,'nodes':sum(states),'depth':states,'final':terminals,'hits':hits}
if __name__=='__main__':
    rows=[json.loads(s) for s in open('forest_results.jsonl')]
    assert len(rows)==45 and {(r['X'],r['cls']) for r in rows}=={(X,c) for X in range(1,16) for c in forceds}
    results=[]
    for old in rows:
        r=check(old['X'],old['cls'])
        for key in ['nodes','depth','final','hits']:assert r[key]==old[key],(r,old,key)
        assert not r['hits'];results.append(r)
    print(json.dumps({'cases':len(results),'nodes':sum(r['nodes'] for r in results),'final':sum(r['final'] for r in results),'hits':sum(len(r['hits']) for r in results),'status':'ALL_45_FIXED_TRANSFER_FOREST_EXCLUSIONS_REPRODUCED'},indent=2))
