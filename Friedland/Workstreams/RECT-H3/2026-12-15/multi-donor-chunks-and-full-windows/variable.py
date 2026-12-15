from packing import *
from itertools import product
def graph(A,B,C,x,arcs):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    M=[m+j for j in x];K=[2*B-v for v in M]
    F=[tuple((h+i)%s for i in range(1,w+1)) for h,(w,p) in enumerate(arcs)]
    P=[(h+w+1)%s if p else None for h,(w,p) in enumerate(arcs)]
    rem=[M[h]-B-sum(K[g]-2 for g in F[h]) for h in range(s)]
    if min(rem)<0:return
    zs=[];local=[]
    for g in range(s):
        fs=[h for h in range(s) if g in F[h]];ps=[h for h in range(s) if P[h]==g]
        z=sorted(set(f for h in ps for f in F[h])-set(fs+ps+[g]))
        sol=local_gate(r,M,B,C,g,fs,ps,rem,True,z)
        if sol is None:return
        zs.append(z);local.append((g,fs,ps,z,sol))
    return F,P,local
def find_variable(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    for x in words(s,q):
        M=[m+j for j in x];K=[2*B-v for v in M]
        opts=[]
        for h in range(s):
            w=0;rem=M[h]-B
            while w<s-1 and rem>=K[(h+w+1)%s]-2:
                w+=1;rem-=K[(h+w)%s]-2
            # Largest or one-less window, either with/without a partial.
            choices=[]
            for z in sorted({w,max(0,w-1)},reverse=True):
                if z<s-1:choices.append((z,True))
                choices.append((z,False))
            opts.append(choices)
        for arcs in product(*opts):
            if len(set(arcs))==1:continue
            sol=graph(A,B,C,x,arcs)
            if sol:return x,arcs,sol
if __name__=='__main__':
    co=Counter();best={}
    for A in (6,8,10):
        for B in range(4,29):
            for C in range(A+B-1,min((A-1)*(B-1),100)):
                L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                if not q or find(A,B,C) or solve_pure(A,B,C):continue
                sol=find_variable(A,B,C)
                if sol:
                    co['outside checked uniform/pure gates']+=1
                    x,arcs,(F,P,local)=sol
                    if any(j[3] for j in local):co['nonempty excluded']+=1
                    neg,t=negative(A,B,C)
                    if neg:co['negative']+=1
                    tag=(s,any(j[3] for j in local))
                    if tag not in best or A*B*C<best[tag][0]:best[tag]=(A*B*C,(A,B,C),r,de,x,arcs,F,P,local)
    print(co)
    for k,v in sorted(best.items()):print(k,v)
