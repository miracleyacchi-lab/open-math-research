from explore import *
from functools import lru_cache
def local_gate(r,M,B,C,g,fulls,parts,rem,return_data=False,excluded=()):
    K=2*B-M[g];l=C-M[g]-sum(M[h] for h in fulls)
    if l<=0:return (None,(),0,0) if return_data else True
    N=r-M[g]-sum(M[h] for h in fulls)-sum(M[h] for h in parts)-sum(M[h] for h in excluded)
    def one(main):
        others=[h for h in parts if h!=main]
        caps=[M[h]*min(rem[h]+2,K)//K for h in others]
        lr=max(0,l-sum(caps))
        if lr==0:return (main,tuple(caps),lr,N)
        P=0 if main is None else M[main]*min(rem[main]+2,K)
        if P>=K*lr:return (main,tuple(caps),lr,N)
        if P+2*N<K*lr:return
        if main is None:
            # Pure free ordinary labels.
            assert N-lr>=(K-1)//2
        elif M[main]+N-lr<(K-1)//2:return
        return (main,tuple(caps),lr,N)
    for main in list(parts)+[None]:
        x=one(main)
        if x is not None:return x if return_data else True
    return None if return_data else False
def solve_pure(A,B,C):
    L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
    M=[m]*(s-q)+[m+1]*q;rem=[v-B for v in M]
    choices=[]
    for g in range(s):
        options=[]
        for mask in range(1<<s):
            if mask>>g&1:continue
            parts=[i for i in range(s) if mask>>i&1]
            if local_gate(r,M,B,C,g,[],parts,rem):
                options.append(mask)
        if not options:return
        # Dominated supersets not needed, reduce search.
        opt=sorted(options,key=int.bit_count)
        minimal=[]
        for msk in opt:
            if not any(z&msk==z for z in minimal):minimal.append(msk)
        choices.append((g,minimal))
    choices.sort(key=lambda x:len(x[1]))
    @lru_cache(None)
    def dp(i,used):
        if i==s:return ()
        g,options=choices[i]
        for mask in options:
            if mask&used:continue
            sub=dp(i+1,used|mask)
            if sub is not None:return ((g,mask),)+sub
        return None
    sol=dp(0,0)
    if sol is None:return
    return M,sol
if __name__=='__main__':
    co=Counter();examples={}
    for A in range(6,15,2):
        for B in range(4,61):
            for C in range(A+B-1,min((A-1)*(B-1),250)):
                L,s,r,m,q,de,D,k,ell=fmt(A,B,C)
                if not q or clipgate(A,B,C):continue
                # only when one-donor rows possibly sufficient for some groups
                if C>3*B+2*A:continue
                sol=solve_pure(A,B,C)
                if sol:
                    M,sol=sol
                    co['total']+=1
                    if any(mask.bit_count()>1 for _,mask in sol):
                        co['multi']+=1
                        if not find(A,B,C):co['multi outside window']+=1
                        neg,t=negative(A,B,C)
                        if neg and not find(A,B,C) and de>2:
                            tag=s
                            if tag not in examples or A*B*C<examples[tag][0]:
                                examples[tag]=(A*B*C,(A,B,C),r,de,M,sol)
    print(co,examples)
