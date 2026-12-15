import numpy as np
from check import P,original,factors,match
from prior_rank import rank
for a,b,c,seed in [(5,7,8,9701),(5,10,13,9702),(5,8,9,9703),(6,10,17,9704)]:
    L,R,E=original(a,b,c);u=max(0,2*c-R);v=c-u
    groups=[(i,) for i in range(u)]+[(u+2*j,u+2*j+1) for j in range(v)]
    D=[E-len(g)*L+len(g)*(len(g)-1) for g in groups]
    if E==2*L:
        route={j:((j+1)%c,) for j in range(c)}
    else:
        donors=list(range(u,c));q=(L-1)//2;route={}
        for i in range(u):
            for j in donors[:q]:route[j]=(i,)
            donors=donors[q:]
        odd=[j for j in range(c) if D[j]%2]
        route.update(match([tuple(odd[j:j+2]) for j in range(0,len(odd),2)],donors))
    x,y,W,arm=factors(a,b,R,seed)
    Z=np.zeros((R,c),np.int64)
    for j,g in enumerate(groups):
        for i in g:Z[i,j]=1
    for j,tgt in route.items():
        for k in tgt:Z[groups[j][0],k]=(Z[groups[j][0],k]+17)%P
    M=np.concatenate([np.einsum('i,jk->jik',Z[i],arm(i)).reshape(-1,c*E) for g in groups for i in g])
    got=rank(M,P);assert got==c*E,(a,b,c,got,c*E)
    print('G4 actual nonzero epsilon tangent conormal column rank',a,b,c,got,'=',c*E,'seed',seed,flush=True)
