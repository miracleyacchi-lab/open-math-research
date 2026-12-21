def data(a,b,t):
 L=a+b-2;c=L+t;E=a*b*L//(L+c);r=a*b-E;m,h=divmod(r,a)
 M=[m+(i+1)*h//a-i*h//a for i in range(a)]
 K=[b-x for x in M];d=[M[i]+M[(i+1)%a]-b for i in range(a)]
 ell=[c-b-d[(g-1)%a] for g in range(a)]
 N=[r-b-d[(g-1)%a] for g in range(a)]
 X=[K[g]*ell[g]-N[g] for g in range(a)]
 sig=r*L-c*E
 return L,c,E,r,M,K,d,ell,N,X,sig

# Fixed feasibility witness; tuple (receiver, group_size), all 0-based.
alloc=[
[(2,11),(10,3),(15,10)],[(4,22),(12,2)],[(17,13),(20,11)],
[(1,22),(7,3)],[(6,2),(13,5),(14,11),(15,6)],[(20,20),(24,4)],
[(5,22),(14,3)],[(3,13),(22,11)],[(23,24)],[(7,15),(18,7),(23,3)],
[(1,16),(19,8)],[(16,20),(23,4)],[(10,11),(22,14)],
[(2,19),(6,5)],[(6,3),(8,7),(9,7),(13,7)],[(11,3),(14,22)],
[(11,11),(21,13)],[(8,24)],[(11,7),(17,18)],[(2,19),(11,5)],
[(10,5),(12,6),(13,10),(24,3)],[(2,3),(5,9),(7,3),(10,3),(11,7)],
[(4,22),(24,2)],[(0,21),(1,3)],[(2,3),(11,6),(19,16)]
]
L,c,E,r,M,K,d,ell,N,X,sig=data(25,47,5)
rec=[[] for _ in M]
for i,ls in enumerate(alloc):
    assert sum(p for g,p in ls)==M[i]
    offset=0
    for g,p in ls:
        assert d[i]+1<=p<=ell[g] and g not in [i,(i+1)%25]
        assert M[(i+1)%25]>=K[g]
        rec[g].append((i,tuple(range(offset,offset+p))))
        offset+=p
reservations=[]
for g,ls in enumerate(rec):
    load=[0]*ell[g]; used=[]
    for i,js in ls:
        coords=sorted(range(ell[g]),key=lambda v:(load[v],v))[:len(js)]
        assert len(set(coords))==len(js)
        for j,v in zip(js,coords):
            load[v]+=1+d[i]
            used.append((i,j,v))
    assert len(set((i,j) for i,j,v in used))==len(used)
    R=len(used); S=sum(d[i] for i,j,v in used)
    assert S>=X[g] and max(load)<=K[g] and R<=N[g]
    assert K[g]*ell[g]-sum(load)<=N[g]-R
    reservations.append((S,X[g],R,max(load),K[g]))
    print(g, reservations[-1])
assert sum(M)==608 and sum(x[0] for x in reservations)==1000
print('groups',sum(map(len,alloc)),'positions',sum(M),'max group',max(p for ls in alloc for g,p in ls),'max load',max(x[3] for x in reservations),'min spare',min(x[4]-x[3] for x in reservations))

