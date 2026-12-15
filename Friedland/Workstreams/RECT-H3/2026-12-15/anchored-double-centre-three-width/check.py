from itertools import combinations
from collections import Counter
def block(a,b,c,R,T,j=0,offset=0,allcuts=True):
    # For one width-3 block, use a cyclic run of T labels in the global sequence.
    M=[R//a+(i<R%a) for i in range(a)]
    K=[b-m for m in M]
    D=set((offset+i)%a for i in range(T-a)); S=set(range(a))-D
    l=len(S); d=len(D)
    B=sum(K[g] for g in S)-sum(M[h]-1 for h in D)
    # Assign K' balanced, choose anchor receivers among positive m_g.
    kp={g:B//l+(i<B%l) for i,g in enumerate(sorted(S))}
    m={g:K[g]-kp[g] for g in S}
    assert min(m.values())>=0
    eligible=sorted(g for g in S if m[g]>=1)
    assert len(eligible)>=d
    anchor=set(eligible[:d])
    dem={g:2*kp[g]-T+1 if g in S else K[g]-T+2 for g in range(a)}
    cap={g:kp[g]-(g in anchor)-1 if g in S else K[g]-1 for g in range(a)}
    sup={h:M[h]-1 for h in S}
    assert min(dem.values())>=0 and min(cap.values())>=0
    assert sum(sup.values())-sum(dem.values())==T*(a+b-2)-3*(a*b-R)
    slacks=[]
    for hsize in range(l+1 if allcuts else min(l,2)+1):
        for H in map(set,combinations(sorted(S),hsize)):
            need=sum(max(0,dem[g]-(len(H)-(g in H))*cap[g]) for g in range(a))
            slacks.append(sum(sup[h] for h in S-H)-need)
    if min(slacks)<0:
        return min(slacks), (M,K,kp,anchor,dem,cap)
    return min(slacks),None
if __name__=='__main__':
    hits=[]
    for b in range(4,21):
        a=4;L=a+b-2
        for c in range((L//3+1)*3,(a-1)*(b-1),3):
            R=(a*b*c+L+c-1)//(L+c)
            if 3*R!=5*c: continue
            res=[block(a,b,c,R,5,j,j*5)[0] for j in range(c//3)]
            print(a,b,c,R,res)
            assert min(res)>=0
            hits.append((a,b,c))
    assert hits==[(4,12,15),(4,14,18),(4,16,21),(4,18,24),(4,20,27)]
    print('PASS',len(hits),'formats',sum(c//3 for a,b,c in hits),'blocks')
