"""Exact exhaustive arithmetic and cuts for the only finite branch in G59-R."""
from itertools import combinations
def cuts(a,b,c,R,T,v):
    M=[R//a+(h<R%a) for h in range(a)]
    K=[b-m for m in M]
    ans=[]
    for j in range(c//v):
        A={(j*T+i)%a for i in range(T)}
        D=[max(0,(v-(g in A))*K[g]-(T-(g in A))) for g in range(a)]
        slack=[]
        for x in range(T+1):
            for H in map(set,combinations(A,x)):
                lhs=sum(max(0,D[g]-(x-(g in H))*(K[g]-1)) for g in range(a))
                rhs=sum(M[h]-1 for h in A-H)
                slack.append(rhs-lhs)
        ans.append(min(slack))
        assert min(slack)>=0
    return ans
hits=[]
for v in (3,4):
    T=2*v-1
    for a in range(T,(5*v-3)//(v-2)+1):
        for b in range(a,((3*v-T)*a+2*T+v-1)//T+1):
            L=a+b-2
            for c in range((L//v+1)*v,(a-1)*(b-1),v):
                R=(a*b*c+L+c-1)//(L+c)
                E=a*b-R
                if R*v!=T*c or E>=3*a:continue
                hit=(a,b,c,R,E);hits.append(hit)
                s=cuts(a,b,c,R,T,v)
                print(hit,"block minimum cut slacks",s)
assert hits==[(6,6,12,20,16),(6,7,15,25,17),(7,7,18,30,19),(9,9,33,55,26)]
print("PASS",len(hits),"formats",sum(c//3 for a,b,c,R,E in hits),"blocks",sum(c//3*32 for a,b,c,R,E in hits),"cuts")
