from itertools import permutations
from collections import Counter
from math import ceil

# General uniform sufficient conditions proved in the note. Integer only.
def match(a,b,c,r):
    if r%b:return False
    m=r//b;q=a-m
    if q<1 or m<1 or m>c:return False
    if r*(a+b+c-2)<a*b*c:return False
    if m==1:return q*(c-1)<=b-1
    if q<2:return False
    t=(m+q-3)//(q-1);x=t*(q-1)-(m-1)
    return t<b and c>=(t+1)*m and (x==0 or b>=2*t+x)

def floorbound(a,b,c,r):
    if r%b:return False
    m=r//b;q=a-m
    if q<1 or m<1 or m>c:return False
    beta=q*(c-m)-(b-1)*m-m*(m-1)
    return any(m*max(0,t*(q-1)-(m-1))+max(0,beta-m*(t*(q-1)-(m-1)))==0 for t in range(min(b-1,c//m-1)+1))

C=Counter(); examples=[]; outside=[]
for a in range(5,21):
    for b in range(a,41):
        for c in range(b,(a-1)*(b-1)+1):
            S=a+b+c-2;r=(a*b*c+S-1)//S; C['all']+=1
            old=False; bound=False; matched=False
            for u,v,w in set(permutations((a,b,c))):
                if r%v:continue
                m=r//v;q=u-m
                if q<1 or m<1:continue
                old|=v>=3 and ((m<=q and w>=2*m) or (m<=2*(q-1) and w>=3*m))
                bound|=floorbound(u,v,w,r)
                matched|=match(u,v,w,r)
            if r%b==0:
                C['sorted_middle_divides']+=1
                assert match(a,b,c,r),(a,b,c,r)
            C['old']+=old;C['bound']+=bound;C['matched']+=matched;C['union']+=old or bound or matched
            C['new_after_old_bound']+=matched and not(old or bound)
            C['perfect_new_after_old_bound']+=matched and not(old or bound) and r*S==a*b*c
            if matched and not(old or bound) and r*S==a*b*c and len(examples)<12:examples.append((a,b,c,r))
            if not(old or bound or matched) and r*S==a*b*c and len(outside)<10:outside.append((a,b,c,r))
print(dict(C));print('perfect additional',examples);print('perfect not covered by these tests',outside)
