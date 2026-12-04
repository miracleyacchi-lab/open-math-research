"""Exact support-count arithmetic for the cyclic cut."""
import itertools
from collections import Counter
count=0
for b in range(2,13):
    for H in range(1,b+1):
        holes=[{(j+h)%b for h in range(H)} for j in range(b)]
        for t in range(1,b+1):
            best=min(sum(not(set(s)&h) for h in holes) for s in itertools.combinations(range(b),t))
            assert best==max(0,b-t*H)
            count+=1
print('cyclic support optimum',count)
a,b,c,d,Q=6,6,8,2,4
S=2; C=(a-S)*(c-d-S)-(d-1)*S
D=b*c-d*(a+b+c-2)
assert C==14 and Q*(a+b+c-2)==a*D
opposite=[(0,3),(1,4),(2,5)]
for ass in itertools.product(opposite,repeat=Q):
    counts=Counter(ass)
    loss=sum(max(0,Q*len(J)+counts[J]*(a+c-2)-len(J)*C) for J in opposite)
    assert loss>=4
print('opposite support tuples',3**4,'uniform upper bound',a*D-4)
