from fractions import Fraction as F
from math import floor
tot=0
for t in range(14,24):
    L=4*t+(2*t-3)//3+1
    k=(t+1)//2-1;P0=k*(k-1)//2-1
    worst=None
    for d in range(t*t//4-1,t*t//2-1):
        xi=F(t)-F(d,t-1)
        for q in range(1,t-1):
            l=(t+q+1)//2;Q=max(P0,l*(l-1)//2-d//2-1)
            A=F(1,2)-F(q,2*Q)
            lb=A*L-F(5,4)*xi-2-5*xi/L+F(q*(2*t-q-1)-d-1,2*Q)
            assert A>0 and lb>0
            worst=lb if worst is None else min(worst,lb)
            tot+=1
    print("t",t,"L0",L,"floor minimum M-u",floor(worst),"exact",worst)
print("coefficient triples:",tot)
