# Independent exhaustive incidence and integer rational threshold checks.
from itertools import product
from math import comb
import json
n=0; thresholds=0; near_band=0
for r in range(1,9):
    for bits in product((0,1),repeat=r):
        k=sum(bits); pairs=sum(bits[i]*bits[j] for i in range(r) for j in range(i+1,r))
        assert k<=bool(k)+pairs;n+=1
for q in range(1,151):
    for p in range(1,q+1):
        r=q//p+1; g=r*p-q; t=comb(r,2)
        # eta=g/(8q), eps=g/(8qt), exact cleared inequality.
        assert (8*q+g)**2*q < r*p*(8*q)**2
        thresholds+=1
        # The same inequality with epsilon expressed using the pair count.
        assert (8*q+g)*(8*q*t+g*t)*q < r*p*(8*q)*(8*q*t)
        near_band+=1
print(json.dumps({'incidence_vectors':n,'integer_thresholds':thresholds,'pair_count_thresholds':near_band},sort_keys=True))
