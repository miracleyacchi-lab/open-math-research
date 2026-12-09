#!/usr/bin/env python3
"""Independent exact rational regression: no H7 five packet for b4; not an H2 solver."""
from fractions import Fraction as F
import json

f_min_general=F(23,24)
max_F_seven=F(128,125)/f_min_general
assert max_F_seven==F(3072,2875)<F(8,7)

f_min_b4=F(623,624)
max_F_b4=F(128,125)/f_min_b4
assert max_F_b4==F(79872,77875)<F(20,19)

max_f_for_leaf19=F(128,125)/F(20,19)
assert max_f_for_leaf19==F(608,625)
mu0_lower=F(14999,15000)
muplus_lower=F(26,25)*mu0_lower
assert mu0_lower>max_f_for_leaf19
assert muplus_lower>max_f_for_leaf19
assert sum((F(1,625**t) for t in range(1,15)),F(0))<F(1,624)
assert sum((F(1,25**t) for t in range(3,13)),F(0))<F(1,15000)

# Exact b4 source packet, with its ordinary descent, reserves leaf79.
assert 313+1==2*157 and 157+1==2*79 and 79+1==16*5
assert 13+1==2*7 and 7+1==8

mincharge={}
for k in range(1,25):
    h2=12*k-1
    h4=6+12*k
    def min_x(h):
        x=1
        while 5**x<2**h:x+=1
        assert (x==1 or 5**(x-1)<2**h) and 2**h<=5**x
        return x
    mincharge[k]={'e2v_min_Y':h2,'e2v_min_X':min_x(h2),
                  'e4v_min_Y':h4,'e4v_min_X':min_x(h4)}
assert mincharge[1]=={'e2v_min_Y':11,'e2v_min_X':5,'e4v_min_Y':18,'e4v_min_X':8}
assert mincharge[2]['e2v_min_X']==10
assert 5**5>2**11 and 5**5<2**12
assert 5**8>2**18 and 5**7<2**18
assert 5**2<=3*9<5**3

print(json.dumps({'status':'PASS',
 'scope':'exact rational controls only; all-size proof is B4_HEIGHT7_EXCLUSION.md',
 'seven_leaf7_abundance_upper':str(max_F_seven),
 'b4_leaf19_abundance_upper':str(max_F_b4),
 'f_upper_required_by_19':str(max_f_for_leaf19),
 'mu0_lower':str(mu0_lower),
 'muplus_lower':str(muplus_lower),
 'b2_H7_max_packets':1,'b4_H7_max_packets':0,
 'mincharges_k1_to_24':mincharge},indent=2,sort_keys=True))
