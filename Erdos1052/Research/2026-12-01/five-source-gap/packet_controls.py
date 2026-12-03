#!/usr/bin/env python3
from audit import logfloor

def main():
    checks=0; strong=0
    for B in range(1,65):
        C=5**B+1
        D=0
        for H in range(1,65):
            if H>1: D+=logfloor(2*C*2**(H-1),5)
            N=C*2**H*5**D
            # 4 log_5(N) < 4 B H + H^2+7H-2
            assert N**4 < 5**(4*B*H+H*H+7*H-2)
            checks+=1
            if 4*B>=H*H+7*H-2:
                assert N<5**(B*(H+1))
                strong+=1
    print('EXACT_PACKET_EXPONENT_BOUND_CONTROLS_ACCEPTED', checks, 'inequalities;',strong,'large-B thresholds')
if __name__=='__main__':main()
