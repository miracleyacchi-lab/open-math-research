#!/usr/bin/env python3
"""Independent affine-numerator method, enumerating subsets of cut positions."""
import json, sys

def v5(n):
    t=0
    while n%5**(t+1)==0:t+=1
    return t

def brute(C,H):
    if H==0:return 0,1
    best=0
    # Each composition corresponds to a subset of internal cut positions.
    for mask in range(1<<(H-1)):
        W,S=0,0
        for j in range(H):
            if j==0 or mask&(1<<(j-1)):
                S+=2**j*5**W
                Wnew=v5(1+C*S)
                assert Wnew>=W
                W=Wnew
        best=max(best,W)
    return best,1<<(H-1)

def main():
    d=json.load(open(sys.argv[1])); count=0
    for row in d:
        C=5**row['b']+1
        for H,expected in enumerate(row['max_W']):
            m,n=brute(C,H)
            assert m==expected and n==row['composition_counts'][H]
            count+=n
        for r in row['rows']:
            assert r['e_upper']==r['X']+row['W0']+row['max_W'][r['H_packet']]
            assert 2**r['H5']<5**r['X']<2**(r['H5']+1)
    print('INDEPENDENT_FULL_CHAIN_BUDGET_ACCEPTED', count,'compositions (including empty)')
if __name__=='__main__':main()
