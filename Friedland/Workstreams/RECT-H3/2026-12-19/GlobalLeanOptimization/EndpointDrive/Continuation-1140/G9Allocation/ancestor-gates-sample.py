#!/usr/bin/env python3
"""Exact bounded arithmetic witnesses for *two* P37 ancestor gates only.
Definitions translated from PencilOddGate2320.lean and PencilMatchingGate2342.lean.
Not a Lean verification or complete P37 membership test."""
import csv,sys

def cover(a,b,c,r):
    return [[(t,u) for t in range(3,x+1,2) for u in range(x+1)
             if x<=y and z%2==1 and z//2*t+u<=r and
             2*x*y<=2*r+t*(x+y-2) and (x-u)*(y-u)<=r-u]
            for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]]

def mixed(a,b,c,r):
    return [[(t,u) for t in range(3,x+1,2) for u in range(x//2+1)
             if x<=y and z>=3 and z%2==1 and (z-3)//2*t+3*u<=r and
             2*x*y<=2*r+t*(x+y-2) and x*y<=r+u*(x+y-2)]
            for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]]

wr=csv.writer(sys.stdout,delimiter="\t",lineterminator="\n")
wr.writerow(["a","b","c","r","OddGate2320_by_axes","MixedThreeGate2342_by_axes"])
for p in [(13,101,117,671),(13,107,124,713),(9,37,45,169)]:
    wr.writerow([*p,cover(*p),mixed(*p)])
