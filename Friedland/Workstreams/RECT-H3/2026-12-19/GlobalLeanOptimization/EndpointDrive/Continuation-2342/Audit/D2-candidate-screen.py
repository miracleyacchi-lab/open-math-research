#!/usr/bin/env python3
"""Finite starting list only. No Scope or GridSpan conclusion."""
def R(a,b,c):
    L=a+b-2
    return (a*b*c+L+c-1)//(L+c)
def cap_full(a,b,c):
    return c+1 >= (a-1)*(b-1) or R(a,b,c+1)!=R(a,b,c)
def oddgate(a,b,c,r):
    if not a<=b or c%2==0: return False
    return any(t*(c//2)+u<=r and 2*a*b<=2*r+t*(a+b-2) and (a-u)*(b-u)<=r-u
               for t in range(3,a+1,2) for u in range(a+1))
for a in range(4,9):
    q=[]; left=[]
    for b in range(a,2*a*a-a+1):
      L=a+b-2
      for c in range(b+1,(a-1)*(b-1)):
        r=R(a,b,c); E=a*b-r
        if E != L+2: continue
        h=r-c; sg=r*L-E*c
        if (L>=8 and max(h,0)*(L%2)<=max(sg,0)): continue
        if not cap_full(a,b,c): continue
        q.append((a,b,c,r))
        if a+b>=19 and (a+b)%2==1 and b>=(a+b)//2+2 and a>=5: continue
        if any(oddgate(x,y,z,r) for x,y,z in [(a,b,c),(a,c,b),(b,c,a)]): continue
        left.append((a,b,c,r))
    print(a,len(q),len(left),left)
