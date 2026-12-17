#!/usr/bin/env python3
"""Exact scalar enumeration only. No donor-mask construction or search."""
import json
from pathlib import Path
out=[]; old=[]
for a in range(25,48):
    for b in range(a,4*a):
        L=a+b-2
        for t in range(5,L-5):
            if t*(t+a+3)<=2*(a-7)*L:continue
            c=L+t; E=a*b*L//(L+c)
            u=max(j for j in range(a) if j*(L-j+1)<=E)
            if E<=u*L:continue
            r=a*b-E
            M=[(i+1)*r//a-i*r//a for i in range(a)]
            if not all(0<m<b and b<=2*m for m in M):continue
            K=[b-m for m in M]
            D=[M[i]+M[(i+1)%a]-b for i in range(a)]
            Es=[c-M[g]-M[g-1] for g in range(a)]
            room=[Es[g]>=M[g-2]+M[g-3] and K[g]>max(D[g-2],D[g-3]) for g in range(a)]
            demand=[Es[g]*K[g]-r+M[g]+M[g-1] <= M[g-2]*D[g-2] for g in range(a)]
            if not all(demand):continue
            if all(room):old.append((a,b,c,r))
            if all(Es[g]>=max(M[g-2],M[g-3]) and D[g-2]<K[g]
                   and (Es[g]>=M[g-2]+M[g-3] or D[g-2]+2<=K[g]) for g in range(a)):
                out.append((a,b,c,r))
new=sorted(set(out)-set(old))
assert len(out)==len(set(out)) and len(old)==len(set(old))==167 and set(old)<=set(out)
for name,data in [('accepted',out),('previous',old),('additional',new)]:
    Path(name+'.json').write_text(json.dumps(data,separators=(',',':'))+'\n')
print('accepted',len(out),'previous',len(old),'additional',len(new))
print('uniform',sum(r%a==0 for a,b,c,r in out),'nonuniform',sum(r%a!=0 for a,b,c,r in out))
