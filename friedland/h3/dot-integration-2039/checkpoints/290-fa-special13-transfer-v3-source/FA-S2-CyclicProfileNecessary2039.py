#!/usr/bin/env python3
"""Exact min-cost necessary gate over ALL admissible cyclic integer
owner-size profiles, not just original floor balanced arrangement.
Only the 13 previous global signed-infeasible method rows. No rank,
no true FA nonhit, no proof that a surviving profile can be realized.
Ordinary actual reverse path requires M_i<=b and b-M_g<=M_i for
ALL g,i, hence min M_i>=ceil(b/2). Fixed pair M_i+M_prev<=c.
For any direct signed seat plan, sent D_g>=0, D_g>=X_g=K_g ell_g-N_g,
and sum(D_g-X_g)=sigma. Necessarily sum max(0,-X_g)<=sigma.
Compute exact minimum using first vertex fixed and prefix-sum DP.
"""
from pathlib import Path
import json,hashlib
W=Path(__file__).resolve().parent;P=W.parent/'h3-dot-fa-window'/'FA-S2flex-0-53-left.json'
rows=[z for z in json.loads(P.read_text()) if z['status']=='global_infeasible'];assert len(rows)==13
out=[]
for z in rows:
 a,b,c,r=z['v'][:4];L=a+b-2;E=a*b-r;sig=r*L-c*E
 m0=(b+1)//2;ex=r-a*m0
 if ex<0:out.append(dict(key=[a,b,c,r],sig=sig,minCost=None,reason='no owner-size profile'));continue
 m1=min(b,m0+ex)
 def cost(g,p):return max(0,r-g-p-(b-g)*(c-g-p))
 best=None;profile=None
 for first in range(m0,m1+1):
  # key=(used excess,current M), value=(cost,path). Last->first closure separate.
  states={(first-m0,first):(0,(first,))}
  for pos in range(1,a):
   nxt={}
   for (used,last),(v,seq) in states.items():
    for g in range(m0,min(m1,m0+ex-used,c-last)+1):
     s=used+g-m0
     if s+(a-pos-1)*(m1-m0)<ex:continue
     if pos==a-1 and (s!=ex or g+first>c):continue
     val=v+cost(g,last);key=(s,g)
     old=nxt.get(key)
     if old is None or val<old[0]:nxt[key]=(val,seq+(g,))
   states=nxt
  for (used,last),(v,seq) in states.items():
   if used!=ex or last+first>c:continue
   val=v+cost(first,last)
   if best is None or val<best:best=val;profile=seq
 if profile is not None:
  assert sum(profile)==r and min(profile)>=m0 and max(profile)<=b and all(profile[i]+profile[(i-1)%a]<=c for i in range(a))
  assert best==sum(cost(profile[i],profile[(i-1)%a]) for i in range(a))
  S=sum(profile[i]*(profile[i]+profile[(i+1)%a]-b) for i in range(a))
  X=sum((b-profile[i])*(c-profile[i]-profile[(i-1)%a])-(r-profile[i]-profile[(i-1)%a]) for i in range(a))
  assert S-X==sig
 out.append(dict(key=[a,b,c,r],sig=sig,minCost=best,profile=profile,balancedCost=z['deficit'],necessary=best is not None and best<=sig))
print(json.dumps(out,indent=2))
(W/'FA-S2-CyclicProfileNecessary-13.json').write_text(json.dumps(dict(status='exact arithmetic necessary method gate only, no geometric rank',inputSHA=hashlib.sha256(P.read_bytes()).hexdigest(),rows=out),separators=(',',':'))+'\n')
