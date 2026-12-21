#!/usr/bin/env python3
"""Shape audit only, using the pinned old numerical trace without running Lean."""
from pathlib import Path
import hashlib,json,sys
p=Path(sys.argv[1]); h=hashlib.sha256(p.read_bytes()).hexdigest()
assert h=="9f58abbfca72de18758da3e50100cb1c971ec89e66f18aa98319c1d9a44c9830"
t={}
for s in p.open():
 if s.startswith("kernel "): kind,j=s.split()[1:]; t[kind,int(j)]={}
 if s.startswith(("mat input ","mat basis ")):
  a=s.split(maxsplit=4);t[kind,int(j)][a[1]]=(int(a[2]),int(a[3]))
out={}
for kind,max_n in (("pairs",1),("slice",375),("window",61)):
 u=[]
 for i in range(max_n):
  m,n=t[kind,i]["input"]; N,f=t[kind,i]["basis"];assert n==N
  assert 0<=n-f<=m
  u.append((m,n,f,n-f))
 out[kind]={
   "count":max_n,"rows_all_pivots":sum(m==r for m,n,f,r in u),
   "old_AN":sum(m*f for m,n,f,r in u),
   "selected_relation":sum(r*f for m,n,f,r in u),
   "saved_row_checks":sum((m-r)*f for m,n,f,r in u),
   "separate_square_selected_products":sum(r*r for m,n,f,r in u),
   "full_normalized_left_outputs":sum(r*n for m,n,f,r in u)}
print(json.dumps({"status":"archive shape comparison; neither Lean proof nor timing forecast","trace_sha256":h,**out},indent=2))
