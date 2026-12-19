import sys, json, importlib.util
from pathlib import Path
import numpy as np
p=Path(sys.argv[1]);s=importlib.util.spec_from_file_location('g29',p/'g29_25_47_75.py')
g=importlib.util.module_from_spec(s);s.loader.exec_module(g)
js=json.loads((p/'g29_25_47_75_light.json').read_text())
r=g.rows((0,1)); A,_=g.mat(r,(0,1),*g.values(1))
ids=set(js['blocks']['0,1']['cols']); n=1103
known=json.loads(Path(sys.argv[2]).read_text())
for k in [int(sys.argv[3])]:
 i=[j for j,x in enumerate(r) if j in ids and x[2]==(k,)]
 P=A[i,k*(n+1):(k+1)*(n+1)]; U=P.copy(); L=np.eye(n,dtype=np.int64); E=np.arange(n)
 for j in range(n):
  t=j+int(np.flatnonzero(U[j:,j])[0])
  if t!=j:
   U[[j,t]]=U[[t,j]];L[[j,t],:j]=L[[t,j],:j];E[[j,t]]=E[[t,j]]
  f=U[j+1:,j]*pow(int(U[j,j]),-1,1009)%1009;L[j+1:,j]=f
  U[j+1:,j:]=(U[j+1:,j:]-f[:,None]*U[j:j+1,j:])%1009

 a,c,h,w=map(int,sys.argv[4:8]); assert 0<=a<a+h<=n and 0<=c<c+w<=n+1
 x=L[a:a+h,:];y=U[:,c:c+w];z=x@y
 d=P[E[a:a+h],c:c+w]
 assert np.array_equal(z%1009,d)
 assert np.all(z>=0) and np.all(z<2**31)
 name=f'G29PackedTile{k}_{a}_{c}_{h}_{w}'
 def enc(seq,b): return '0x'+format(sum(int(v)<<(b*j) for j,v in enumerate(seq)),'x')
 print('import Mathlib.Data.Nat.Basic');print(f'namespace {name}')
 print('set_option maxRecDepth 22000\nset_option maxHeartbeats 6000000')
 print('def left : List Nat := ['+','.join(enc(col,31*w) for col in x.T)+']')
 print('def right : List Nat := ['+','.join(enc(row,31) for row in y)+']')
 print(f'theorem exactTile : (left.zip right).foldl (fun acc p => acc + p.1 * p.2) 0 = {enc(d.ravel(),31)} + 1009 * {enc((z//1009).ravel(),31)} := by decide +kernel')
 print('#print axioms exactTile')
 print(f'end {name}')
