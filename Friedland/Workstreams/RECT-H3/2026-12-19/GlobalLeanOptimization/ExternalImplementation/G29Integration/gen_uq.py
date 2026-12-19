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
 V=L.astype(np.float64)@U.astype(np.float64)
 assert np.array_equal(V,np.rint(V)) and V.max()<2**31
 assert np.array_equal(V.astype(np.int64)%1009,P[E])
 assert not np.triu(L,1).any() and not np.tril(U[:,:n],-1).any()
 assert np.all(np.diag(L)==1) and np.all(np.diag(U[:,:n]) > 0)
 q=known['sides'][str(k)]['q']; assert q[-1]==1 and not np.any(U @ q % 1009)

 start,stop=map(int,sys.argv[4:6]);ns=f'G29UKernel{k}_{start}_{stop}'
 assert 0<=start<stop<=n
 print('import Mathlib.Data.Nat.Basic');print(f'namespace {ns}')
 print('set_option maxRecDepth 22000\nset_option maxHeartbeats 6000000')
 print('def q : List Nat := ['+','.join(str(int(x)) for x in q)+']')
 def pck(seq):return '0x'+format(sum(int(x)<<(31*t) for t,x in enumerate(seq)),'x')
 for a in range(start,stop,128):
  b=min(a+128,stop); UT=U[a:b,:].T
  m=U[a:b,:] @ np.array(q,dtype=np.int64)
  assert not np.any(m%1009) and m.max()<2**31
  print(f'def Ucol{a} : List Nat := ['+','.join(pck(x) for x in UT)+']')
  print(f'theorem dot{a} : (q.zip Ucol{a}).foldl (fun acc p => acc + p.1 * p.2) 0 = 1009 * {pck(m//1009)} := by decide +kernel')
  print(f'#print axioms dot{a}')
 print(f'end {ns}')
