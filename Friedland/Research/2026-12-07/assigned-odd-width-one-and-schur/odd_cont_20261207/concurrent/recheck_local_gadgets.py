"""Independent original-equation check of concurrent private-group gadgets.

The concurrent proof's rational strip formulas are not used to build
these matrices. This verifies their essential nonzero augmented-rank
claims directly on actual factors in the private two-by-two tail space.
"""
from pathlib import Path
import json,sys
import numpy as np
import sympy as S

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify_schur import literal_rows

a=5;m=4;h=2
lam=[0,1,2,3,4];mu=[0,2,5,9,4]
U=[[0,0],[1,0],[0,1],[0,0],[0,0]]
V=[[0,0],[0,0],[0,0],[1,0],[0,1]]
pure=[(np.eye(a,dtype=np.int64)[j],np.array([1,lam[j]]+U[j]),
       np.array([1,mu[j]]+V[j])) for j in range(a)]
base=np.array([row for f in pure for row in literal_rows(*f,a,m,True,range(m))])
records=[]
for name,group,ref,y,z in [
 ('anchor',[0,2,4],0,[0,0,1,0],[0,0,1,1]),
 ('nonanchor',[1,2,3],1,[0,0,1,0],[0,0,1,1]),
 ('quadruple',[1,2,3,4],None,[0,0,1,0],[0,0,1,0])]:
 x=np.zeros(a,dtype=np.int64);x[group]=1
 head=np.array(literal_rows(x,np.array(y),np.array(z),a,m,False,range(2)))
 R=np.concatenate((base,head),axis=0)
 border=[(i*m+j)*m+k for i in group for j in range(m) for k in range(m) if j<2 or k<2]
 M=S.Matrix(R[:,border].tolist())
 pure_rank=S.Matrix(base[:,border].tolist()).rank()
 border_rank=M.rank()
 assert pure_rank==len(border)-len(group)
 assert border_rank==len(border)
 row=dict(name=name,group=group,variables=len(border),pure_rank=pure_rank,
          border_rank=border_rank,actual_border_matrix=[[int(z) for z in rr] for rr in M.tolist()])
 if ref is not None:
  F=np.zeros((a,m,m),dtype=np.int64)
  F[2,3,2]=1;F[2,3,3]=-1;F[ref,3,2]=-1;F[ref,3,3]=1
  core_rows=np.array(literal_rows(x,np.array(y),np.array(z),a,m,True,range(2,4)))
  assert not np.any(core_rows@F.reshape(-1))
  rhs=S.Matrix((R@F.reshape(-1)).tolist())
  augmented=M.row_join(rhs).rank()
  assert augmented==len(border)+1
  row.update(augmented_rank=augmented,detector_column=[int(z) for z in rhs])
 records.append(row)
 print(json.dumps({k:v for k,v in row.items() if k not in ('actual_border_matrix','detector_column')}),flush=True)
(HERE/'local_gadget_results.json').write_text(json.dumps(records,indent=2)+'\n')
print('CONCURRENT_PRIVATE_GADGETS_LITERAL_PASS',len(records),flush=True)
