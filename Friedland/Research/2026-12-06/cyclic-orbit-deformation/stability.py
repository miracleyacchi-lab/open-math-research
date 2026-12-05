"""Audit characteristic-zero base rank stability for all executed first-order witnesses."""
import re, ast
from pathlib import Path
from verify import *
from sympy.polys.matrices import DomainMatrix
from sympy import ZZ
n=0;cases=0
for line in Path(__file__).with_name('verify.log').read_text().splitlines():
 if not line.startswith('case '):continue
 m=re.search(r'case (\([^)]*\)) r (\d+) p (\d+).*steps (\[[^]]*\])',line);assert m
 dims=ast.literal_eval(m[1]);r=int(m[2]);p=int(m[3]);steps=ast.literal_eval(m[4]);weights=[np.arange(k)*h for k,h in zip(dims,steps)]
 G,Bs,Ks,Ls=data(dims,r,weights,p)
 for B,K in zip(Bs,Ks):
  # Exact rank in Q, independent of finite-field elimination.
  A=DomainMatrix.from_Matrix(sp.Matrix(B.tolist())).convert_to(ZZ)
  assert A.rank()==B.shape[1]-len(K),(dims,p,B)
  n+=1
 cases+=1
print('characteristic-zero rank comparisons:',n,'blocks in',cases,'configurations; PASS')
