from pathlib import Path
import sys,json
from crossed35 import cols,solve

def tree(X):
 if len(X)==1:return '.leaf '+hex(X[0])
 return '.fork ('+tree(X[::2])+') ('+tree(X[1::2])+')'
def code(X,w):
 return hex(sum(x<<(w*i) for i,x in enumerate(X)))

def run(a,b,c):
 name=f'Crossed{a}_{b}_{c}';ns='RectangularH3.Binary.Cluster.'+name
 pts=json.loads(Path(name+'.json').read_text())
 r=(a*b*c+a+b+c-3)//(a+b+c-2);n=a*b*c;k=a+b+c
 assert len(pts)==r
 X,Y,Z,D=zip(*pts)
 E=[(i,j) for i in range(r) for j in range(r) if i!=j and X[i]==X[j]]
 m=len(E); C=list(cols(a,b,c,pts));h=len(C)
 assert h==r*k+m
 B=solve(n,C,True);assert len(B)==n
 resp=[0]*h
 for j,z in enumerate(B):
  result=0
  while z:
   t=(z&-z).bit_length()-1;z^=1<<t;resp[t]|=1<<j;result^=C[t]
  assert result==1<<j
 print('right inverse verified',n,h,r,m,flush=True)
 values=[code(X,a),code(Y,b),code(Z,c)]
 files=[]
 for label,start,end in zip('uvw',(0,a,a+b),(a,a+b,k)):
  v=[resp[k*i+j] for i in range(r) for j in range(start,end)]
  mod=name+label.upper()
  Path(mod+'.lean').write_text('import CollisionWord35\nnamespace '+ns+'\nset_option maxRecDepth 16384\nset_option maxHeartbeats 64000000\ndef '+label+' : FastBinary.Tree :=\n  '+tree(v)+'\nend '+ns+'\n')
  files.append(mod);values.append(label)
 extra=['⟨'+',\n   '.join(values)+'⟩',code(D,a),tree([i for i,j in E]),tree([j for i,j in E]),code([D[i]^D[j] for i,j in E],a),code([Y[i] for i,j in E],b),code([Z[j] for i,j in E],c),tree(resp[r*k:])]
 Path(name+'Data.lean').write_text(''.join('import '+k+'\n' for k in files)+'namespace '+ns+'\nset_option maxRecDepth 16384\nset_option maxHeartbeats 64000000\nset_option exponentiation.threshold 8192\ndef data : Extra :=\n  ⟨'+',\n   '.join(extra)+'⟩\n\ntheorem link : checkRange (anchor data '+f'{a} {b} {c} {r}) {m}=true := by rfl\n#print axioms link\nend '+ns+'\n')
 files.append(name+'Data')
 Path(name+'Test.lean').write_text(f'''import {name}Data
namespace {ns}
set_option maxRecDepth 16384
set_option maxHeartbeats 64000000
set_option exponentiation.threshold 8192
theorem row0_0 : test data {a} {b} {c} {r} {m} 0 0=true := by rfl
#print axioms row0_0
end {ns}
''')
 Path(name+'.files').write_text(' '.join(files)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
