import numpy as N
u=[9,10,3,8,7,0,11];v=[3,2,6,4,1,5,9];b=[7,0,2];c=[9,2,7,1];p=131
M=N.zeros((84,86),dtype='int64')
for s in range(84):
 i=s//12;j=s//4%3;k=s%4
 M[s,[i,7+13*j+(u[i]+c[k])%13,46+10*k+(v[i]+b[j])%10]]=1
C=N.concatenate((M,N.eye(84,dtype='int64')),axis=1);is_=[],[]
piv=[]
for j in range(86):
 h=len(piv)
 rs=N.flatnonzero(C[h:,j])
 if not len(rs):continue
 k=int(rs[0])+h
 C[[h,k]]=C[[k,h]]
 C[h]=C[h]*pow(int(C[h,j]),-1,p)%p
 q=C[:,j].copy();q[h]=0
 C=(C-q[:,None]*C[h])%p
 piv.append(j)
 if len(piv)==84:break
R=N.zeros((86,84),dtype='int64');R[piv]=C[:,86:]
assert N.array_equal(M@R%p,N.eye(84,dtype='int64'))
def trie(r):
 if len(r)==1:return f'.leaf {hex(r[0])}'
 return f'.fork ({trie(r[::2])}) ({trie(r[1::2])})'

print('''import Packed3BigCore
import KernelBool
namespace RectangularH3.Seven39Orbit.Num
open Packed3Big (Tree verifyRange verifyRange_at)
def u (k : Nat) := ([9,10,3,8,7,0,11] : List Nat)[k]?.getD 0
def v (k : Nat) := ([3,2,6,4,1,5,9] : List Nat)[k]?.getD 0
def bExp (k : Nat) := ([7,0,2] : List Nat)[k]?.getD 0
def cExp (k : Nat) := ([9,2,7,1] : List Nat)[k]?.getD 0
def acol (r : Nat) := r/12
def bcol (r : Nat) := 7+13*(r/4%3)+(u (r/12)+cExp (r%4))%13
def ccol (r : Nat) := 46+10*(r%4)+(v (r/12)+bExp (r/4%3))%10
set_option maxRecDepth 16384
set_option maxHeartbeats 96000000
''')
encoded=[sum(int(t)<<(8*k) for k,t in enumerate(rr)) for rr in R]
print('def inverseWords : Tree := '+trie(encoded))
print('''
def octet (k j : Nat) : Nat := (inverseWords.at k >>> (8*j)) % 256
def good (i j : Nat) : Bool :=
  (octet (acol i) j+octet (bcol i) j+octet (ccol i) j)%131 ==
    (if i=j then 1 else 0)
def goodBlock (start count : Nat) : Bool :=
  verifyRange (fun k => verifyRange (good (start+k)) 84) count
theorem good_at {s n i j : Nat} (h : goodBlock s n=true)
    (hi : s≤i) (hir : i<s+n) (hj : j<84) : good i j=true := by
  have hp := verifyRange_at
    (P:=fun k => verifyRange (good (s+k)) 84) h (i:=i-s) (by omega)
  rw [Nat.add_sub_of_le hi] at hp
  exact verifyRange_at hp hj
''')
for i in range(0,84,7):print(f'theorem checked{i} : goodBlock {i} 7=true := by kernel_bool_refl')
print('theorem all_good {i j : Nat} (hi : i < 84) (hj : j < 84) : good i j=true := by')
for i in range(0,77,7):
 print(f'  by_cases h{i} : i<{i+7}')
 print(f'  · exact good_at checked{i} (by omega) h{i} hj')
print('''  exact good_at checked77 (by omega) (by omega) hj
#print axioms all_good
end RectangularH3.Seven39Orbit.Num''')
