from check_kahn_simultaneous_resonance import *

# For a circulant inverse, every circuit point is equivalent under a cyclic permutation.
def run(n,p):
 tested=0;stationary=0;new=0;found=None;rankone=0;notcovered=0
 for v in product(range(1,p),repeat=n-2):
  row=(0,1)+v
  V=[[row[(j-i)%n] for j in range(n)] for i in range(n)]
  if rank(V,p)<n:continue
  tested+=1
  sig,R,D,old=local(V,0,p)
  if not sig or any(old.values()):continue
  stationary+=1
  # Does any pair of columns become proportional outside its two rows?
  simple=any(rank([[V[k][i],V[k][j]] for k in range(n) if k not in (i,j)],p)==1 for i,j in combinations(range(n),2))
  if simple:rankone+=1
  ids=[(a,b) for a,b in product(range(n),repeat=2) if a!=b]
  # Circulant symmetry: each row of the correction matrix is the rotated point-zero data.
  Q=[[R[((a-j)%n,(b-j)%n)] for a,b in ids]+[D[((a-j)%n,(b-j)%n)] for a,b in ids] for j in range(n)]
  r=rank(Q,p);aug=rank([r0+[sig] for r0 in Q],p)
  if r==aug:
   new+=1
   if not simple and found is None:found=(row,sig,r,aug)
  else:notcovered+=1
 print('circulant',n,p,'invertible',tested,'stationary',stationary,'pair-cancellation',rankone,'new covered',new,'uncovered',notcovered,'example',found,flush=True)
if __name__=='__main__':run(5,5);run(6,7)
