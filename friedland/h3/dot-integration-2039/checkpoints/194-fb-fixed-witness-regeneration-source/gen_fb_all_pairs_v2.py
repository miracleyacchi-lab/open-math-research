#!/usr/bin/env python3
"""Fixed original V.4 pair ledger -> actual Lean Nat/packed identities.
No new rank search, no native_decide. Each checked right inverse is frozen.
The full complex augmentation uses rank-one physical correction formula.
"""
import sys, json, hashlib
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parent
P=1009; B=1<<40; BM=1<<30; ABASE=1<<10
lp=ROOT/'v24_last3_original.json'; fp=ROOT/'v24_last3_fixed_inverse.npz'
assert hashlib.sha256(lp.read_bytes()).hexdigest()=='fbb98e75321760263c14ddcbe185b82a8ee16e3041beec1d52339dd483ab3858'
assert hashlib.sha256(fp.read_bytes()).hexdigest()=='ad9d7a7d05f9bcc7f1000550c9180b23724ec00be5ec95d22085779ce61966e7'
ledger=json.loads(lp.read_text())['results'];data=np.load(fp)
def pack(r,w):return sum(int(x)<<(w*i) for i,x in enumerate(r))
def fmt(vals):return '#[\n  '+',\n  '.join(hex(int(x)) for x in vals)+'\n]'
class Gen:
 def __init__(self,z):self.z=z;self.s=[];self.imports=[]
 def add(self,x):self.s.append(x+'\n')
 def arr(self,name,arr):self.add(f'def {name} : Array Nat := '+fmt(arr))
 def mat(self,name,mat,w=10):
  nr,nc=mat.shape;self.arr(name+'Data',[pack(row,w) for row in mat]);self.add(f'def {name} (i : Fin {nr}) (j : Fin {nc}) : Nat := radixDigit {1<<w} ({name}Data[i.val]!) j')
 def vec(self,name,vals):
  self.arr(name+'Data',vals);self.add(f'def {name} (i : Fin {len(vals)}) : Nat := {name}Data[i.val]!')
 def forall(self,name,rows,cols,expr,chunk=None):
  # expr(i,j) literal proposition. Split selected first index into checked intervals.
  a=lambda n:f'(i : Fin {n})'+('' if cols is None else f' (j : Fin {cols})')
  if chunk is None or rows<=chunk:
   self.add(f'theorem {name} : ∀ {a(rows)}, {expr("i","j")} := by decide +kernel');return
  pieces=[]
  for off in range(0,rows,chunk):
   ln=min(chunk,rows-off);nm=f'{name}Part{off}';sh=f'(⟨i.val+{off}, by omega⟩ : Fin {rows})';
   self.add(f'theorem {nm} : ∀ {a(ln)}, {expr(sh,"j")} := by decide +kernel');pieces.append((off,ln,nm))
  s=f'theorem {name} : ∀ {a(rows)}, {expr("i","j")} := by\n  intro i'+('' if cols is None else ' j')+'\n'; indent='  '
  for off,ln,nm in pieces:
   last=off+ln==rows
   if not last:s+=indent+f'by_cases hi{i_tag(off)} : i.val < {off+ln}\n'+indent+'· '
   else:s+=indent
   s+=f'let t : Fin {ln} := ⟨i.val-{off}, by omega⟩\n'
   ind=indent+('  ' if not last else '')
   s+=ind+f'have eq : (⟨t.val+{off}, by omega⟩ : Fin {rows}) = i := by\n'+ind+'  apply Fin.ext\n'+ind+'  dsimp [t]\n'+ind+'  omega\n'
   s+=ind+f'have hv := {nm} t'+('' if cols is None else ' j')+'\n'+ind+'rw [eq] at hv\n'+ind+'exact hv\n'
   if not last:s+=indent+'· '+('skip\n'+indent+'  ' if False else '');indent+='  ';s=s.rstrip()+'\n' # new branch next command indent
  # nested branch syntax cannot put a lone bullet on line, Lean allows it followed by indent
  self.add(s)
 def emb(self,name,vals,n):
  self.vec(name+'V',vals);k=len(vals)
  self.add(f'''theorem {name}Bound : ∀ i : Fin {k}, {name}V i < {n} := by decide +kernel
def {name}Fn (i : Fin {k}) : Fin {n} := ⟨{name}V i, {name}Bound i⟩
theorem {name}Inj : Function.Injective {name}Fn := by
  have h : ∀ i j : Fin {k}, {name}Fn i = {name}Fn j → i=j := by decide +kernel
  exact fun i j e => h i j e
def {name} : Fin {k} ↪ Fin {n} := ⟨{name}Fn,{name}Inj⟩''')
 def inv_full(self,name,A,C):
  n=A.shape[0];assert A.shape==C.shape==(n,n);D=A.astype(np.int64)@C.astype(np.int64);assert np.array_equal(D%P,np.eye(n,dtype=np.int64))
  self.mat(name+'A',A)
  self.vec(name+'PC',[pack(row,30) for row in C]);self.vec(name+'PD',[pack(row,30) for row in D]);
  self.forall(name+'capC',n,n,lambda i,j:f'radixDigit {BM} ({name}PC {i}) {j} ≤ 1023',16 if n>100 else None)
  self.forall(name+'capPC',n,None,lambda i,j:f'{name}PC {i} < {BM}^{n}',32 if n>100 else None)
  self.forall(name+'capPD',n,None,lambda i,j:f'{name}PD {i} < {BM}^{n}',32 if n>100 else None)
  self.forall(name+'residue',n,n,lambda i,j:f'radixDigit {BM} ({name}PD {i}) {j}%1009 = (if {i}={j} then 1 else 0)',8 if n>100 else None)
  self.forall(name+'test',n,None,lambda i,j:f'(∑ k : Fin {n}, {name}A {i} k * {name}PC k) = {name}PD {i}',4 if n>100 else None)
  self.add(f'''def {name}Inv : Matrix (Fin {n}) (Fin {n}) K := natZMatrix 1009 (fun i j => radixDigit {BM} ({name}PC i) j)
theorem {name}inverse : natZMatrix 1009 {name}A * {name}Inv = 1 :=
  radix_inverse_digits (p:=1009) {BM} 1023 1023 {name}A {name}PC {name}PD
    (by decide +kernel) (by decide +kernel) (fun _ _ => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 1024)))
    {name}capC {name}capPC {name}capPD {name}residue {name}test''')
 def inv(self,name,A,C):
  n=A.shape[0];assert A.shape==C.shape==(n,n)
  h=hashlib.sha256(A.astype('<i2').tobytes()+C.astype('<i2').tobytes()).hexdigest()
  # Accepted exact providers are keyed by their known original fixture pair/type.
  accepted={(19,'cbc6af629dba'):('FBCertPair04InvA','FBCertPair04','IAA','IAInv','IAinverse'),
            (20,'f88ccdbded29'):('FBCertPair04InvB','FBCertPair04','IBA','IBInv','IBinverse'),
            (57,'d1d378a85f1c'):('FBPivotA02','FBPivotA02','A',None,'inverse'),
           }
  key=(n,h[:12]);entry=accepted.get(key)
  # Pair02 B and residual exact source arrays correspond only to that fixed fixture.
  if self.z==2 and name=='IB':entry=('FBPivotB02','FBPivotB02','A',None,'inverse')
  if self.z==2 and name=='IM':entry=('FBRadixWitness02','FBRadixWitness02','A',None,'inverse')
  if entry:
   module,ns,aa,inv,thm=entry
   # Verify the accepted provider key against exact frozen matrices, not prefix alone.
   if key in accepted:
    if n==19: zz,tag=4,'A'
    elif n==20:zz,tag=4,'B'
    else:zz,tag=2,'A'
    AA,CC=all_inverse_inputs(zz)[tag]
    assert np.array_equal(A,AA) and np.array_equal(C,CC)
   else:
    AA,CC=all_inverse_inputs(2)[name[-1]]
    assert np.array_equal(A,AA) and np.array_equal(C,CC)
   fq=f'RectangularH3.FBOriginalV24.{ns}'
   i_expr=f'{fq}.{inv}' if inv else f'natZMatrix 1009 (fun i j : Fin {n} => radixDigit {BM} ({fq}.PC i) j)'
  else:
   module='FBInvFixed'+h[:20];fq=f'RectangularH3.FBOriginalV24.{module}';aa='IA';thm='Iinverse';i_expr=f'{fq}.IInv'
   q=Gen(-1);q.add(f"""import FBRadixProduct
open Matrix
open scoped BigOperators
namespace {fq}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
abbrev K := ZMod 1009""")
   q.inv_full('I',A,C);q.add(f'#print axioms Iinverse\nend {fq}')
   txt=''.join(q.s);target=ROOT/(module+'.lean')
   if target.exists():assert target.read_text()==txt
   else:target.write_text(txt)
  self.imports.append(module)
  self.add(f"""abbrev {name}A : Fin {n}→Fin {n}→Nat := {fq}.{aa}
abbrev {name}Inv : Matrix (Fin {n}) (Fin {n}) K := {i_expr}
theorem {name}inverse : natZMatrix 1009 {name}A * {name}Inv = 1 := {fq}.{thm}""")
  inverse_ledger.append(dict(pair=self.z,usage=name,n=n,byte_sha256=h,provider=module,namespace=fq,source=aa))
 def product(self,name,A,C,an,cn,out,capA=1023,capC=1046529):
  nr,k=A.shape;k2,nc=C.shape;assert k==k2;D=A.astype(np.int64)@C.astype(np.int64);assert np.max(D,initial=0)<B;assert k*capA*capC<B
  self.vec(name+'PC',[pack(row,40) for row in C]);self.vec(name+'PD',[pack(row,40) for row in D]);self.mat(out,D%P)
  self.forall(name+'right',k,nc,lambda i,j:f'radixDigit {B} ({name}PC {i}) {j} = {cn} {i} {j}',16 if k*nc>8000 else None)
  self.forall(name+'capA',nr,k,lambda i,j:f'{an} {i} {j} ≤ {capA}',16 if nr*k>8000 else None)
  self.forall(name+'capC',k,nc,lambda i,j:f'{cn} {i} {j} ≤ {capC}',16 if k*nc>8000 else None)
  self.forall(name+'capPC',k,None,lambda i,j:f'{name}PC {i} < {B}^{nc}')
  self.forall(name+'capPD',nr,None,lambda i,j:f'{name}PD {i} < {B}^{nc}')
  self.forall(name+'test',nr,None,lambda i,j:f'(∑ u : Fin {k}, {an} {i} u * {name}PC u)={name}PD {i}',4 if nc>100 else None)
  self.forall(name+'out',nr,nc,lambda i,j:f'radixDigit {B} ({name}PD {i}) {j}%1009={out} {i} {j}',8 if nr*nc>8000 else None)
  self.add(f'''theorem {name}prod : ∀ (i : Fin {nr}) (j : Fin {nc}), (∑ u : Fin {k}, {an} i u*{cn} u j)%1009={out} i j :=
  packed_physical_product (p:=1009) {B} {capA} {capC} {an} {cn} {out} {name}PC {name}PD
    (by decide +kernel) (by decide +kernel) {name}capA {name}capC {name}right
    {name}capPC {name}capPD {name}test {name}out''')
def i_tag(x):return str(x)
inverse_ledger=[]
def all_inverse_inputs(z):
 c=ledger[z];a=c['a'];n,h,s=c['sender'];m,g,t=c['receiver'];X,Y,RX,RY=[data[f'{z:02d}_{k}'].astype(np.int64)for k in ('xs','ys','xr','yr')];N=len(X);R=len(RX);A=(X[:,:,None]*Y[:,None,:]).reshape(N,a*n);B0=(RX[:,:,None]*RY[:,None,:]).reshape(R,a*m);As=A
 if s:
  v=np.zeros((1,a*n),np.int64);v[0,0]=1;As=np.vstack([A,v])
 if t:
  v=np.zeros((1,a*m),np.int64);v[0,(0 if c['same'] else 1)*m]=1;B0=np.vstack([B0,v])
 f=[i*n+j for i in range(6,a)for j in range(s,n)];A0=A[:,f]
 return {'A':(A0[c['free_pivot_rows'],:]%P,data[f'{z:02d}_invA0'].astype(np.int64)),'B':(B0.T[c['receiver_radial_pivots'],:]%P,data[f'{z:02d}_invB'].T.astype(np.int64)),'S':(As.T[c['sender_radial_pivots'],:]%P,data[f'{z:02d}_invAs'].T.astype(np.int64)),'M':(data[f'{z:02d}_M0'].astype(np.int64),data[f'{z:02d}_Minv'].astype(np.int64))}
def generate(z):
 cert=ledger[z];a=cert['a'];n,h,s=cert['sender'];m,g,t=cert['receiver'];same=cert['same'];cp=0 if same else 1;d=cert['d'];
 mats={k:data[f'{z:02d}_{k}'].astype(np.int64) for k in ('xs','ys','xr','yr','invAs','invB','invA0','J','F','M0','Minv')}
 X,Y,RX,RY,J,F=[mats[k] for k in ('xs','ys','xr','yr','J','F')];N=len(X);R=len(RX);U=(a-6)*(n-s);D=a*m;S=a*n;P0=R+t;Ns=N+s;H=d*g
 A=(X[:,:,None]*Y[:,None,:]).reshape(N,S);B0=(RX[:,:,None]*RY[:,None,:]).reshape(R,D)
 if s:
  v=np.zeros((1,S),np.int64);v[0,0]=1;As=np.vstack([A,v])
 else:As=A
 if t:
  v=np.zeros((1,D),np.int64);v[0,cp*m]=1;B0=np.vstack([B0,v])
 T=B0.T
 fidx=[i*n+j for i in range(6,a) for j in range(s,n)];A0=A[:,fidx]
 p0=cert['free_pivot_rows'];pB=cert['receiver_radial_pivots'];pS=cert['sender_radial_pivots'];fA=[i for i in range(N)if i not in p0];fB=[i for i in range(D)if i not in pB]
 # Physical velocity descriptors follow exact original enumeration.
 desc=[]
 for l in range(N):
  for u in range(m):desc.append((0,l,0,0,0,0,u))
  if same:
   for w in range(a):desc.append((1,l,0,0,0,w,0))
 for i in range(a):
  for j in range(n):
   v=i if i<6 and j>=s else 0 if s and i>=6 and j==0 else None
   if v is None:continue
   for u in range(m):desc.append((2,0,i,j,v,v,u))
   if t and v==cp:
    for w in range(a):
     if w!=v:desc.append((3,0,i,j,v,w,0))
 sel=[desc[i] for i in cert['rank_selected_rows']];assert len(sel)==H
 V=np.zeros((N,H),np.int64);W=np.zeros((D,H),np.int64)
 for k,(kind,l,i,j,v,ra,rb) in enumerate(sel):
  if kind<2:V[l,k]=1
  else:V[:,k]=X[:,i]*Y[:,j]
  if kind==0:W[rb::m,k]=X[l]
  elif kind==1:W[ra*m:(ra+1)*m,k]=Y[l]
  else:W[ra*m+rb,k]=1
 M=(J@V%P).T[:,:,None]*(F@W%P).T[:,None,:];assert np.array_equal(M.reshape(H,H)%P,mats['M0'])
 Q=Gen(z);add=Q.add;mod=f'FBCertPair{z:02d}V2';
 add(f'''import FBPackedPhysicalProduct
import FBPivotKernel
import FBSelectedColumns
import Mathlib.Data.Complex.Basic
open Matrix
open scoped BigOperators
namespace RectangularH3.FBOriginalV24.{mod}
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 32000000
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
abbrev K := ZMod 1009''')
 Q.mat('X',X);Q.mat('Y',Y);Q.mat('RX',RX);Q.mat('RY',RY);Q.mat('J',J);Q.mat('F',F)
 if same:add('theorem same_coordinatesX : RX=X := rfl\ntheorem same_coordinatesY : RY=Y := rfl')
 add(f'''def freeI (i : Fin {U}) : Fin {a} := ⟨6+i.val/{n-s}, by omega⟩
def freeJ (i : Fin {U}) : Fin {n} := ⟨{s}+i.val%{n-s}, by omega⟩
def srcA (j : Fin {S}) : Fin {a} := ⟨j.val/{n}, by omega⟩
def srcB (j : Fin {S}) : Fin {n} := ⟨j.val%{n}, by omega⟩
def recvA (j : Fin {D}) : Fin {a} := ⟨j.val/{m}, by omega⟩
def recvB (j : Fin {D}) : Fin {m} := ⟨j.val%{m}, by omega⟩
def ANat (l : Fin {N}) (u : Fin {U}) : Nat := X l (freeI u)*Y l (freeJ u)
def BNat (j : Fin {D}) (l : Fin {P0}) : Nat :=
  if h : l.val < {R} then RX ⟨l.val,h⟩ (recvA j)*RY ⟨l.val,h⟩ (recvB j)
  else if j.val={cp*m} then 1 else 0
def SNat (j : Fin {S}) (l : Fin {Ns}) : Nat :=
  if h : l.val < {N} then X ⟨l.val,h⟩ (srcA j)*Y ⟨l.val,h⟩ (srcB j)
  else if j.val=0 then 1 else 0
def A0 := natRectMatrix 1009 ANat
def BT := natRectMatrix 1009 BNat
def JJ := natRectMatrix 1009 J
def FF := natRectMatrix 1009 F''')
 Q.emb('pA',p0,N);Q.emb('fA',fA,N);Q.emb('pB',pB,D);Q.emb('fB',fB,D);Q.emb('pS',pS,S)
 for k,nn,pa,fa in [('A',N,'pA','fA'),('B',D,'pB','fB')]:add(f'theorem cover{k} : ∀ n : Fin {nn}, (∃ u, {pa} u=n) ∨ ∃ w, {fa} w=n := by decide +kernel')
 Q.inv('IA',A0[p0,:]%P,mats['invA0']);Q.inv('IB',T[pB,:]%P,mats['invB'].T);Q.inv('IS',As.T[pS,:]%P,mats['invAs'].T)
 for k,nr,expr,pr,ip,mt in [('A',U,'ANat','pA','IA','A0'),('B',P0,'BNat','pB','IB','BT'),('S',Ns,'SNat','pS','IS','natRectMatrix 1009 SNat')]:
  Q.forall('pivot'+k+'Nat',nr,nr,lambda i,j:f'{expr} ({pr} {i}) {j}%1009={ip}A {i} {j}')
  add(f'''theorem pivot{k} : ({mt}).submatrix {pr} id = natZMatrix 1009 {ip}A := by
  ext i j
  have h := congrArg (fun t : Nat => (t : K)) (pivot{k}Nat i j)
  simpa [{mt.split()[0]},natRectMatrix,natZMatrix] using h
'''.replace('natRectMatrix,natRectMatrix','natRectMatrix'))
 for k,AA,CC,an,cn,out in [('ZA',J,A0,'J','ANat','JA0'),('ZB',F,T,'F','BNat','FB0')]:
  assert not np.any((AA@CC)%P);Q.product(k,AA,CC,an,cn,out)
  Q.forall(k+'zero',AA.shape[0],CC.shape[1],lambda i,j:f'{out} {i} {j}=0')
  add(f'''theorem ann{k[-1]} : {'JJ * A0' if k=='ZA' else 'FF * BT'}=0 := by
  have h := natMatrix_mod_product (p:=1009) {an} {cn} {out} {k}prod
  change {'JJ * A0' if k=='ZA' else 'FF * BT'} = natRectMatrix 1009 {out} at h
  rw [h]
  ext i j
  simp [natRectMatrix,{k}zero]''')
 for k,ff,mm,h0 in [('A','fA','J',d),('B','fB','F',g)]:
  Q.forall('identity'+k+'Nat',h0,h0,lambda i,j:f'{mm} {i} ({ff} {j}) = (if {i}={j} then 1 else 0)')
  add(f'''theorem identity{k} (i j : Fin {h0}) : {'JJ' if k=='A' else 'FF'} i ({ff} j) = if i=j then 1 else 0 := by
  have h := congrArg (fun t : Nat => (t : K)) (identity{k}Nat i j)
  by_cases e : i=j <;> simpa [{'JJ' if k=='A' else 'FF'},natRectMatrix,e] using h''')
 add(f'''theorem ontoA : Function.Surjective (A0.submatrix pA id).mulVec := by
  rw [pivotA]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,IAinverse⟩
theorem ontoB : Function.Surjective (BT.submatrix pB id).mulVec := by
  rw [pivotB]
  exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,IBinverse⟩
theorem kernelA : ∀ x : Fin {N}→K, JJ.mulVec x=0 → ∃ v, A0.mulVec v=x :=
  kernel_of_literal_pivots A0 JJ pA fA coverA annA identityA ontoA
theorem kernelB : ∀ x : Fin {D}→K, FF.mulVec x=0 → ∃ v, BT.mulVec v=x :=
  kernel_of_literal_pivots BT FF pB fB coverB annB identityB ontoB
theorem ontoF : Function.Surjective FF.mulVec := onto_of_literal_free FF fB identityB
-- Actual full sender and receiver radial ranks, including fixed marks.
theorem senderRadialMod : Function.Surjective (natRectMatrix 1009 SNat).transpose.mulVec := by
  apply onto_of_selected_columns _ pS
  have e : ((natRectMatrix 1009 SNat).transpose.submatrix id pS) = (natZMatrix 1009 ISA).transpose := by
    rw [←pivotS]
    rfl
  rw [e]
  exact transpose_onto_of_right_inverse _ _ ISinverse
theorem receiverRadialMod : Function.Surjective BT.transpose.mulVec := by
  apply onto_of_selected_columns _ pB
  have e : (BT.transpose.submatrix id pB) = (natZMatrix 1009 IBA).transpose := by
    rw [←pivotB]
    rfl
  rw [e]
  exact transpose_onto_of_right_inverse _ _ IBinverse''')
 # descriptors: typed values with all coordinates bounded; tag validity checked directly.
 names=['kind','lab','ci','cj','own','ra','rb'];sizes=[4,N,a,n,a,a,m]
 for j,(nm,sz) in enumerate(zip(names,sizes)):
  Q.vec(nm+'V',[r[j] for r in sel]);add(f'theorem {nm}Bound : ∀ i : Fin {H}, {nm}V i < {sz} := by decide +kernel\ndef {nm} (i : Fin {H}) : Fin {sz} := ⟨{nm}V i, {nm}Bound i⟩')
 add(f'''/-- Every selected row is an actual ordinary B/A velocity or an allowed
exclusive-cell B/A precomposition. The original marked receiver row is {cp}.
Ordinary A occurs only in same-block tests. -/
theorem actual_ownership : ∀ i : Fin {H},
  (kind i).val=0 ∨ ((kind i).val=1 ∧ {str(same).lower()}=true) ∨
  (((ci i).val<6 ∧ {s}≤(cj i).val ∧ own i=ci i) ∨
    ({s}=1 ∧ 6≤(ci i).val ∧ (cj i).val=0 ∧ (own i).val=0)) ∧
  (((kind i).val=2 ∧ ra i=own i) ∨
    ((kind i).val=3 ∧ {t}=1 ∧ (own i).val={cp} ∧ ra i≠own i ∧ (rb i).val=0)) := by decide +kernel
def VNat (l : Fin {N}) (i : Fin {H}) : Nat :=
  if (kind i).val<2 then if l=lab i then 1 else 0 else X l (ci i)*Y l (cj i)
def WNat (j : Fin {D}) (i : Fin {H}) : Nat :=
  if (kind i).val=0 then if recvB j=rb i then X (lab i) (recvA j) else 0
  else if (kind i).val=1 then if recvA j=ra i then Y (lab i) ⟨(recvB j).val%{n},by omega⟩ else 0
  else if recvA j=ra i ∧ recvB j=rb i then 1 else 0
def v (i : Fin {H}) (l : Fin {N}) : K := VNat l i
def w (i : Fin {H}) (j : Fin {D}) : K := WNat j i
def Corr (i : Fin {H}) := outer (v i) (w i)
def flatEquiv : Fin {d} × Fin {g} ≃ Fin {H} where
  toFun j := ⟨j.1.val*{g}+j.2.val, by have := j.1.isLt; have := j.2.isLt; omega⟩
  invFun i := (⟨i.val/{g}, by omega⟩, ⟨i.val%{g}, by omega⟩)
  left_inv := by
    rintro ⟨j,g⟩
    apply Prod.ext <;> apply Fin.ext <;> dsimp only <;> omega
  right_inv := by
    intro i
    apply Fin.ext
    dsimp only
    omega''')
 Q.product('PV',J,V,'J','VNat','JV');Q.product('PW',F,W,'F','WNat','FW',1023,1023)
 Q.inv('IM',mats['M0'],mats['Minv'])
 add(f'def idxD (j : Fin {H}) : Fin {d} := ⟨j.val/{g}, by omega⟩\ndef idxG (j : Fin {H}) : Fin {g} := ⟨j.val%{g}, by omega⟩')
 Q.forall('entryNatDirect',H,H,lambda i,j:f'IMA {i} {j} = (JV (idxD {j}) {i} * FW (idxG {j}) {i})%1009',8 if H>100 else None)
 add(f'''theorem JVactual (i : Fin {H}) (j : Fin {d}) : (JV j i : K)=JJ.mulVec (v i) j := by
  exact projected_nat_value VNat (J j) (JV j) (fun i => (PVprod j i).symm) i
theorem FWactual (i : Fin {H}) (j : Fin {g}) : (FW j i : K)=FF.mulVec (w i) j := by
  exact projected_nat_value WNat (F j) (FW j) (fun i => (PWprod j i).symm) i
theorem entries (i j : Fin {H}) : natZMatrix 1009 IMA i j = JJ.mulVec (v i) (flatEquiv.symm j).1 * FF.mulVec (w i) (flatEquiv.symm j).2 := by
  change (IMA i j : K)=JJ.mulVec (v i) (idxD j)*FF.mulVec (w i) (idxG j)
  rw [←JVactual,←FWactual]
  have h := congrArg (fun t : Nat => (t : K)) (entryNatDirect i j)
  simpa using h
theorem LocalOnto (R : Matrix (Fin {d}) (Fin {g}) K) : ∃ l : Fin {H}→K, (∑ i,l i • (JJ*Corr i*FF.transpose))=R :=
  selected_outer_onto JJ FF v w flatEquiv _ _ entries IMinverse R
theorem Augmented (R : Matrix (Fin {N}) (Fin {D}) K) : ∃ Xfree : Matrix (Fin {U}) (Fin {D}) K, ∃ Yrad : Matrix (Fin {N}) (Fin {P0}) K, ∃ l : Fin {H}→K, A0*Xfree+Yrad*BT.transpose+(∑ i,l i • Corr i)=R := by
  have hF : ∀ x : Fin {D}→K, FF.mulVec x=0 → ∃ v,BT.transpose.transpose.mulVec v=x := by
    simpa only [Matrix.transpose_transpose] using kernelB
  exact augmented_surjective A0 BT.transpose JJ FF Corr kernelA hF ontoF LocalOnto R
-- Literal integer augmentation, same physical products and selected rows.
def Aint : Matrix (Fin {N}) (Fin {U}) Int := fun l u => ANat l u
def Bint : Matrix (Fin {P0}) (Fin {D}) Int := fun l u => BNat u l
def Cint (i : Fin {H}) : Matrix (Fin {N}) (Fin {D}) Int := outer (fun l => (VNat l i : Int)) (fun j => (WNat j i : Int))
def Sint : Matrix (Fin {Ns}) (Fin {S}) Int := fun i j => SNat j i
theorem senderRadialComplex : Function.Surjective (Sint.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod (p:=1009)
  have eq : Sint.map (Int.castRingHom K) = (natRectMatrix 1009 SNat).transpose := by
    ext i j
    simp [Sint,natRectMatrix]
  rw [eq]
  exact senderRadialMod
theorem receiverRadialComplex : Function.Surjective (Bint.map (Int.castRingHom ℂ)).mulVec := by
  apply RectangularH3.int_matrix_surjective_of_mod (p:=1009)
  have eq : Bint.map (Int.castRingHom K) = BT.transpose := by
    ext i j
    simp [Bint,BT,natRectMatrix]
  rw [eq]
  exact receiverRadialMod
theorem Amod : Aint.map (Int.castRingHom K)=A0 := by
  ext i j
  simp [Aint,A0,natRectMatrix]
theorem Bmod : Bint.map (Int.castRingHom K)=BT.transpose := by
  ext i j
  simp [Bint,BT,natRectMatrix]
theorem Cmod (i : Fin {H}) : (Cint i).map (Int.castRingHom K)=Corr i := by
  ext l j
  simp [Cint,Corr,outer,v,w]
theorem ComplexAugmented (R : Matrix (Fin {N}) (Fin {D}) ℂ) : ∃ Xfree : Matrix (Fin {U}) (Fin {D}) ℂ, ∃ Yrad : Matrix (Fin {N}) (Fin {P0}) ℂ, ∃ l : Fin {H}→ℂ, Aint.map (Int.castRingHom ℂ)*Xfree+Yrad*Bint.map (Int.castRingHom ℂ)+(∑ i,l i • (Cint i).map (Int.castRingHom ℂ))=R := by
  apply augmentFormula_lift_int (p:=1009) Aint Bint Cint _ R
  intro M
  simp only [Amod,Bmod,Cmod]
  exact Augmented M
#print axioms actual_ownership
#print axioms senderRadialComplex
#print axioms receiverRadialComplex
#print axioms ComplexAugmented
end RectangularH3.FBOriginalV24.{mod}''')
 txt=''.join('import '+m+'\n' for m in sorted(set(Q.imports)))+''.join(Q.s);target=ROOT/(mod+'.allV2.lean.txt');target.write_text(txt)
 typ=f'''import {mod}
open RectangularH3.FBOriginalV24.{mod}
#check actual_ownership
#check senderRadialComplex
#check receiverRadialComplex
#check ComplexAugmented
#print axioms actual_ownership
#print axioms senderRadialComplex
#print axioms receiverRadialComplex
#print axioms ComplexAugmented
''';(ROOT/(mod+'Type.lean')).write_text(typ)
 print('GENERATED',z,a,n,m,H,len(txt),hashlib.sha256(txt.encode()).hexdigest())
for z in map(int,sys.argv[1:]):generate(z)
(ROOT/'FBInverseDedupV2Ledger.json').write_text(json.dumps(inverse_ledger,indent=2)+'\n')
print('DEDUP',len(inverse_ledger),len({x['byte_sha256'] for x in inverse_ledger}))
