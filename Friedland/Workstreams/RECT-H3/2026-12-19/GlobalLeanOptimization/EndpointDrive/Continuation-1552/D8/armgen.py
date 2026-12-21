from pathlib import Path
import hashlib,sys,numpy as np
p=Path(__file__).resolve().parent
src=p.parent.parent/'h3-publish-1445/CoordinateCandidate/D8-coordinate-seed1.npz'
assert hashlib.sha256(src.read_bytes()).hexdigest()=='4b9a56f970f9107ad605e79feab3933048bd2b1b6452368afbda6bc62503d839'
z=np.load(src);W=z['W']; N=z['pair_N'].astype(np.int64);X=z['mark_x'];Y=z['mark_y']
P=1009
m=int(sys.argv[1]); assert 0<=m<57
edges=list(map(int,sys.argv[2:])) or [0,7,14,21,28,35,42,49]
assert edges[0]==0 and edges[-1]==49
def pack(a,w):return hex(sum(int(v)<<(w*i) for i,v in enumerate(a)))
def words(a,w):return '#['+','.join(pack(r,w) for r in a)+']'
def larr(a):return '#['+','.join('['+','.join(map(str,r))+']' for r in a)+']'
def head(ns,*imports):
 packed = '\nopen RectangularH3.Packet.G29Packed' if '.M' in ns or 'PackedMatMul1312' in imports else ''
 return '\n'.join('import '+i for i in imports)+f'\nnamespace {ns}\nopen RectangularH3.D8Coordinate1522 RectangularH3.Gale{packed}\nopen Matrix\nopen scoped BigOperators\nset_option maxRecDepth 30000\nset_option maxHeartbeats 6000000\n'
def put(n,ns,s):
 a=p/(n+'.lean'); o=s+f'\nend {ns}\n'
 if a.exists() and a.read_text()==o: return
 assert not (p/'log'/(n+'.accepted')).exists(), f'refusing to replace frozen receipt: {n}'
 a.write_text(o)
g='RectangularH3.D8Arm1552';ns=g+f'.M{m}'
an=lambda x:f'D8Arm{x}{m}1552'
s=head(g,'D8CoordData1522')
s+=f'private def Hwords : Array Nat := {words(z["local_H"].reshape(57,456),10)}\n'
s+="""def hnat (m j : Fin 57) (k : Fin 8) : Nat :=
  (Hwords[m.val]! >>> (10*(8*j.val+k.val))) % 1024 % 1009
def sharedH : Fin 57 → Matrix (Fin 57) (Fin 8) (ZMod 1009) :=
  fun m j k => (hnat m j k : ZMod 1009)
endH
""".replace('endH','')
put('D8ArmH1552',g,s)
for axis,size,idx in [('X',13,0),('Y',38,1)]:
 a='a' if axis=='X' else 'b'; rc='2' if axis=='X' else '1'; fs='Row' if axis=='X' else 'Col'; w=axis.lower()
 seq=[[k for k,ij in enumerate(W) if ij[idx]==i] for i in range(size)]
 s=head(g,'D8CoordFrame1522','GaleArmFibers1522')
 s+=f'''private def d{w} : Array (List (Fin 114)) := {larr(seq)}
def {w}r (i : Fin {size}) : List (Fin 114) := d{w}[i.val]!
theorem {w}r_nodup : ∀ i, ({w}r i).Nodup := by decide +kernel
private theorem {w}mem : ∀ (i : Fin {size}) (w : Fin 114), w ∈ {w}r i ↔ (cell w).{rc}=i := by decide +kernel
theorem {w}r_exact (i : Fin {size}) : ({w}r i).toFinset = support{fs}Fiber1522 e i := by
  ext w
  simp [support{fs}Fiber1522, retained_cell1458, {w}mem]
#print axioms {w}r_exact
'''
 put(f'D8ArmFiber{axis}1552',g,s)
s=head(g,'D8ArmFiberX1552','D8ArmFiberY1552','PackedMatMul1312','D8CoordLabels1522')
s+='''abbrev beta : Nat := 67108864
abbrev ArmIndex := Fin 12 ⊕ Fin 37
def armRow (r : Fin 49) : Fin 13 ⊕ Fin 38 :=
  (finSumFinEquiv.symm r : ArmIndex).elim (fun i => .inl i.succ) (fun j => .inr j.succ)
def physNat (m : Fin 57) (r : Fin 49) (k : Fin 57) : Nat :=
  (armRow r).elim
    (fun i => ((xr i).map fun w => y m (cell w).1 * nn w k).sum)
    (fun j => ((yr j).map fun w => x m (cell w).2 * nn w k).sum)
def rawMark (m : Fin 57) : Fin 437 := labelEquiv (.inr m)
theorem phys_read1552 (m : Fin 57) (i : Fin 49) (k : Fin 57) :
    supportArm1522 e reducedN actualX actualY (rawMark m) (armRow i) k =
      (physNat m i k : ZMod 1009) := by
  rw [supportArm_list1522 e reducedN actualX actualY (rawMark m) (armRow i) k
    xr yr xr_exact yr_exact xr_nodup yr_nodup]
  cases h : armRow i with
  | inl a =>
      simp only [physNat,h,Sum.elim_inl,retained_cell1458,actualY,rawMark,Equiv.symm_apply_apply,
        rawY,Int.cast_natCast,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,reducedN]
  | inr b =>
      simp only [physNat,h,Sum.elim_inr,retained_cell1458,actualX,rawMark,Equiv.symm_apply_apply,
        rawX,Int.cast_natCast,Nat.cast_list_sum,List.map_map,Function.comp_def,Nat.cast_mul,reducedN]
theorem selected_zero1552 (m : Fin 57) (v : Fin 57 → ZMod 1009)
    (hv : armsZero1422 actualX actualY (rawMark m) (fun j i => fullN.mulVec v (j,i))) (i : Fin 49) :
    (∑ k : Fin 57, (physNat m i k : ZMod 1009) * v k) = 0 := by
  have hz := support_arm_of_armsZero1522 e reducedN actualX actualY (rawMark m) v hv
  have ht := congrFun hz (armRow i)
  simpa only [Matrix.mulVec,dotProduct,phys_read1552,Pi.zero_apply] using ht
#print axioms phys_read1552
#print axioms selected_zero1552
'''
# Avoid heavy exact-label imports in the local arithmetic. rawMark's correspondence
# to e8/e2 is already independently proved by D8CoordLabels1522.
s=s.replace('import D8CoordLabels1522\n','')
put('D8ArmPhysical1552',g,s)
A=z['arms'][m].astype(np.int64);H=z['local_H'][m].astype(np.int64)
S=np.array([[Y[m,j] if i==a else 0 for i,j in W] for a in range(1,13)] +
 [[X[m,i] if j==b else 0 for i,j in W] for b in range(1,38)],dtype=np.int64)
assert np.array_equal(S@N%P,A)
U=np.eye(49,dtype=np.int64);R=A.copy();J=[]
for c in range(57):
 k=len(J)
 if k==49:break
 tt=np.flatnonzero(R[k:,c])
 if not tt.size:continue
 t=k+tt[0];R[[t,k]]=R[[k,t]];U[[t,k]]=U[[k,t]]
 u=pow(int(R[k,c]),-1,P);R[k]=R[k]*u%P;U[k]=U[k]*u%P
 v=R[:,c].copy();v[k]=0;R=(R-np.outer(v,R[k]))%P;U=(U-np.outer(v,U[k]))%P;J.append(c)
assert len(J)==49
F=[f for f in range(57) if f not in J]; perm=J+F
assert np.array_equal(H[F],np.eye(8)) and np.array_equal(R[:,J],np.eye(49))
assert np.array_equal(R[:,F],-H[J]%P) and np.array_equal(U@A%P,R)
s=head(ns,'D8ArmPhysical1552','D8ArmH1552')
for n,a,w in [('ad',A,26),('ud',U,10),('rd',R,10),('qd',U@A//P,16)]:
 s+=f'private def {n} : Array Nat := {words(a,w)}\n'
s+=f'private def jp : Nat := {pack(perm,6)}\nprivate def ip : Nat := {pack(np.argsort(perm),6)}\n'
s+='''def aw (i : Fin 49) : Nat := ad[i.val]!
def am (i : Fin 49) (k : Fin 57) : Nat := (aw i >>> (26*k.val)) % 1024
def res (i : Fin 49) (k : Fin 57) : Nat := (rd[i.val]! >>> (10*k.val)) % 1024 % 1009
def u (i j : Fin 49) : Nat := (ud[i.val]! >>> (10*j.val)) % 1024
def q (i : Fin 49) (k : Fin 57) : Nat := (qd[i.val]! >>> (16*k.val)) % 65536
def idx (i : Fin 57) : Fin 57 := ⟨((jp >>> (6*i.val)) % 64) % 57,Nat.mod_lt _ (by decide)⟩
def invIdx (i : Fin 57) : Fin 57 := ⟨((ip >>> (6*i.val)) % 64) % 57,Nat.mod_lt _ (by decide)⟩
private theorem l : ∀ i, invIdx (idx i) = i := by decide +kernel
private theorem r : ∀ i, idx (invIdx i) = i := by decide +kernel
def ce : Fin 49 ⊕ Fin 8 ≃ Fin 57 := finSumFinEquiv.trans (Equiv.mk idx invIdx l r)
'''
s+=f'''def htop (i : Fin 49) (k : Fin 8) : Nat := hnat {m} (ce (.inl i)) k
def hMark : Matrix (Fin 57) (Fin 8) (ZMod 1009) := sharedH {m}
private theorem hfree_nat : ∀ i j, hnat {m} (ce (.inr i)) j = if i=j then 1 else 0 := by
  decide +kernel
theorem hfree : hMark.submatrix (fun k => ce (.inr k)) id = 1 := by
  ext i j
  change (hnat {m} (ce (.inr i)) j : ZMod 1009) = _
  rw [hfree_nat,Matrix.one_apply]
  split <;> rfl
'''+'''theorem normalize_calc1552 (i : Fin 49) (k : Fin 57)
    (hw : ∀ j, pack beta (List.ofFn (am j)) = aw j)
    (he : (∑ j : Fin 49, u i j * aw j) = pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (q i))) :
    (∑ j : Fin 49, (u i j : ZMod 1009) * (am j k : ZMod 1009)) = (res i k : ZMod 1009) := by
  exact zmod_matmul_of_exact_packed_rows1312 (B:=beta) (p:=1009) (by decide)
    u am res q aw hw
    (by intro i k; calc
      _ ≤ ∑ _j : Fin 49, 1023*1023 := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      _ < beta := by decide +kernel)
    (fun _ _ => Nat.mod_lt _ (by decide))
    (by intro i j
        have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
        have hr : res i j < 1009 := Nat.mod_lt _ (by decide)
        change _ < 67108864
        omega)
    (fun e => he) i k
'''
# matrix checker has a uniform equation premise; row-level checker already supports a local equation.
s=s[:s.index('  exact zmod_matmul_of_exact_packed_rows1312')]+'''  have bound (t : Fin 57) : (∑ j : Fin 49, u i j * am j t) < beta := by
    calc
      _ ≤ ∑ _j : Fin 49, 1023*1023 := by
        apply Finset.sum_le_sum
        intro j _
        exact Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
          (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
      _ < beta := by decide +kernel
  exact zmod_product_row_of_exact_pack (by decide : 0 < beta) (u i) am (res i) (q i)
    bound (fun _ => Nat.mod_lt _ (by decide))
    (fun j => by
      have hq : q i j < 65536 := Nat.mod_lt _ (by decide)
      have hr : res i j < 1009 := Nat.mod_lt _ (by decide)
      change _ < 67108864
      omega)
    (by simpa only [hw] using he) k
#print axioms normalize_calc1552
'''
put(an('Data'),ns,s)
ids=[]
for a,b in zip(edges,edges[1:]):
 t=f'{a}to{b}';ids.append(t);n=b-a
 s=head(ns,an('Data'))+f'''def row{t} (i : Fin {n}) : Fin 49 := ⟨{a}+i.val,by have := i.isLt; omega⟩
theorem original{t} : ∀ (i : Fin {n}) (k : Fin 57),
    physNat {m} (row{t} i) k % 1009 = am (row{t} i) k := by decide +kernel
theorem words{t} : ∀ i : Fin {n}, pack beta (List.ofFn (am (row{t} i))) = aw (row{t} i) := by decide +kernel
theorem packed{t} : ∀ i : Fin {n}, (∑ j : Fin 49, u (row{t} i) j * aw j) =
    pack beta (List.ofFn (res (row{t} i))) + 1009 * pack beta (List.ofFn (q (row{t} i))) := by decide +kernel
theorem piv{t} : ∀ (i : Fin {n}) (j : Fin 49), res (row{t} i) (ce (.inl j)) =
    if row{t} i = j then 1 else 0 := by decide +kernel
theorem free{t} : ∀ (i : Fin {n}) (j : Fin 8), res (row{t} i) (ce (.inr j)) =
    (1009 - htop (row{t} i) j) % 1009 := by decide +kernel
#print axioms original{t}
#print axioms packed{t}
'''
 put(f'D8Arm{m}Rows{t}1552',ns,s)
s=head(ns,*[f'D8Arm{m}Rows{t}1552' for t in ids])
s+='theorem covered (P : Fin 49 → Prop)\n'
for a,b,t in zip(edges,edges[1:],ids):s+=f'    (h{a} : ∀ i : Fin {b-a}, P (row{t} i))\n'
s+='    (i : Fin 49) : P i := by\n'
for a,b,t in zip(edges,edges[1:],ids):
 if b<49:s+=f'  by_cases hh{b} : i.val < {b}\n  · '
 else:s+='  '
 s+=f'''let j : Fin {b-a} := ⟨i.val-{a}, by have := i.isLt; omega⟩
{'    ' if b<49 else '  '}have he : row{t} j = i := Fin.ext (by dsimp [row{t},j]; omega)
{'    ' if b<49 else '  '}exact he ▸ h{a} j
'''
s+='attribute [local irreducible] physNat am aw res u q\n'
s+=f'''theorem exact_all (i : Fin 49) (k : Fin 57) :
    (physNat {m} i k : ZMod 1009) = (am i k : ZMod 1009) := by
  have hh := covered (fun i => ∀ k : Fin 57, physNat {m} i k % 1009 = am i k)
    {' '.join('original'+t for t in ids)} i k
  have he := congrArg (Nat.cast : Nat → ZMod 1009) hh
  simpa only [ZMod.natCast_mod] using he
theorem words_all : ∀ i, pack beta (List.ofFn (am i)) = aw i :=
  covered (fun i => pack beta (List.ofFn (am i)) = aw i) {' '.join('words'+t for t in ids)}
theorem norm_all (i : Fin 49) (k : Fin 57) :
    (∑ j : Fin 49, (u i j : ZMod 1009) * (am j k : ZMod 1009)) = (res i k : ZMod 1009) :=
  normalize_calc1552 i k words_all
    (covered (fun i => (∑ j : Fin 49, u i j * aw j) =
      pack beta (List.ofFn (res i)) + 1009 * pack beta (List.ofFn (q i))) {' '.join('packed'+t for t in ids)} i)
def actualMat : Matrix (Fin 49) (Fin 57) (ZMod 1009) := fun i k => (am i k : ZMod 1009)
def leftMat : Matrix (Fin 49) (Fin 49) (ZMod 1009) := fun i j => (u i j : ZMod 1009)
private theorem typedPivot (i j : Fin 49) :
    (res i (ce (.inl j)) : ZMod 1009) = (1 : Matrix (Fin 49) (Fin 49) (ZMod 1009)) i j := by
  have h := covered (fun i => ∀ j : Fin 49, res i (ce (.inl j)) = if i=j then 1 else 0)
    {' '.join('piv'+t for t in ids)} i j
  rw [h, Matrix.one_apply]
  split <;> rfl
private theorem typedFree (i : Fin 49) (j : Fin 8) :
    (res i (ce (.inr j)) : ZMod 1009) = -hMark (ce (.inl i)) j := by
  have h := covered (fun i => ∀ j : Fin 8, res i (ce (.inr j)) = (1009 - htop i j) % 1009)
    {' '.join('free'+t for t in ids)} i j
  have hj : htop i j < 1009 := by unfold htop hnat; exact Nat.mod_lt _ (by decide)
  calc
    (res i (ce (.inr j)) : ZMod 1009) = -(htop i j : ZMod 1009) := by
      rw [h,ZMod.natCast_mod,Nat.cast_sub hj.le,show ((1009 : Nat) : ZMod 1009)=0 by decide,zero_sub]
    _ = _ := rfl
theorem typed_normalized (i : Fin 49) (k : Fin 49 ⊕ Fin 8) :
    (leftMat * actualMat) i (ce k) = k.elim
      (fun j => (1 : Matrix (Fin 49) (Fin 49) (ZMod 1009)) i j)
      (fun j => -hMark (ce (.inl i)) j) := by
  have he := (Matrix.mul_apply (M:=leftMat) (N:=actualMat) (i:=i) (k:=ce k)).trans (norm_all i (ce k))
  rcases k with j | j
  · exact he.trans (typedPivot i j)
  · exact he.trans (typedFree i j)
#print axioms exact_all
#print axioms typed_normalized
'''
put(an('All'),ns,s)
s=head(ns,an('All'),'BandNormalizedKernelBridge1200')+f'''
local instance : Fact (Nat.Prime 1009) := ⟨by decide +kernel⟩
theorem actual_arm_containment1552 (z : Fin 57 → ZMod 1009)
    (hz : armsZero1422 actualX actualY (rawMark {m}) (fun j i => fullN.mulVec z (j,i))) :
    ∃ w, z = hMark.mulVec w := by
  have hk : actualMat.mulVec z = 0 := by
    funext i
    change (∑ k : Fin 57, (am i k : ZMod 1009) * z k) = 0
    simpa only [exact_all] using selected_zero1552 {m} z hz i
  exact ⟨fun f => z (ce (.inr f)),
    (RectangularH3.LowDeficit.BAND.kernel_reconstruct_of_normalized_table1200
      actualMat hMark leftMat ce hfree typed_normalized z hk).symm⟩
#print axioms actual_arm_containment1552
'''
put(an('Done'),ns,s)
