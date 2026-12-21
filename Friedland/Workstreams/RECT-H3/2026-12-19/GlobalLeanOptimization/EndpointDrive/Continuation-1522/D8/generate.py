from pathlib import Path
import sys,re,numpy as np
src=Path(sys.argv[1]);z=np.load(src/'D8-coordinate-seed1.npz')
rng=lambda s: np.arange(s)
p=1009
def rref(M):
 A=M.copy()%p;m=len(A)
 for i in range(m):
  k=i+np.flatnonzero(A[i:,i])[0]; A[[i,k]]=A[[k,i]]
  A[i]=A[i]*pow(int(A[i,i]),-1,p)%p
  v=A[:,i].copy();v[i]=0; A=(A-np.outer(v,A[i]))%p
 return A
X,Y,W,J,F,N=(z[k].astype(np.int64) for k in ('mark_x','mark_y','W','pair_pivots','pair_free','pair_N'))
A=X[:,W[:,0]]*Y[:,W[:,1]]
assert np.array_equal(A%p,z['pair'])
T=rref(np.hstack([A[:,J],np.eye(57,dtype=np.int64)]))
assert np.array_equal(T[:,:57],np.eye(57,dtype=np.int64))
U=T[:,57:];prod=U@A; R=prod%p;Q=prod//p
assert np.array_equal(R[:,J],np.eye(57,dtype=np.int64))
assert np.array_equal(R[:,F],-N[J]%p) and np.array_equal(N[F],np.eye(57,dtype=np.int64))
assert Q.max()<2**26
rows=np.concatenate([z['coordinates'],W]);tags=np.concatenate([z['nonmark_labels'],z['mark_labels']]);pts=13*rows[:,1]+rows[:,0]
assert np.array_equal(np.sort(pts),rng(494)) and np.array_equal(np.sort(tags),rng(437))
assert list(z['mark_labels'])==list(range(375,383))+list(range(49))
def arr(a): return '#['+','.join(str(int(v)) for v in a)+']'
def words(a,w): return '#['+','.join(hex(sum(int(v)<<(w*i) for i,v in enumerate(row))) for row in a)+']'
ns='RectangularH3.D8Coordinate1522'
def head(*imports): return '\n'.join('import '+s for s in imports)+f'\nnamespace {ns}\nopen Matrix\nopen scoped BigOperators\nset_option maxRecDepth 30000\nset_option maxHeartbeats 6000000\n'
def write(name,s):Path(name+'.lean').write_text(s+f'\nend {ns}\n')
h=head('GaleCoordinateComplement1458')
for name,data,width in [('xs',X,10),('ys',Y,10),('us',U,10),('rs',R,10),('qs',Q,26),('ws',A,36),('ns',N[J],10)]:
 h+=f'private def {name} : Array Nat := {words(data,width)}\n'
h+=f'private def ci : Array Nat := {arr(W[:,0])}\nprivate def cj : Array Nat := {arr(W[:,1])}\n'
h+='''def cell (w : Fin 114) : Fin 38 × Fin 13 :=
  (⟨cj[w.val]! % 38, Nat.mod_lt _ (by decide)⟩,
   ⟨ci[w.val]! % 13, Nat.mod_lt _ (by decide)⟩)
def x (i : Fin 57) (j : Fin 13) : Nat := (xs[i.val]! >>> (10*j.val)) % 1024
def y (i : Fin 57) (j : Fin 38) : Nat := (ys[i.val]! >>> (10*j.val)) % 1024
def physicalNat (i : Fin 57) (w : Fin 114) : Nat := y i (cell w).1 * x i (cell w).2
def physical (i : Fin 57) (w : Fin 114) : ZMod 1009 :=
  (y i (cell w).1 : ZMod 1009) * (x i (cell w).2 : ZMod 1009)
def u (i j : Fin 57) : Nat := (us[i.val]! >>> (10*j.val)) % 1024
def rhs (i : Fin 57) (w : Fin 114) : Nat := (rs[i.val]! >>> (10*w.val)) % 1024 % 1009
def quo (i : Fin 57) (w : Fin 114) : Nat := (qs[i.val]! >>> (26*w.val)) % 67108864
def word (i : Fin 57) : Nat := ws[i.val]!
def topN (i j : Fin 57) : Nat := (ns[i.val]! >>> (10*j.val)) % 1024 % 1009
'''
write('D8CoordData1522',h)
h=head('D8CoordData1522')
for name,data in [('pts',pts),('ipt',np.argsort(pts)),('tags',tags),('itags',np.argsort(tags))]:
 h+=f'private def {name} : Nat := {hex(sum(int(q)<<(9*i) for i,q in enumerate(data)))}\n'
roster=(src/'BandCoordinateRoster1458.lean').read_text()
roster=roster[roster.index('private def fwd'):roster.index('#print axioms')]
for a,b in {'169':'494','118':'380','51':'114','135':'437','17':'57','Fin 13 × Fin 13':'Fin 38 × Fin 13','(m := 13) (n := 13)':'(m := 38) (n := 13)','Fin 13 → Fin 13 → ZMod':'Fin 38 → Fin 13 → ZMod','rawY : Fin 380 ⊕ Fin 57 → Fin 13':'rawY : Fin 380 ⊕ Fin 57 → Fin 38'}.items(): roster=re.sub(r'(?<!\d)'+re.escape(a)+r'(?!\d)',b,roster) if a.isnumeric() else roster.replace(a,b)
# Use benchmark namespace's dimensions and build executable same-label placements.
for key in ('itags','tags','pts','ipt'):
 roster=roster.replace(f'{key}[i.val]!',f'(({key} >>> (9*i.val)) % 512)')
h+=roster+'''def actualX (t : Fin 437) := rawX (labelEquiv.symm t)
def actualY (t : Fin 437) := rawY (labelEquiv.symm t)
#print axioms raw_pair_restriction1458
'''
write('D8CoordRoster1522',h)
h=head('D8CoordRoster1522','D8GaleRepresentatives1353')+'''open RectangularH3.Case3aD8Gale in
theorem big_mark1522 (j : I8) : labelEquiv (.inr (finSumFinEquiv j)) = e8 j := by
  exact (show ∀ j : I8, labelEquiv (.inr (finSumFinEquiv j)) = e8 j by decide +kernel) j
open RectangularH3.Case3aD8Gale in
theorem small_mark1522 (j : I2) :
    labelEquiv (.inr ((finSumFinEquiv j).castLE (by decide))) = e2 j := by
  exact (show ∀ j : I2, labelEquiv (.inr ((finSumFinEquiv j).castLE (by decide))) = e2 j by decide +kernel) j
#print axioms big_mark1522
#print axioms small_mark1522
'''
write('D8CoordLabels1522',h)
h=head('D8CoordData1522','PackedMatMul1312')
h+='''open RectangularH3.Packet.G29Packed
abbrev beta : Nat := 68719476736
theorem norm_handler1522 (i : Fin 57)
    (hw : ∀ k : Fin 57, pack beta (List.ofFn (physicalNat k)) = word k)
    (he : (∑ k : Fin 57, u i k * word k) =
      pack beta (List.ofFn (rhs i)) + 1009 * pack beta (List.ofFn (quo i))) (w : Fin 114) :
    (∑ k : Fin 57, (u i k : ZMod 1009) * physical k w) = (rhs i w : ZMod 1009) := by
  have hbound (v : Fin 114) : (∑ k : Fin 57, u i k * physicalNat k v) < beta := by
    calc
      _ ≤ ∑ _k : Fin 57, 1023 * (1023 * 1023) := by
        apply Finset.sum_le_sum
        intro k _
        have hu : u i k < 1024 := by unfold u; exact Nat.mod_lt _ (by decide)
        have hx : x k (cell v).2 < 1024 := by unfold x; exact Nat.mod_lt _ (by decide)
        have hy : y k (cell v).1 < 1024 := by unfold y; exact Nat.mod_lt _ (by decide)
        exact Nat.mul_le_mul (Nat.le_of_lt_succ hu)
          (Nat.mul_le_mul (Nat.le_of_lt_succ hy) (Nat.le_of_lt_succ hx))
      _ < beta := by decide +kernel
  have hp := zmod_product_row_of_exact_pack (by decide : 0 < beta) (u i)
    physicalNat (rhs i) (quo i) hbound
    (fun _ => Nat.mod_lt _ (by decide)) (fun k => by
      have hq : quo i k < 67108864 := Nat.mod_lt _ (by decide)
      have hr : rhs i k < 1009 := Nat.mod_lt _ (by decide)
      change _ < 68719476736
      omega)
    (by simpa only [hw] using he) w
  simpa only [physicalNat, physical, Nat.cast_mul] using hp
#print axioms norm_handler1522
'''
write('D8CoordPack1522',h)
edges=[0,8,16,24,32,40,48,57]
for lo,hi in zip(edges,edges[1:]):
 m=hi-lo; ident=f'{lo}to{hi}'
 h=head('D8CoordPack1522')+'open RectangularH3.Packet.G29Packed\n'
 h+=f'''def row{ident} (i : Fin {m}) : Fin 57 := ⟨{lo}+i.val, by have := i.isLt; omega⟩
theorem words{ident} (i : Fin {m}) :
    pack beta (List.ofFn (physicalNat (row{ident} i))) = word (row{ident} i) :=
  (show ∀ i : Fin {m}, pack beta (List.ofFn (physicalNat (row{ident} i))) =
    word (row{ident} i) by decide +kernel) i
theorem packed{ident} (i : Fin {m}) :
    (∑ k : Fin 57, u (row{ident} i) k * word k) =
    pack beta (List.ofFn (rhs (row{ident} i))) + 1009 * pack beta (List.ofFn (quo (row{ident} i))) :=
  (show ∀ i : Fin {m}, (∑ k : Fin 57, u (row{ident} i) k * word k) =
    pack beta (List.ofFn (rhs (row{ident} i))) + 1009 * pack beta (List.ofFn (quo (row{ident} i))) by decide +kernel) i
#print axioms words{ident}
#print axioms packed{ident}
'''
 write('D8CoordBlock'+ident+'1522',h)
