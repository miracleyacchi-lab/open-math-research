from pathlib import Path as P
import numpy as np,json,hashlib,fcntl,tarfile,io,os
d=P(__file__).parent;p=d.parent;q=p/'selected';ks=d/'another-genuine-696-one-local-chart-with-660-physical-unit-marks-and-two-spoke-columns';invdir=p/'git-u2-all-twenty-one-real-beforechosen-696-35-by-42-on-same-mark'/'owner';h=lambda v:hashlib.sha256(v).hexdigest()
def put(f,v):
 f.parent.mkdir(parents=True,exist_ok=True)
 if f.exists():assert f.read_bytes()==v
 else:f.write_bytes(v)
def arr(rs,w):
 return '#['+',\n'.join(hex(sum(int(x)<<(w*j) for j,x in enumerate(row))) for row in rs)+']'
def rsrc(v):return next(f.stem for f in q.glob(v)if '.audit.'not in f.name)
X=np.load(ks/'unscaled36original-x-last13-hub-is-one.npy').astype(int);Y=np.load(ks/'unscaled36original-y55.npy').astype(int);g=np.arange(13,55)%13;pr=1009
base='U2OneOriginalIntegerTableForTheWholeTrueTwoSpoke696RankRosterDefinesEveryOneOfTheActualTwentyOneNativeOwnerPolynomialsOnTheSameThirtyFiveByFortyTwoLabelsDec27'
x='''import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Matrix.Basic
namespace RectangularH3.Gale.PhysicalTwoSpoke696Dec27
open Matrix
def markedXRows : Array Nat:=XARR
def markedYRows : Array Nat:=YARR
def coeffEntry(q:Array Nat)(i j:Nat):Nat:=(q[i]!.shiftRight (10*j))%1024
def trueX696(t:Fin 36)(i:Fin 13):ℤ:=coeffEntry markedXRows t.val i.val
def trueY696(t:Fin 36)(j:Fin 55):ℤ:=coeffEntry markedYRows t.val j.val
def owner696(t:Fin 21):Fin 36:=⟨t.val,by have :=t.isLt;omega⟩
def other696(t:Fin 21)(s:Fin 35):Fin 36:=
 ⟨if s.val<t.val then s.val else s.val+1,by split <;> have :=s.isLt <;> omega⟩
def col696(j:Fin 42):Fin 55:=⟨13+j.val,by have :=j.isLt;omega⟩
def leaf696(j:Fin 42):Fin 13:=⟨(13+j.val)%13,Nat.mod_lt _ (by decide)⟩
def anchor696(j:Fin 42):Fin 55:=⟨(leaf696 j).val,by have :=(leaf696 j).isLt;omega⟩
/-- Coefficients in Z before reducing at the prime or specializing to C. -/
def originalIntegerOwnerCross696 (t:Fin 21)(s:Fin 35)(j:Fin 42):ℤ:=
 let v:=other696 t s;let u:=owner696 t;let g:=leaf696 j;let a:=anchor696 j;let b:=col696 j
 (trueX696 v g-trueX696 u g)*(trueY696 v b*trueY696 u a-trueY696 v a*trueY696 u b)
def originalAuxMod696 (t:Fin 21):Matrix (Fin 35) (Fin 42) (ZMod 1009):=
 fun s j=>(originalIntegerOwnerCross696 t s j:ZMod 1009)
theorem each_other_original_node_label_is_different_from_the_chosen_owner(t:Fin 21)(s:Fin 35):
 other696 t s≠owner696 t:=by
 intro e
 have eq:=congrArg Fin.val e
 change (if s.val<t.val then s.val else s.val+1)=t.val at eq
 split at eq <;> omega
theorem every_original_dense_row_except_this_owner_occurs_among_the_same_thirty_five(t:Fin 21)(w:Fin 36)(hn:w≠owner696 t):
 ∃s:Fin 35,other696 t s=w:=by
 have h:w.val≠t.val:=fun a=>hn (Fin.ext a)
 by_cases lt:w.val<t.val
 · use ⟨w.val,by have :=t.isLt;omega⟩
   apply Fin.ext
   change (if w.val<t.val then w.val else w.val+1)=w.val
   rw [if_pos lt]
 · let s:Fin 35:=⟨w.val-1,by have :=w.isLt;omega⟩
   use s
   apply Fin.ext
   have sl:s.val=w.val-1:=rfl
   change (if s.val<t.val then s.val else s.val+1)=w.val
   rw [if_neg (by omega),sl]
   omega
end RectangularH3.Gale.PhysicalTwoSpoke696Dec27
'''.replace('XARR',arr(X,10)).replace('YARR',arr(Y,10));put(q/(base+'.lean'),x.encode())
pm=rsrc('U2AllLiteralSparseNativeF1009RowProducts*ExplicitPackedArgsR2.lean')
t=0;ot=np.delete(np.arange(36),t);dim=Y[t,13:]*Y[t,g]%pr
N=(X[ot][:,g]-X[t,g])*(Y[ot,13:]*Y[t,g]-Y[ot][:,g]*Y[t,13:])%pr
inv=np.load(invdir/('%02d-inverse-of-the-true-35-original-rows.npy'%t)).astype(int)
L=np.array([pow(int(y),-1,pr)for y in dim[:35]])[:,None]*inv%pr;C=L@N%pr;Quo=(L@N-C)//pr
assert np.array_equal(C[:,:35],np.eye(35,dtype=int)) and (Quo>=0).all() and (Quo<4194304).all()
pilot='U2TheFirstOfTwentyOneActualOriginalBeforemarkedCrossRowsAt696CarriesItsOnlyGenuineThirtyFiveByFortyTwoInputAndItsExactLeftInverseDec27'
s=f'import {base}\nimport {pm}\nnamespace RectangularH3.Gale.PhysicalTwoSpoke696Dec27\nopen RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 RectangularH3.Packet.G29Packed Matrix\nopen scoped BigOperators\nnamespace FirstOwner' # use unique fully exposed theorem names in main namespace only
s=s.replace('\nnamespace FirstOwner','\n')
for name,ar,w in [('B00',N,10),('L00',L,10),('C00',C,10),('Q00',Quo,22),('W00',N,32)]:s+=f'def {name} : Array Nat:='+arr(ar,w)+'\n'
s+='''set_option maxRecDepth 25000
set_option maxHeartbeats 9000000
theorem original_actual_owner_zero_at696_its_literal_thirtyfive_by_thirtyfive_left_inverse_checks_its_own_true_pivot_rows_without_reducing_the_nodal_space_again :
 nativeMatrix 35 35 L00 * nativeMatrix 35 42 B00 = nativeMatrix 35 42 C00:=by
 apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (by decide) L00 B00 C00 Q00 W00
 · decide +kernel
 · decide +kernel
end RectangularH3.Gale.PhysicalTwoSpoke696Dec27
'''
put(q/(pilot+'.lean'),s.encode())
shard='U2TheFirstSevenOfTheActualThirtyFiveRowsOfTheFirstOriginal696OwnerAreTheIntEvaluationsAtTheirOwnRealMarksNotARowEquivalentInputDec27'
s=f'import {pilot}\nnamespace RectangularH3.Gale.PhysicalTwoSpoke696Dec27\nopen RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27\nset_option maxRecDepth 25000\nset_option maxHeartbeats 7000000\n'
s+='''theorem actual_first_seven_beforemarked_rows_of_owner_zero_at696_are_their_true_original_complex_reducible_integer_polynomial_entries_precisely :
 ∀s:Fin 7,∀j:Fin 42,(originalAuxMod696 0 (⟨s.val,by have :=s.isLt;omega⟩:Fin 35) j).val =
 (nativeMatrix 35 42 B00 (⟨s.val,by have :=s.isLt;omega⟩:Fin 35) j).val:=by decide +kernel
end RectangularH3.Gale.PhysicalTwoSpoke696Dec27
''';put(q/(shard+'.lean'),s.encode())
F=d/'original696-one-lane-heavy-queue.json'
with(d/'queue-configuration-source-additions.lock').open('a')as l:
 fcntl.flock(l,fcntl.LOCK_EX);r=F.read_bytes();o=json.loads(r);put(d/'immutable-queue-snapshots'/(h(r)+'.json'),r);ns={e['name']for e in o}
 for nm,prx,req in [(base,9.912,[]),(pilot,9.917,[base,pm]),(shard,9.918,[pilot])]:
  if nm not in ns:o.append(dict(name=nm,priority=prx,action='warm',requires=req))
 tmp=F.with_suffix('.one-true-integer-physical-696-cross35-pilot');tmp.write_text(json.dumps(o,indent=2)+'\n');tmp.replace(F)
data={'generator.py':P(__file__).read_bytes(),'input.json':json.dumps({'true696integer-mark-preLean':'459a0bc3d614c12106bc0e4439fd68069c6e8fb0b93752eda95ccddb097526d5','prior-21-inputs':'4f6915a60b1a2ffc2d1d5527d78d6db48e8a66016572d90fca8f651f8d36e1ec','selected_owner':0,'all_other_20_duplicated':False,'status':'source-only'},indent=2).encode()}
for mn in [base,pilot,shard]:data['source/'+mn+'.lean']=(q/(mn+'.lean')).read_bytes()
data['SHA256SUMS']=''.join(h(v)+'  '+n+'\n'for n,v in sorted(data.items())).encode();A=p/'H3-U2-One-Physical-Integral-Row-Definition-For-All-Twenty-One-696-Owners-and-Only-One-Genuine-35-By-42-Native-Check-Pilot-Source-Only-Dec27.tar.xz';G=p/'git-u2-integral-21-real-marks-one-35by42-pilot'
with tarfile.open(A,'x:xz')as f:
 for n,v in sorted(data.items()):i=tarfile.TarInfo(n);i.size=len(v);f.addfile(i,io.BytesIO(v))
for n,v in data.items():put(G/n,v)
os.link(A,G/A.name);print(A.name,A.stat().st_size,len(data),h(A.read_bytes()))
