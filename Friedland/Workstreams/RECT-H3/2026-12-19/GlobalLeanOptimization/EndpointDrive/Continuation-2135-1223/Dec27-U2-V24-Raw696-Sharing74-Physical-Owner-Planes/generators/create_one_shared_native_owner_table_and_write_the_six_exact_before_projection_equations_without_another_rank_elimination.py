from pathlib import Path as P
import numpy as np,hashlib,json
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';s=d/'candidate-202612270120';z=d/'all-four-real-physical-source-level-certificates'
idx=json.loads((z/'manifest.json').read_bytes())['catalog'];planes=np.load(s/'planes.npy').astype('int64');g=np.load(s/'G.npy').astype('int64');Z=np.stack([np.load(s/('senderZ%d.npy'%i)) for i in [1,3,5,6]]).astype('int64')
assert planes.shape==(74,74,7) and Z.shape==(4,77,3)
def rec(k):
 f=z/(k+'.npz');assert hashlib.sha256(f.read_bytes()).hexdigest()==idx[k]['sha256'];v=np.load(f);return [v[t].astype('int64')for t in ['left','right','res']]
def pack(name,V):
 A=list(map(int,V.flat));return 'def '+name+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(t<<(j*10)for j,t in enumerate(A[i:i+16])),'x')for i in range(0,len(A),16))+']\n'
def stable(name,src):
 f=q/(name+'.lean')
 if f.exists():assert f.read_text()==src
 else:f.write_text(src)
base='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27'
core=next(x.stem for x in q.glob('U2TheActualOriginalSparse696MarkTable*ExactFinCastR2.lean')if '.audit.'not in x.name)
v='import '+core+'''
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
set_option maxHeartbeats 3500000
set_option maxRecDepth 14000
'''+pack('oneOwner74SevenPlaneWords',planes)+pack('oneSenderBefore74ThreeWord',Z)+'''
/-- The SAME matrix of this owner, never chosen per receiver equation. -/
def ownerTruePlane696(o:Fin 74):Matrix (Fin 74) (Fin 7) K:=fun j h=>(digit696 oneOwner74SevenPlaneWords (518*o.val+7*j.val+h.val):K)
def fullSenderKernelThree696(z:Fin 4):Matrix (Fin 77) (Fin 3) K:=fun i h=>(digit696 oneSenderBefore74ThreeWord (231*z.val+3*i.val+h.val):K)
def sharedFreeSeven696(j:Fin 7):Fin 74:=⟨61+2*j.val,by omega⟩
def concreteReceiverSlot696(j:Fin 3)(q:Fin 10):Fin 74:=⟨21*j.val+q.val,by omega⟩
def concreteMatchedSlot696(j:Fin 3)(q:Fin 11):Fin 74:=⟨21*j.val+10+q.val,by omega⟩
def concreteLastSlot696(q:Fin 11):Fin 74:=⟨63+q.val,by omega⟩
def originalReceiverBlock696(j:Fin 3):Matrix (Fin 74) (Fin 70) K:=fun row col=>
 ownerTruePlane696 (concreteReceiverSlot696 j (⟨col.val/7,by omega⟩)) row (⟨col.val%7,Nat.mod_lt _ (by decide)⟩)
def unweightedOriginalSenderBlock696(j:Fin 4):Matrix (Fin 74) (Fin 77) K:=fun row col=>
 let m:Fin 11:=⟨col.val/7,by omega⟩
 let lab:Fin 74:=if h:j.val<3 then concreteMatchedSlot696 ⟨j.val,h⟩ m else concreteLastSlot696 m
 ownerTruePlane696 lab row (⟨col.val%7,Nat.mod_lt _ (by decide)⟩)
def weightedOriginalMatchedBlock696(j:Fin 3):Matrix (Fin 74) (Fin 77) K:=fun row col=>
 let lab:=concreteMatchedSlot696 j (⟨col.val/7,by omega⟩)
 (coefficient (⟨2*j.val,by omega⟩) lab)*ownerTruePlane696 lab row (⟨col.val%7,Nat.mod_lt _ (by decide)⟩)
theorem each_selected_native_owner_basis_from_the_same_original_696_point_set_has_its_seven_own_coordinate_slots_as_an_exact_identity_dec27:
 ∀(o:Fin 74)(i k:Fin 7),ZMod.val (ownerTruePlane696 o (sharedFreeSeven696 i) k)=(if i=k then 1 else 0):=by decide +kernel
theorem each_of_the_four_native_senders_uses_its_own_last_three_Gale_coordinates_as_the_actual_coordinate_vector_on_its_three_kernel_parameters_dec27:
 ∀(j:Fin 4)(i k:Fin 3),ZMod.val (fullSenderKernelThree696 j (⟨74+i.val,by omega⟩) k)=(if i=k then 1 else 0):=by decide +kernel
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
'''
stable(base,v)
before=next(x.stem for x in q.glob('U2TheOriginalThreeTrueFourBySeventyFour*Dec27.lean')if '.audit.'not in x.name)
# Verify only precise projection/member physical identity versus already returned 07 and 08. No fresh echelon.
for j in range(3):
 L,A,C=rec(f'07-true-six-edge-before-quotient-{j}-{j}')
 assert np.array_equal(A,Z[j])
 assert np.array_equal(L,np.concatenate([(g[2*j,o]*planes[o])%1009 for o in range(21*j+10,21*j+21)],axis=1))
 _,qA,_=rec(f'08-true-six-edge-after-quotient-{j}-{j}');assert np.array_equal(qA,C)
 _,R,C=rec(f'05-original-receiver-four-annihilating-quotients-{2*j}');assert np.array_equal(R,np.concatenate(planes[21*j:21*j+10],axis=1))
 _,R,C=rec(f'06-original-receiver-seventy-independent-{2*j}');assert np.array_equal(R,np.concatenate(planes[21*j:21*j+10],axis=1)[:70])
decl='U2TheMatchedBeforeQuotientMatricesOnTheGenuine696TableReallyAreTheOriginalWeightedOwnerSumsOfTheSameFourNativeSenderKernelsAndTheSlot63ProjectionUsesTheActualSeventhCoordinatesDec27'
v2='import '+base+'\nimport '+before+'''
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
theorem actual_last_original_slot63_and_its_seven_before_coordinates_are_identical_to_the_two_small_input_matrices_of_the_checked_common_last_sender_product_dec27:
 theGenuineNativePlane63=ownerTruePlane696 63 ∧
 sevenCoordinatesOfTheSameLastSender=(fullSenderKernelThree696 3).submatrix (fun i:Fin 7=>(⟨i.val,by omega⟩:Fin 77)) id:=by
 have a:∀(i:Fin 74)(k:Fin 7),ZMod.val (theGenuineNativePlane63 i k)=ZMod.val (ownerTruePlane696 63 i k):=by decide +kernel
 have b:∀(i:Fin 7)(k:Fin 3),ZMod.val (sevenCoordinatesOfTheSameLastSender i k)=ZMod.val (fullSenderKernelThree696 3 ⟨i.val,by omega⟩ k):=by decide +kernel
 exact ⟨Matrix.ext fun i k=>ZMod.val_injective 1009 (a i k),Matrix.ext fun i k=>ZMod.val_injective 1009 (b i k)⟩
'''
for j in range(3):
 v2+=f'''
theorem genuine_matched_owner_group_{j}_as_defined_using_the_unchanged_beforemarked_696_coefficient_table_applied_to_its_physical_sender_three_equals_its_exact_unprojected_image_dec27 :
 weightedOriginalMatchedBlock696 {j} * fullSenderKernelThree696 {j}=matchedBefore696 {j}:=by
 have checked:∀(i:Fin 74)(k:Fin 3),ZMod.val ((weightedOriginalMatchedBlock696 {j}*fullSenderKernelThree696 {j}) i k)=ZMod.val (matchedBefore696 {j} i k):=by decide +kernel
 exact Matrix.ext fun i k=>ZMod.val_injective 1009 (checked i k)
'''
v2+='end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27\n'
stable(decl,v2)
print(base,len(v),hashlib.sha256(v.encode()).hexdigest(),decl,len(v2),hashlib.sha256(v2.encode()).hexdigest())
