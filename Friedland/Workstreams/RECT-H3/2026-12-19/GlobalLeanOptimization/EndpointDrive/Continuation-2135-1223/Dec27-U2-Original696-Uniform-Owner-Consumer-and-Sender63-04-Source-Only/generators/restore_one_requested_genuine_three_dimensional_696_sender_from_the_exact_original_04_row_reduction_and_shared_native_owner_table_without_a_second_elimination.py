from pathlib import Path as P
import numpy as np,json,hashlib,sys
d=P(__file__).resolve().parent;q=d.parent/'selected';z=d/'all-four-real-physical-source-level-certificates';s=d/'candidate-202612270120';j=int(sys.argv[1]);assert j in range(4);r=[1,3,5,6][j];idx=json.loads((z/'manifest.json').read_bytes());tag='04-sender-original-free-three-'+str(r);f=z/(tag+'.npz');assert hashlib.sha256(f.read_bytes()).hexdigest()==idx['catalog'][tag]['sha256']
with np.load(f)as dat:L,A,C=(dat[t].astype('int64')for t in ['left','right','res'])
Z=np.load(s/('senderZ%d.npy'%r)).astype('int64');P0=np.load(s/'planes.npy');sp=idx['senders'][j];pr=sp['rows'];assert sp['columns']==list(range(77))and sorted(pr)==list(range(74)),sp
M=np.concatenate(P0[74*r//7:74*(r+1)//7],axis=1)
assert np.array_equal(M[pr],A) and np.array_equal(C[:,:74],np.eye(74)) and np.array_equal(C[:,74:],-Z[:74]%1009) and np.array_equal(Z[74:],np.eye(3));N=L@A;Q=N//1009;assert np.array_equal(N,1009*Q+C)
def write(n,t):
 f=q/(n+'.lean')
 if f.exists():assert f.read_text()==t
 else:f.write_text(t)
def ar(n,mat,b):return 'def '+n+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(int(t)<<(b*i)for i,t in enumerate(r)),'x')for r in mat)+']\n'
base='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27';pack='U2AllLiteralSparseNativeF1009RowProductsCanBeAuditedInOneExactIntegerWordPerPhysicalRowWithoutRecheckingTheFullMarkedTensorRankDec27ExplicitPackedArgsR2';gp='U2EveryActuallyVerifiedLeftRowReductionOnTheOriginalSparseF1009StackProvidesAllAndOnlyTheNeededForwardKernelCoordinatesWithoutASecondFullRankComputationDec27';ns='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27';prefix=f'sender{j}real04'
nbase=f'U2OriginalNative696Sender{j}BeforeAnyReceiverUsesItsOwnOriginal74RowsOfTheUnchangedOwnerBlockAndItsExactThreeFinalFreeCoordinatesDec27'
v=f'import {base}\nimport {pack}\nimport Mathlib.Logic.Equiv.Fin.Basic\nnamespace {ns}\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\nset_option maxHeartbeats 7000000\nset_option maxRecDepth 16000\n'
for n,mat,b in [('L',L,10),('A',A,10),('C',C,10),('Q',Q,22),('W',A,32)]:v+=ar(prefix+n,mat,b)
v+=ar(prefix+'RowOrder',[pr],10)+f'''
def native04Sender{j}Row(i:Fin 74):Fin 74:=⟨digit10 {prefix}RowOrder[0]! i.val%74,Nat.mod_lt _ (by decide)⟩
def native04Sender{j}Pivot(i:Fin 74):Fin 77:=⟨i.val,by omega⟩
def native04Sender{j}Free(i:Fin 3):Fin 77:=⟨74+i.val,by omega⟩
theorem native696_sender{j}_has_the_true_74_incoming_owner_row_selections_and_the_genuine_first_74_and_last_3_reduced_blocks_on_its_own_matrix_dec27:
 nativeMatrix 74 77 {prefix}A=(unweightedOriginalSenderBlock696 {j}).submatrix native04Sender{j}Row id ∧
 (nativeMatrix 74 77 {prefix}C).submatrix id (finSumFinEquiv:Fin 74⊕Fin 3≃Fin 77)=
  Matrix.fromCols (1:Matrix (Fin 74)(Fin 74) K) (-((fullSenderKernelThree696 {j}).submatrix native04Sender{j}Pivot id)):=by
 have a:∀(i:Fin 74)(k:Fin 77),ZMod.val (nativeMatrix 74 77 {prefix}A i k)=ZMod.val (unweightedOriginalSenderBlock696 {j} (native04Sender{j}Row i) k):=by decide +kernel
 have c:∀(i k:Fin 74),ZMod.val (nativeMatrix 74 77 {prefix}C i (native04Sender{j}Pivot k))=(if i=k then 1 else 0):=by decide +kernel
 have z:∀(i:Fin 74)(k:Fin 3),ZMod.val (nativeMatrix 74 77 {prefix}C i (native04Sender{j}Free k))=ZMod.val (-(fullSenderKernelThree696 {j} (native04Sender{j}Pivot i) k)):=by decide +kernel
 refine ⟨Matrix.ext fun i k=>ZMod.val_injective 1009 (a i k),?_⟩
 ext i k
 cases k with
 | inl k=>
  change nativeMatrix 74 77 {prefix}C i (native04Sender{j}Pivot k)=(1:Matrix (Fin 74)(Fin 74) K) i k
  apply ZMod.val_injective 1009;rw [c,Matrix.one_apply];split <;>rfl
 | inr k=>exact ZMod.val_injective 1009 (z i k)
end {ns}
'''
write(nbase,v);pieces=[]
for off in range(0,74,13):
 w=min(13,74-off);nm=f'U2Native696GenuineSender{j}Original04ForwardRows{off}Through{off+w-1}Dec27';dd=f'native_696_sender{j}_original04_witness_rows_{off}_{off+w-1}_dec27'
 src=f'''import {nbase}
namespace {ns}
open RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27
set_option maxHeartbeats 6500000
set_option maxRecDepth 18000
theorem {dd}:
 (∀i:Fin {w},pack 4294967296 (List.ofFn (fun k:Fin 77=>res10 {prefix}A[{off}+i.val]! k.val))={prefix}W[{off}+i.val]!) ∧
 (∀i:Fin {w},dotCompressed {prefix}W 74 0 {prefix}L[{off}+i.val]! =pack 4294967296 (List.ofFn (fun k:Fin 77=>res10 {prefix}C[{off}+i.val]! k.val))+1009*pack 4294967296 (List.ofFn (fun k:Fin 77=>quotient22 {prefix}Q[{off}+i.val]! k.val))):=by decide +kernel
end {ns}
'''
 write(nm,src);pieces.append((off,w,nm,dd))
join=f'U2EveryVectorInTheActualUnprojectedOriginalSender{j}KernelAtThe696TrueMarksIsTheLiteralThreeColumnChartAppliedToItsOwnLastThreeCoordinatesDec27'
v=''.join('import '+n+'\n'for _,_,n,_ in pieces)+'import '+gp+'\nnamespace '+ns+'\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\nopen scoped BigOperators\n'
v+=f'''theorem native_696_sender{j}_unprojected_original04_is_the_checked_entire_forward_matrix_product_dec27:
 nativeMatrix 74 74 {prefix}L*nativeMatrix 74 77 {prefix}A=nativeMatrix 74 77 {prefix}C:=by
 apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (W:={prefix}W) (Q:={prefix}Q) (by decide)
'''
for side in [1,2]:
 v+=' · intro i\n'
 for off,w,_,dn in pieces:
  last=off+w-1
  v+=f'   by_cases b{last}:i.val≤{last}\n   · let u:Fin {w}:=⟨i.val-{off},by omega⟩\n     have eq:{off}+u.val=i.val:=by dsimp [u];omega\n     simpa only [eq] using {dn}.{side} u\n'
 v+='   omega\n'
v+=f'''
theorem at_its_own_696_marks_native_sender_{j}_has_only_the_three_original_free_kernel_parameters_without_any_assumed_rank_or_supplied_projection_dec27
 (v:Fin 77→K)(zero:unweightedOriginalSenderBlock696 {j} *ᵥv=0):
 ∃s:Fin 3→K,v=fullSenderKernelThree696 {j} *ᵥs:=by
 classical
 obtain ⟨ev,red⟩:=native696_sender{j}_has_the_true_74_incoming_owner_row_selections_and_the_genuine_first_74_and_last_3_reduced_blocks_on_its_own_matrix_dec27
 let E:=nativeMatrix 74 77 {prefix}A;let T:=(fullSenderKernelThree696 {j}).submatrix native04Sender{j}Pivot id
 let o:(Fin 74⊕Fin 3)≃Fin 77:=finSumFinEquiv
 have gone:E *ᵥv=0:=by
  funext i;change (nativeMatrix 74 77 {prefix}A *ᵥv) i=0
  rw [ev];exact congrFun zero (native04Sender{j}Row i)
 have rec:((nativeMatrix 74 74 {prefix}L)*E).submatrix id o=Matrix.fromCols (1:Matrix (Fin 74)(Fin 74) K) (-T):=by
  change (nativeMatrix 74 74 {prefix}L * nativeMatrix 74 77 {prefix}A).submatrix id o=_
  rw [native_696_sender{j}_unprojected_original04_is_the_checked_entire_forward_matrix_product_dec27];exact red
 obtain ⟨s,main,free⟩:=every_verified_original_reduced_row_identity_forces_the_literal_kernel_vector_to_be_the_pivot_chart_of_its_own_free_source_coordinates_dec27 E (nativeMatrix 74 74 {prefix}L) T o rec v gone
 refine ⟨s,?_⟩;funext i
 obtain ⟨c,rfl⟩:=o.surjective i
 cases c with
 | inl i=>exact main i
 | inr k=>
  have fr:(fullSenderKernelThree696 {j}).submatrix native04Sender{j}Free id=1:=by
   ext x y;apply ZMod.val_injective 1009
   rw [Matrix.one_apply];change ZMod.val (fullSenderKernelThree696 {j} ⟨74+x.val,by omega⟩ y)=_
   rw [each_of_the_four_native_senders_uses_its_own_last_three_Gale_coordinates_as_the_actual_coordinate_vector_on_its_three_kernel_parameters_dec27];split <;>rfl
  calc v (o (.inr k))=s k:=free k
       _=((fullSenderKernelThree696 {j}).submatrix native04Sender{j}Free id *ᵥs) k:=by rw [fr,Matrix.one_mulVec]
       _=_:=rfl
end {ns}
'''
write(join,v);print('only sender',j,'row',r,nbase,join,'chunks',len(pieces),'no original row elimination recomputed; not independently K')
