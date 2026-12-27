from pathlib import Path as P
import numpy as np,re,json,hashlib,sys
d=P(__file__).resolve().parent;p=d.parent;s=p/'selected';r=d/'all-four-real-physical-source-level-certificates';z=d/'candidate-202612270120';o=int(sys.argv[1]);assert 0<=o<74
J=json.loads((r/'manifest.json').read_bytes());F=J['owners'][o];rows=F['rows'];cols=F['columns']
def read(k):
 f=r/(k+'.npz');assert hashlib.sha256(f.read_bytes()).hexdigest()==J['catalog'][k]['sha256']
 with np.load(f)as t:return tuple(t[n].astype('int64') for n in ['left','right','res'])
def put(n,t):
 f=s/(n+'.lean')
 if f.exists():assert f.read_text()==t,f
 else:f.write_text(t)
def ar(n,vs,b):return 'def '+n+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(int(a)<<(b*i)for i,a in enumerate(r)),'x')for r in vs)+']\n'
A,U,R=read('02-owner-active-evaluation-%02d'%o);L,C,B=read('03-owner-native-seven-basis-%02d'%o)
assert np.array_equal(R[rows][:,cols],C);assert np.array_equal(U,np.load(z/'active148kernel74.npy'));X=A[rows]@U[:,cols];Y=L@C;assert np.array_equal(X%1009,C)and np.array_equal(Y%1009,B)
M=np.load(z/'planes.npy',mmap_mode='r')[o];assert np.array_equal(B[:,:67],np.eye(67)) and np.array_equal(B[:,67:],-M[cols[:67]].astype('int64')%1009)
ns='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27';op='open RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\n'
p2='U2TheOneCommonNative148CellPlaneGivesAll74TrueOwnerPolarRowProductsBy286ActualPhysicalNeighborIncidencesInsteadOfRepeating67Times148CellsAtEveryOwnerDec27'
pp='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27'
cp='U2OneUniformPhysicalConsumerAtThe696BeforechosenMarksSendsEachTrueOwnerOriginalGlobalAndPolarEquationsToItsSevenFixedNativeCoordinatesFromOnlyItsOwnChecked02And03ProductsDec27'
a=f'nativeOwner{o}Sparse286';n=f'U2Actual696Owner{o}OnlyIts286GenuinePolarEntriesAndItsOriginal67RowReductionIntoTheOneSharedNativeBasisDec27'
t=f'import {p2}\nimport {pp}\nnamespace {ns}\n'+op+'set_option maxRecDepth 15000\nset_option maxHeartbeats 5000000\n'
for n1,arr,b in [('C',C,10),('Q02',X//1009,22),('L03',L,10),('B',B,10),('Q03',Y//1009,22),('W03',C,32)]:t+=ar(a+n1,arr,b)
t+=f'''theorem the_fixed_true_696_owner{o}_last_seven_columns_and_first_67_columns_are_exactly_its_original_upper_kernel_rows_and_identity_dec27:
 (nativeMatrix 67 74 {a}B).submatrix id (finSumFinEquiv:Fin 67⊕Fin 7≃Fin 74)=
  Matrix.fromCols (1:Matrix (Fin 67)(Fin 67) K) (-((ownerTruePlane696 {o}).submatrix commonPolarPivot id)):=by
 have piv:∀(i j:Fin 67),ZMod.val (nativeMatrix 67 74 {a}B i ⟨j.val,by omega⟩)=(if i=j then 1 else 0):=by decide +kernel
 have fr:∀(i:Fin 67)(v:Fin 7),ZMod.val (nativeMatrix 67 74 {a}B i ⟨67+v.val,by omega⟩)=ZMod.val (-(ownerTruePlane696 {o} (commonPolarPivot i) v)):=by decide +kernel
 ext i j;cases j with
 | inl k=>
   change nativeMatrix 67 74 {a}B i ⟨k.val,by omega⟩=(1:Matrix (Fin 67)(Fin 67) K) i k
   apply ZMod.val_injective 1009
   rw [piv,Matrix.one_apply];by_cases e:i=k <;>simp [e]
 | inr k=>exact ZMod.val_injective 1009 (fr i k)
end {ns}
'''
put(n,t);parts=[]
for st in range(0,67,14):
 w=min(14,67-st);fn=f'U2ActualSparse696OriginalOwner{o}Native286AndRow03PairedRecord{st}Through{st+w-1}Dec27';dn=f'original_696_owner{o}_sparse_02_and_native_03_one_record_{st}_{st+w-1}_dec27'
 t=f'''import {n}
namespace {ns}
{op}set_option maxRecDepth 18000
set_option maxHeartbeats 6800000
theorem {dn}:
 (∀u:Fin {w},trueNativeSparseDot696 {o} (selectedPolarRow {o} (⟨{st}+u.val,by omega⟩))=
   pack 4294967296 (List.ofFn (fun j:Fin 74=>res10 {a}C[{st}+u.val]! j.val))+
   1009*pack 4294967296 (List.ofFn (fun j:Fin 74=>quotient22 {a}Q02[{st}+u.val]! j.val))) ∧
 (∀u:Fin {w},pack 4294967296 (List.ofFn (fun j:Fin 74=>res10 {a}C[{st}+u.val]! j.val))={a}W03[{st}+u.val]!) ∧
 (∀u:Fin {w},dotCompressed {a}W03 67 0 {a}L03[{st}+u.val]!=
   pack 4294967296 (List.ofFn (fun j:Fin 74=>res10 {a}B[{st}+u.val]! j.val))+
   1009*pack 4294967296 (List.ofFn (fun j:Fin 74=>quotient22 {a}Q03[{st}+u.val]! j.val))):=by decide +kernel
end {ns}
'''.replace(']!=',']! =').replace(']! =\n',']! =\n');put(fn,t);parts.append((st,w,fn,dn))
out=f'U2TheActualBeforechosen696Owner{o}ConsumesItsGenuineGlobalAndTwoPolarEquationsWithItsStoredOriginal02And03UntilOnlyItsSevenIdenticalOriginalCoordinatesRemainDec27'
t=''.join('import '+v+'\n'for _,_,v,_ in parts)+f'import {cp}\nnamespace {ns}\n'+op+'open scoped BigOperators\nnoncomputable section\n'
def cases(acc,side,indent,p):
 acc+=indent+'intro i\n'
 for st,w,n,dn in parts:
  ed=st+w-1;acc+=indent+f'by_cases b{ed}:i.val≤{ed}\n'+indent+f'· let u:Fin {w}:=⟨i.val-{st},by omega⟩\n'+indent+f'  have he:{st}+u.val=i.val:=by dsimp [u];omega\n'
  if p:acc+=indent+f'  have hv:(⟨{st}+u.val,by omega⟩:Fin 67)=i:=Fin.ext he\n'+indent+f'  simpa only [hv,he] using {dn}.{side} u\n'
  else:acc+=indent+f'  simpa only [he] using {dn}.{side} u\n'
 return acc+indent+'omega\n'
t+=f'''theorem all_bilinear_forms_passing_the_actual_696_equations_and_the_two_original_polars_for_native_owner{o}_have_its_original_forward_seven_column_chart_and_no_hidden_global_coordinates_dec27
 (F:Fin 55→Fin 14→K)(all:∀t:Fin 696,∑j:Fin 55,headY t j*(∑i:Fin 14,headX t i*F j i)=0)
 (right:∀i:Fin 14,∑j:Fin 55,headY (mark {o}) j*F j i=0)
 (left:∀j:Fin 55,∑i:Fin 14,headX (mark {o}) i*F j i=0):
 (∃v:Fin 7→K,actualFreeCoordinates696 F=ownerTruePlane696 {o} *ᵥv) ∧ (actualFreeCoordinates696 F=0→F=0):=by
 classical
 have native02:(true67Effective696 {o}).submatrix id actualNativeColumn696=nativeMatrix 67 74 {a}C:=by
  apply the_reused_original_148_plane_and_only_its_true_sparse_neighbor_products_prove_the_effective_matrix_on_a_true_marked_owner_dec27 {o} {a}C {a}Q02
'''
t=cases(t,'1','  ',True)
t+=f''' have native03:nativeMatrix 67 67 {a}L03*nativeMatrix 67 74 {a}C=nativeMatrix 67 74 {a}B:=by
  apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (W:={a}W03) (Q:={a}Q03) (by decide)
'''
for side in ('2.1','2.2'):
 tmp=cases('',side,'   ',False).splitlines();t+='  · '+tmp[0].strip()+'\n'+'\n'.join(tmp[1:])+'\n'
t+=f''' apply for_every_fixed_696_owner_its_original_global_and_two_polar_equations_give_the_exact_forward_chart_on_its_own_seven_original_entries_as_soon_as_its_two_literal_row_product_receipts_are_checked_dec27 {o} (nativeMatrix 67 67 {a}L03) ?_ F all right left
 have same:((nativeMatrix 67 67 {a}L03)*true67Effective696 {o}).submatrix id commonOwnerColumnOrder696=
  ((nativeMatrix 67 67 {a}L03)*(true67Effective696 {o}).submatrix id actualNativeColumn696).submatrix id (finSumFinEquiv:Fin 67⊕Fin 7≃Fin 74):=by
  ext i j; simp only [Matrix.submatrix_apply,Matrix.mul_apply,id_eq,actualNativeColumn696,Equiv.trans_apply,Equiv.symm_apply_apply]
 rw [same,native02,native03];exact the_fixed_true_696_owner{o}_last_seven_columns_and_first_67_columns_are_exactly_its_original_upper_kernel_rows_and_identity_dec27
end
end {ns}
'''
put(out,t);print(o,'one 67x74 incoming physical matrix reused as second-stage input,',len(parts),'combined row proofs, 286 real positions instead of 9,916, same native field and source, no new rank computation')
