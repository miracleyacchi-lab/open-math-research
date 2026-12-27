from pathlib import Path as P
import numpy as np,hashlib,json,sys
d=P(__file__).resolve().parent;p=d.parent;q=p/'selected';z=d/'all-four-real-physical-source-level-certificates';s=d/'candidate-202612270120';j=int(sys.argv[1]);assert j in (0,1,2)
cat=json.loads((z/'manifest.json').read_bytes())['catalog']
reader='U2AllLiteralSparseNativeF1009RowProductsCanBeAuditedInOneExactIntegerWordPerPhysicalRowWithoutRecheckingTheFullMarkedTensorRankDec27ExplicitPackedArgsR2'
base='U2EveryNativeOriginalOwnerAtThe696MarksUsesItsOneImmutableSevenColumnPhysicalPlaneAndTheFourNativeSendersTheirOwnLastThreeFreeCoordinatesDec27'
proj='U2TheOriginalThreeTrueFourBySeventyFourReceiverQuotientsAtThe696MarksSeeExactlyFourInitialPhysicalImagesWithOneSharedLastOwnerSlotNative63Dec27'
pre='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27'
def wr(name,src):
 f=q/(name+'.lean')
 if f.exists():assert f.read_text()==src
 else:f.write_text(src)
def ar(n,A,b):return 'def '+n+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(int(t)<<(b*i)for i,t in enumerate(r)),'x') for r in A)+']\n'
st=f'U2NativeReceiver{j}AtThe696OriginalPointsActualThreeSeventyColumnOwnerBlockAndGenuineFourQuotientWithThePinnedOriginalPhysicalLeftInverseDec27'
v='import '+reader+'\nimport '+base+'\nimport '+proj+'\nnamespace '+pre+'\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\nopen scoped BigOperators\nset_option maxHeartbeats 9000000\nset_option maxRecDepth 18000\n'
shapes=[]
for mode,k0 in [(5,'05-original-receiver-four-annihilating-quotients'),(6,'06-original-receiver-seventy-independent')]:
 key=k0+'-'+str(2*j);f=z/(key+'.npz');assert hashlib.sha256(f.read_bytes()).hexdigest()==cat[key]['sha256']
 with np.load(f)as dat:L,A,C=(dat[i].astype('int64') for i in ['left','right','res'])
 assert np.array_equal(A,np.concatenate(np.load(s/'planes.npy')[21*j:21*j+10],axis=1)[:A.shape[0]])
 if mode==5:assert np.array_equal(L,np.load(s/'receiverQuot.npy')[j])and not C.any()
 else:assert np.array_equal(C,np.eye(70,dtype=int))
 T=L@A;Q=T//1009;assert np.array_equal(T,1009*Q+C)
 pref=f'rc{j}mode{mode}';m,k=L.shape;n=C.shape[1];shapes.append([mode,m,k,n,pref])
 for name,mat,bits in [('L',L,10),('A',A,10),('C',C,10),('Q',Q,22),('W',A,32)]:v+=ar(pref+name,mat,bits)
v+=f'''def receiver{j}FirstSeventyNativeRows (i:Fin 70):Fin 74:=⟨i.val,by omega⟩
theorem receiver{j}_two_pinned_original_right_05_and_06_inputs_are_exactly_the_same_ten_selected_696_owner_planes_and_their_same_first_seventy_rows_dec27
 (i:Fin 74)(k:Fin 70):nativeMatrix 74 70 rc{j}mode5A i k=originalReceiverBlock696 {j} i k:=by
 have ok:∀(i:Fin 74)(k:Fin 70),ZMod.val (nativeMatrix 74 70 rc{j}mode5A i k)=ZMod.val (originalReceiverBlock696 {j} i k):=by decide +kernel
 exact ZMod.val_injective 1009 (ok i k)
theorem receiver{j}_true_native_q_and_leftinverse_receipts_use_the_exact_same_chosen_four_by_74_and_first_70_by_70_physical_matrices_from_the_unchanged_696_marks_dec27:
 nativeMatrix 4 74 rc{j}mode5L=receiverFourQuotient696 {j} ∧
 nativeMatrix 70 70 rc{j}mode6A=(nativeMatrix 74 70 rc{j}mode5A).submatrix receiver{j}FirstSeventyNativeRows id:=by
 have a:∀(i:Fin 4)(k:Fin 74),ZMod.val (nativeMatrix 4 74 rc{j}mode5L i k)=ZMod.val (receiverFourQuotient696 {j} i k):=by decide +kernel
 have b:∀(i k:Fin 70),ZMod.val (nativeMatrix 70 70 rc{j}mode6A i k)=ZMod.val (nativeMatrix 74 70 rc{j}mode5A (receiver{j}FirstSeventyNativeRows i) k):=by decide +kernel
 exact ⟨Matrix.ext fun i k=>ZMod.val_injective 1009 (a i k),Matrix.ext fun i k=>ZMod.val_injective 1009 (b i k)⟩
end {pre}
'''
wr(st,v)
generated=[]
# Only distinct chunks on this one receiver (6 chunks for each phase); complete original width in each row.
for mode,m,k,n,pref in shapes:
 pieces=[]
 for off in range(0,max(m,k),14):
  kw=min(14,max(0,k-off));mw=min(14,max(0,m-off));name=f'U2NativeReceiver{j}Original696ActualReceipt{mode}LocalNativeRowOffset{off}Dec27';decl=f'original696_native_receiver{j}_phase{mode}_actual_word_receipt_at_offset{off}_dec27'
  args=[]
  if kw:args.append(f'(∀u:Fin {kw},pack 4294967296 (List.ofFn (fun w:Fin {n}=>res10 {pref}A[{off}+u.val]! w.val))={pref}W[{off}+u.val]!)')
  if mw:args.append(f'(∀u:Fin {mw},dotCompressed {pref}W {k} 0 {pref}L[{off}+u.val]!=pack 4294967296 (List.ofFn (fun w:Fin {n}=>res10 {pref}C[{off}+u.val]! w.val))+1009*pack 4294967296 (List.ofFn (fun w:Fin {n}=>quotient22 {pref}Q[{off}+u.val]! w.val)))')
  txt='import '+st+'\nnamespace '+pre+'\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27\nset_option maxHeartbeats 6500000\nset_option maxRecDepth 16000\ntheorem '+decl+':\n '+' ∧ '.join(args).replace(']!=pack',']! =pack')+':=by decide +kernel\nend '+pre+'\n'
  wr(name,txt);pieces.append([off,kw,mw,name,decl]);generated.append(name)
 out=''.join('import '+w[3]+'\n'for w in pieces)+'namespace '+pre+'\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\ntheorem '+f'original696_receiver{j}_true_original_native_stage_{mode}_matrix_product_has_its_literal_scalar_output_dec27 :\n nativeMatrix {m} {k} {pref}L*nativeMatrix {k} {n} {pref}A=nativeMatrix {m} {n} {pref}C:=by\n apply exact_packed_native_words_imply_every_original_entry_of_the_true_f1009_matrix_product_dec27 (W:={pref}W) (Q:={pref}Q) (by decide)\n'
 for left,size in [(True,k),(False,m)]:
  out+=' · intro i\n'
  for off,kw,mw,fn,decl in pieces:
   l=kw if left else mw
   if not l:continue
   last=off+l-1;suff=('.1'if left else'.2') if kw and mw else''
   out+=f'   by_cases b{last}:i.val≤{last}\n   · let h:Fin {l}:=⟨i.val-{off},by omega⟩\n     have e:{off}+h.val=i.val:=by dsimp [h];omega\n     simpa only [e] using {decl}{suff} h\n'
  out+='   omega\n'
 out+='end '+pre+'\n';name=f'U2TheTrueNative696Receiver{j}OriginalPhysicalPackedProduct{mode}IsTheFullExactMatrixReceiptDec27';wr(name,out);generated.append(name)
print('receiver',j,'exact native shapes',shapes,'base bytes',len(v),'new dependent files',len(generated),'NO new independent K claimed')
