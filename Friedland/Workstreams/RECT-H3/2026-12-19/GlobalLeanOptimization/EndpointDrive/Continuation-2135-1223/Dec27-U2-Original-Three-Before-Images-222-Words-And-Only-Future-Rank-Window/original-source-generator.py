from pathlib import Path as P
import numpy as np,json,hashlib,sys
d=P(__file__).resolve().parent;q=d.parent/'selected';s=d/'candidate-202612270120';raw=d/'all-four-real-physical-source-level-certificates';manifest=json.loads((raw/'manifest.json').read_bytes());H=lambda b:hashlib.sha256(b).hexdigest()
folder=d/'unissued-structured-three-actual-matched-before-edges';folder.mkdir(exist_ok=True);n='U2TheThreeTrueOriginalMatchedSenderImagesBeforeAnyProjectionAtThe696OriginalMarksAreTheirActualPhysicalWeightedBlocksTimesTheThreeUnchangedKernelBasesFrom222CheckedIntegralRowsDec27'
orig=next(q.glob('U2TheMatchedBeforeQuotientMatrices*Dec27CW2.lean')).read_text();ns='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27'
par=orig[:orig.index('theorem genuine_matched_owner_group_0')];par=par.replace('namespace '+ns,'import PackedMatMul1312\nnamespace '+ns,1)
par+='''open RectangularH3.Packet.G29Packed
open scoped BigOperators
private def originalBeforeRowQ696 (a:Array Nat)(i j:Nat):Nat:=(a[i]!/4194304^j)%4194304
private theorem truly_before696_matmul_of_checked_three_entry_row_words
 (L:Matrix (Fin 74)(Fin 77) K)(T:Matrix (Fin 77)(Fin 3) K)(C:Matrix (Fin 74)(Fin 3) K)
 (Q W:Array Nat)
 (word:∀i:Fin 77, pack 4294967296 (List.ofFn (fun j:Fin 3=>(T i j).val))=W[i.val]!)
 (bills:∀i:Fin 74,(∑t:Fin 77,(L i t).val*W[t.val]!)=
  pack 4294967296 (List.ofFn (fun k:Fin 3=>(C i k).val)) + 1009*pack 4294967296 (List.ofFn (fun k:Fin 3=>originalBeforeRowQ696 Q i.val k.val))):
 L*T=C:=by
 ext i k
 rw [Matrix.mul_apply]
 have counted:=zmod_matmul_of_exact_packed_rows1312 (B:=4294967296) (p:=1009) (by decide)
  (fun (i:Fin 74)(t:Fin 77)=>(L i t).val)
  (fun (t:Fin 77)(k:Fin 3)=>(T t k).val)
  (fun (i:Fin 74)(k:Fin 3)=>(C i k).val)
  (fun (i:Fin 74)(k:Fin 3)=>originalBeforeRowQ696 Q i.val k.val)
  (fun t=>W[t.val]!) word
  (by intro u k;calc
       _≤∑_v:Fin 77,(1008*1008:Nat):=Finset.sum_le_sum (fun v _=>Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt _)) (Nat.le_of_lt_succ (ZMod.val_lt _)))
       _<4294967296:=by decide +kernel)
  (by intro u k;exact ZMod.val_lt _)
  (by intro u k
      have h1:(C u k).val<1009:=ZMod.val_lt _
      have h2:originalBeforeRowQ696 Q u.val k.val<4194304:=Nat.mod_lt _ (by decide)
      omega) bills i k
 simpa only [ZMod.natCast_zmod_val] using counted
'''
def ar(name,vals):return 'private def '+name+':Array Nat:=#['+','.join('0x'+format(x,'x')for x in vals)+']\n'
def pack(row,b):return sum(int(v)<<(b*i) for i,v in enumerate(row))
pins={}
for j in range(3):
 k=f'07-true-six-edge-before-quotient-{j}-{j}';z=raw/(k+'.npz');assert H(z.read_bytes())==manifest['catalog'][k]['sha256']
 with np.load(z,allow_pickle=False) as g:L=g['left'].astype('int64');T=g['right'].astype('int64');C=g['res'].astype('int64')
 result=L@T;assert np.array_equal(result%1009,C)and T.shape==(77,3)and C.shape==(74,3);Q=result//1009;assert Q.max()<4194304 and result.max()<2**32
 W=[pack(row,32)for row in T];U=[pack(row,22)for row in Q]
 for i in range(74):assert sum(int(v)*w for v,w in zip(L[i],W))==pack(C[i],32)+1009*pack(Q[i],32)
 a=f'original696ActualMatchedWide{j}';par+=ar(a+'W',W)+ar(a+'Q',U)
 name=f'genuine_matched_owner_group_{j}_as_defined_using_the_unchanged_beforemarked_696_coefficient_table_applied_to_its_physical_sender_three_equals_its_exact_unprojected_image_dec27'
 par+=f'''theorem {name} :
 weightedOriginalMatchedBlock696 {j} * fullSenderKernelThree696 {j}=matchedBefore696 {j}:=by
 apply truly_before696_matmul_of_checked_three_entry_row_words _ _ _ {a}Q {a}W
 · decide +kernel
 · decide +kernel
'''
 pins[k]=H(z.read_bytes())
par+='end '+ns+'\n'
f=folder/(n+'.lean');b=par.encode()
if f.is_file():assert f.read_bytes()==b
else:f.write_bytes(b)
m={'stage':'Unissued alternative; run only if actual same-mark finite product diagnostic warrants it. Checked natural word equalities on immutable original matrices, not a new independent K or new 696 Grid.','fixedParents':pins,'rows':222,'rightWords':231,'originalSixEdges':True,'markedDataSHA256':'ad8ef5659ce1d7bdc44301bafa1fe694c8e9607661c5c90fe66a68c87ea7a64e','precheckSourceSHA256':H(b)}
(folder/'original-phase07-inputs-for-all-three-actual-matched-before-image-products.json').write_text(json.dumps(m,indent=2)+'\n');print(len(b),H(b),m['rows'],'true exact wide rows')
