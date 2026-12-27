from pathlib import Path as P
import json,hashlib,numpy as np
d=P(__file__).resolve().parent;p=d.parent;s=p/'selected';z=d/'candidate-202612270120';im=d/'all-four-real-physical-source-level-certificates';meta=json.loads((im/'manifest.json').read_bytes())
def pin(f,n):assert hashlib.sha256(f.read_bytes()).hexdigest()==meta['catalog'][n]['sha256']
a=np.load(z/'activeCells.npy').reshape(-1);N=[list(map(int,np.where(a//14==j)[0]))for j in range(55)]+[list(map(int,np.where(a%14==i)[0]))for i in range(14)];assert sum(len(v) for i,v in enumerate(N) if i not in (54,68))==286
rows=meta['owners'][0]['rows'];perm=meta['owners'][0]['columns']
assert all(sorted(o['rows'])==sorted(rows) and o['columns']==perm for o in meta['owners'])
U=np.load(z/'active148kernel74.npy');v=U[:,perm]
def arr(name,V,bits):
 return 'def '+name+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(int(t)<<(bits*i)for i,t in enumerate(r)),'x')for r in V)+']\n'
def save(n,t):
 f=s/(n+'.lean')
 if f.exists():assert f.read_text()==t
 else:f.write_text(t)
ns='RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27';N0='U2TheOneCommonNative148CellPlaneGivesAll74TrueOwnerPolarRowProductsBy286ActualPhysicalNeighborIncidencesInsteadOfRepeating67Times148CellsAtEveryOwnerDec27'
pp='U2TheSeventyFourGenuineOwnerPolarMapsAtTheAdoptedSparse696MarksAreExactlyTheLeftAndRightOriginalCoordinateContractionsOnTheSame148LiveCellsDec27LiteralSplit770R4'
cc='U2EveryOneOfThe74RealOwnerPolarChartsAtThe696MarksUsesTheSameSevenNativeBilinearCellsAndTheSame67RowsExceptTwoLiteralExchangesAtOwner33Dec27'
gg='U2TheActualOriginal696MarkedSparseBeforechosenGlobal74By148RowsCarryTheirOneForwardChartUsingTheSeventyFourLiteralFreeCoordinateAxesDec27ExplicitPackedArgsR2'
t=f'import {pp}\nimport {cc}\nimport {gg}\nnamespace {ns}\nopen RectangularH3.Packet.G29Packed RectangularH3.Backwards107.YearEnd.Sparse696PackedProductDec27 Matrix\nopen scoped BigOperators\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000\n'
t+='def originalPolarNeighbors696 : Fin 69→List (Fin 148):=!['+',\n'.join('['+','.join(map(str,xx))+']'for xx in N)+']\n'
t+='''def marksRowSupports696(r:Fin 69)(q:Fin 148):Prop:=Sum.elim
 (fun j=>j=(livePair q).1) (fun i=>i=(livePair q).2)
 ((finSumFinEquiv:(Fin 55⊕Fin 14)≃Fin 69).symm r)
instance(r:Fin 69)(q:Fin 148):Decidable (marksRowSupports696 r q):=by
 unfold marksRowSupports696;split <;>infer_instance
def truePolarEntry696(o:Fin 74)(r:Fin 69)(q:Fin 148):K:=Sum.elim
 (fun j=>actualSparsePolarLeft696 o j q) (fun i=>actualSparsePolarRight696 o i q)
 ((finSumFinEquiv:(Fin 55⊕Fin 14)≃Fin 69).symm r)
theorem the_native_69_neighbor_lists_come_from_the_real_coordinate_pair_at_each_of_the_original_148_cells_dec27:
 (∀(r:Fin 69)(q:Fin 148),q∈originalPolarNeighbors696 r ↔ marksRowSupports696 r q) ∧
 (∀r:Fin 69,(originalPolarNeighbors696 r).Nodup):=by decide +kernel

theorem an_actual_marked_owner_has_no_polar_coefficient_outside_its_original_sparse_support_set_dec27
 (o:Fin 74)(r:Fin 69)(q:Fin 148)(out:q∉originalPolarNeighbors696 r):truePolarEntry696 o r q=0:=by
 have z:¬marksRowSupports696 r q:=fun v=>out (the_native_69_neighbor_lists_come_from_the_real_coordinate_pair_at_each_of_the_original_148_cells_dec27.1 r q |>.mpr v)
 let e:(Fin 55⊕Fin 14)≃Fin 69:=finSumFinEquiv
 obtain ⟨j,rfl⟩:=e.surjective r
 cases j with
 | inl j=>
   have h:j≠(livePair q).1:=by simpa only [marksRowSupports696,e,Equiv.symm_apply_apply,Sum.elim_inl] using z
   simpa only [truePolarEntry696,e,Equiv.symm_apply_apply,Sum.elim_inl,actualSparsePolarLeft696,if_neg h]
 | inr i=>
   have h:i≠(livePair q).2:=by simpa only [marksRowSupports696,e,Equiv.symm_apply_apply,Sum.elim_inr] using z
   simpa only [truePolarEntry696,e,Equiv.symm_apply_apply,Sum.elim_inr,actualSparsePolarRight696,if_neg h]
def actualNativeColumn696:Fin 74≃Fin 74:=((finSumFinEquiv:(Fin 67⊕Fin 7)≃Fin 74).symm).trans commonOwnerColumnOrder696
def actualOriginalReorderedBasis696(q:Fin 148)(j:Fin 74):Nat:=res10 actualFreePlane74[q.val]! (actualNativeColumn696 j).val
'''
t+=arr('sharedOriginal148PackedNativeBasis696',v,32)
t+='''theorem the_permuted_global_plane_is_packed_once_for_all_seventyfour_true_original_owners_dec27:
 ∀q:Fin 148,pack 4294967296 (List.ofFn (actualOriginalReorderedBasis696 q))=sharedOriginal148PackedNativeBasis696[q.val]!:=
 by decide +kernel
def trueNativeSparseDot696(o:Fin 74)(r:Fin 69):Nat:=
 ∑q∈(originalPolarNeighbors696 r).toFinset,(truePolarEntry696 o r q).val*sharedOriginal148PackedNativeBasis696[q.val]!
theorem the_whole_native_packed_148_cell_sum_at_an_original_owner_equals_only_its_unchanged_two_or_three_or_few_actual_polar_neighbors_dec27
 (o:Fin 74)(r:Fin 69):
 ∑q:Fin 148,(truePolarEntry696 o r q).val*sharedOriginal148PackedNativeBasis696[q.val]!
  =trueNativeSparseDot696 o r:=by
 classical
 unfold trueNativeSparseDot696
 apply (Finset.sum_subset (Finset.subset_univ _) ?_).symm
 intro q _ notin
 have ng:q∉originalPolarNeighbors696 r:=by simpa only [List.mem_toFinset] using notin
 rw [an_actual_marked_owner_has_no_polar_coefficient_outside_its_original_sparse_support_set_dec27 o r q ng]
 simp

/-- Only the 67 actual original rows are used, in their actual row order
(including the two swaps at 33); only the common true column permutation is used.
The integer receipt is priced at exactly 286 sparse dot terms per owner. -/
theorem the_reused_original_148_plane_and_only_its_true_sparse_neighbor_products_prove_the_effective_matrix_on_a_true_marked_owner_dec27
 (o:Fin 74)(C Q:Array Nat)
 (actual:∀i:Fin 67,trueNativeSparseDot696 o (selectedPolarRow o i)=
  pack 4294967296 (List.ofFn (fun j:Fin 74=>res10 C[i.val]! j.val))+
  1009*pack 4294967296 (List.ofFn (fun j:Fin 74=>quotient22 Q[i.val]! j.val))):
 (Matrix.of (fun (i:Fin 67)(q:Fin 148)=>truePolarEntry696 o (selectedPolarRow o i) q))*
 ((nativeMatrix 148 74 actualFreePlane74).submatrix id actualNativeColumn696)=nativeMatrix 67 74 C:=by
 ext i j
 rw [Matrix.mul_apply]
 have bound (u:Fin 67)(v:Fin 74): (∑q:Fin 148,(truePolarEntry696 o (selectedPolarRow o u) q).val*actualOriginalReorderedBasis696 q v)<4294967296:=by
  calc
   _≤∑_q:Fin 148,(1008*1008:Nat):=Finset.sum_le_sum (fun q _=>Nat.mul_le_mul (Nat.le_of_lt_succ (ZMod.val_lt _)) (Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))))
   _<4294967296:=by decide
 have h:=zmod_matmul_of_exact_packed_rows1312 (B:=4294967296) (p:=1009) (by decide)
   (fun (i:Fin 67)(q:Fin 148)=>(truePolarEntry696 o (selectedPolarRow o i) q).val)
   actualOriginalReorderedBasis696
   (fun (i:Fin 67)(j:Fin 74)=>res10 C[i.val]! j.val)
   (fun (i:Fin 67)(j:Fin 74)=>quotient22 Q[i.val]! j.val)
   (fun q=>sharedOriginal148PackedNativeBasis696[q.val]!)
   the_permuted_global_plane_is_packed_once_for_all_seventyfour_true_original_owners_dec27
   bound (by intro _ _;exact Nat.mod_lt _ (by decide))
   (by intro u v;have h1:res10 C[u.val]! v.val<1009:=Nat.mod_lt _ (by decide)
       have h2:quotient22 Q[u.val]! v.val<4194304:=Nat.mod_lt _ (by decide)
       omega)
   (fun k=>(the_whole_native_packed_148_cell_sum_at_an_original_owner_equals_only_its_unchanged_two_or_three_or_few_actual_polar_neighbors_dec27 o (selectedPolarRow o k)).trans (actual k)) i j
 simpa only [ZMod.natCast_zmod_val] using h
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
'''
t=t.replace(' unfold marksRowSupports696;split <;>infer_instance',' unfold marksRowSupports696\n cases (finSumFinEquiv:(Fin 55⊕Fin 14)≃Fin 69).symm r <;>infer_instance').replace(':=Sum.elim\n',':=Sum.elim\n')
# Use ordinary simp only for goals (not unused simpa).
t=t.replace('   simpa only [truePolarEntry696','   simp only [truePolarEntry696')
save(N0,t)
print(N0,len(t),'shared degree-148 right packing reused across 74; sparse 286 per owner vs 9916; source only')
