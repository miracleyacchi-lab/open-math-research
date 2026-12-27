from pathlib import Path as P
import numpy as np,hashlib,json
d=P(__file__).resolve().parent;sel=d.parent/'selected';z=d/'all-four-real-physical-source-level-certificates';s=d/'candidate-202612270120';ind=json.loads((z/'manifest.json').read_bytes())['catalog']
def rec(k):
 f=z/(k+'.npz');assert hashlib.sha256(f.read_bytes()).hexdigest()==ind[k]['sha256']
 with np.load(f) as n:return [n[i].astype('int64')for i in ['left','right','res']]
Q=np.load(s/'receiverQuot.npy').astype('int64');g=np.load(s/'G.npy').astype('int64');planes=np.load(s/'planes.npy').astype('int64')
Vp=[];last=None
for j in range(3):
 a,b,w=rec('08-true-six-edge-after-quotient-%d-%d'%(j,j));assert np.array_equal(a,Q[j]);Vp.append(b)
 u,v,h=rec('07-true-six-edge-before-quotient-%d-%d'%(j,j));assert np.array_equal(b,h)
 a,b,w=rec('08-true-six-edge-after-quotient-%d-3'%j);assert np.array_equal(a,Q[j]);assert last is None or np.array_equal(last,b);last=b
 u,v,h=rec('07-true-six-edge-before-quotient-%d-3'%j);assert np.array_equal(last,h)
 assert (g[2*j,63]==1 and not np.count_nonzero(g[2*j,64:]))
 assert np.array_equal(u[:,:7],planes[63]) and not np.count_nonzero(u[:,7:])
 assert np.array_equal(planes[63]@v[:7]%1009,last)
u3=np.load(s/'senderZ6.npy').astype('int64')[:7]
def packed(n,V): 
 a=list(map(int,V.flat));return 'def '+n+' : Array Nat:=#[\n'+',\n'.join('0x'+format(sum(t<<(10*j)for j,t in enumerate(a[i:i+16])),'x')for i in range(0,len(a),16))+']\n'
def save(n,v):
 f=sel/(n+'.lean')
 if f.exists():assert f.read_text()==v
 else:f.write_text(v)
parent=next(f.stem for f in sel.glob('U2AllSixOriginalPost*ConcreteIndexR3.lean')if '.audit'not in f.name)
n='U2TheOriginalThreeTrueFourBySeventyFourReceiverQuotientsAtThe696MarksSeeExactlyFourInitialPhysicalImagesWithOneSharedLastOwnerSlotNative63Dec27'
v='''import '''+parent+'''
namespace RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
open Matrix
open scoped BigOperators
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
'''
for key,mat in [('nativeChosenFourBy74Words',Q),('nativeMatchedBeforeWords',np.array(Vp)),('nativeLastBeforeWords',last),('nativeActualPlane63Words',planes[63]),('nativeSelectedSevenRowsOfZ6Words',u3)]:v+=packed(key,mat)
v+='''
def receiverFourQuotient696(j:Fin 3):Matrix (Fin 4) (Fin 74) K:=fun i a=>(digit696 nativeChosenFourBy74Words (296*j.val+74*i.val+a.val):K)
def matchedBefore696(j:Fin 3):Matrix (Fin 74) (Fin 3) K:=fun a k=>(digit696 nativeMatchedBeforeWords (222*j.val+3*a.val+k.val):K)
def theSingleLastBefore696:Matrix (Fin 74) (Fin 3) K:=fun a k=>(digit696 nativeLastBeforeWords (3*a.val+k.val):K)
def theGenuineNativePlane63:Matrix (Fin 74) (Fin 7) K:=fun a k=>(digit696 nativeActualPlane63Words (7*a.val+k.val):K)
def sevenCoordinatesOfTheSameLastSender:Matrix (Fin 7) (Fin 3) K:=fun a k=>(digit696 nativeSelectedSevenRowsOfZ6Words (3*a.val+k.val):K)
/-- One native element from literal slot 63 is used in all receivers, not 3
choices of that slot or independent vectors in the 3 quotient spaces. -/
theorem the_very_same_last_native_unprojected_696_sender_image_is_the_true_slot_63_sevenplane_times_its_actual_three_kernel_vectors_dec27:
 theGenuineNativePlane63 * sevenCoordinatesOfTheSameLastSender=theSingleLastBefore696:=by
 have checked:∀(a:Fin 74)(k:Fin 3),
   ZMod.val ((theGenuineNativePlane63*sevenCoordinatesOfTheSameLastSender) a k)=ZMod.val (theSingleLastBefore696 a k):=by decide +kernel
 exact Matrix.ext fun a k=>ZMod.val_injective 1009 (checked a k)
'''
for j in range(3):
 v+=f'''
theorem actual_original_receiver_{j}_sends_the_matched_unprojected_image_and_the_common_last_sparse_sender63_to_the_already_certified_two_edges_at_marking_696_dec27:
 receiverFourQuotient696 {j} * matchedBefore696 {j}=earlierProjected {j} ∧
 receiverFourQuotient696 {j} * theSingleLastBefore696=actualLateProjected {j}:=by
 have ck:∀(i:Fin 4)(t:Fin 3),
   ZMod.val ((receiverFourQuotient696 {j}*matchedBefore696 {j}) i t)=ZMod.val (earlierProjected {j} i t) ∧
   ZMod.val ((receiverFourQuotient696 {j}*theSingleLastBefore696) i t)=ZMod.val (actualLateProjected {j} i t):=by decide +kernel
 exact ⟨Matrix.ext fun i t=>ZMod.val_injective 1009 (ck i t).1,
   Matrix.ext fun i t=>ZMod.val_injective 1009 (ck i t).2⟩
'''
v+='''
theorem all_three_true_receiver_quotients_simultaneously_consume_the_four_before_images_at_the_single_696_marking_dec27
 (j:Fin 3):receiverFourQuotient696 j * matchedBefore696 j=earlierProjected j ∧
 receiverFourQuotient696 j * theSingleLastBefore696=actualLateProjected j:=by
 fin_cases j
'''
for j in range(3):v+=f' · exact actual_original_receiver_{j}_sends_the_matched_unprojected_image_and_the_common_last_sparse_sender63_to_the_already_certified_two_edges_at_marking_696_dec27\n'
v+='''
/-- The three receiver-private vectors need only satisfy their genuine four
linear quotient equations. This conclusion concerns prequotient vectors,
not 12 independent input/postquotient image hypotheses. -/
theorem the_actual_four_before_quotient_sender_vectors_are_forced_zero_by_the_three_genuine_696_receiver_rows_even_with_the_full_native_receiver_private_contributions_dec27
 (v:Fin 3→Fin 74→K) (a:Fin 3→Fin 3→K)(last:Fin 3→K)
 (privateZero:∀j,receiverFourQuotient696 j *ᵥ v j=0)
 (allRows:∀j,v j+matchedBefore696 j *ᵥ a j+theSingleLastBefore696 *ᵥ last=0):
 last=0 ∧ ∀j,a j=0:=by
 apply the_three_native_matched_senders_and_the_true_last_sender_at_the_prescribed_696_marking_leave_no_joint_vector_in_their_six_actual_postquotient_equations_dec27 a last
 intro j
 obtain ⟨em,el⟩:=all_three_true_receiver_quotients_simultaneously_consume_the_four_before_images_at_the_single_696_marking_dec27 j
 have h:=congrArg (fun t:Fin 74→K=>receiverFourQuotient696 j *ᵥ t) (allRows j)
 change receiverFourQuotient696 j *ᵥ ((v j+matchedBefore696 j *ᵥ a j)+theSingleLastBefore696 *ᵥ last)=receiverFourQuotient696 j *ᵥ 0 at h
 simpa only [Matrix.mulVec_add,Matrix.mulVec_mulVec,privateZero,zero_add,em,el,Matrix.mulVec_zero] using h
end RectangularH3.Backwards107.YearEnd.GenuineSparsePositive696Dec27
'''
save(n,v)
print(n,len(v),hashlib.sha256(v.encode()).hexdigest())
