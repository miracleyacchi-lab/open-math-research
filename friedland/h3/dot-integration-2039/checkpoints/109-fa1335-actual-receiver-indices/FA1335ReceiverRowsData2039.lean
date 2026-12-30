import FA1335ReceiverRowsLiteral2039

namespace RectangularH3.FAActual13352039
open RectangularH3.FA2039S Matrix
open FAHall2039.FAFullPacket1335 (M d K ell prev Owner Label ReservedSite FillerSite reserveLabel fillLabel seat)
set_option maxRecDepth 100000
set_option maxHeartbeats 30000000
theorem pref_init : ∀g j,pref g 0 j=0 := by decide +kernel
theorem pref_final : ∀g j,pref g (Fin.last 11) j=K g := by decide +kernel
theorem count_next : ∀g (i:Fin 11) j,pref g i.castSucc j+n g i j=pref g i.succ j := by decide +kernel
theorem pref_cap : ∀g i j,pref g i j≤K g := by decide +kernel
theorem m_sizes : ∀g i,K g≤m g i ∧ m g i≤b := by decide +kernel
theorem m_split : ∀g i,ks g i+dk g i=m g i.succ := by decide +kernel
theorem prev_tag : ∀g:Owner,reverseTag g 0=prev g := by decide +kernel
theorem next_tag : ∀g (i:Fin 11),next (reverseTag g i.succ)=reverseTag g i.castSucc := by decide +kernel
theorem owner_at_eval : ∀g i j u,owner (rowEval g i j u)=reverseTag g i.succ := by decide +kernel
theorem receiverDims : ∀g:Owner,K g=b-M g ∧ ell g=c-(M g+m g 0) ∧ M g+m g 0≤c ∧ M g≤b := by decide +kernel
#print axioms pref_init
#print axioms pref_final
#print axioms count_next
#print axioms pref_cap
#print axioms m_sizes
#print axioms m_split
#print axioms prev_tag
#print axioms next_tag
#print axioms owner_at_eval
#print axioms receiverDims
end RectangularH3.FAActual13352039
