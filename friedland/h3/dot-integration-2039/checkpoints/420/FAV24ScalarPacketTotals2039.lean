import Packet34Arms2039
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
open scoped BigOperators

namespace RectangularH3.FA2039S
namespace ScalarPacketTable2039

/-- Exact per-position ordinary mixed packet B count; same arithmetic
as scalar owner data. This lemma is a smaller alternative if direct
nested scalar receiver checks become resource heavy, not a new rank. -/
def packetSendB (k q d mask : ℕ) (u : Fin (k+q)) : ℕ :=
  if u.val<k then FAHall2039.slot34 d d 0 mask u.val
  else FAHall2039.slot34 d q d mask (u.val-k)

theorem packetSendB_cap (k q d mask : ℕ) (hq : q≤d) (u : Fin (k+q)) :
    packetSendB k q d mask u≤d := by
  unfold packetSendB
  split
  · exact FAHall2039.slot34_le _ _ _ _ _ le_rfl
  · exact FAHall2039.slot34_le _ _ _ _ _ hq

theorem packetSendB_total (k q d mask : ℕ) (hk : d≤k) (hq : q≤d) :
    ∑u:Fin (k+q),packetSendB k q d mask u =
      FAHall2039.selectedWeight34 d d k 0 mask+
      FAHall2039.selectedWeight34 d q q d mask := by
  rw [Fin.sum_univ_add]
  have hm : (∑u:Fin k,packetSendB k q d mask (Fin.castAdd q u))=
      ∑u:Fin k,FAHall2039.slot34 d d 0 mask u.val := by
    apply Finset.sum_congr rfl
    intro u _
    exact if_pos u.isLt
  have ht : (∑u:Fin q,packetSendB k q d mask (Fin.natAdd k u))=
      ∑u:Fin q,FAHall2039.slot34 d q d mask u.val := by
    apply Finset.sum_congr rfl
    intro u _
    change (if k+u.val<k then _ else FAHall2039.slot34 d q d mask (k+u.val-k))=_
    rw [if_neg (by omega)]
    simp
  rw [hm,ht,Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,
    FAHall2039.slot34_total d d k 0 mask le_rfl hk,
    FAHall2039.slot34_total d q q d mask hq le_rfl]

theorem packetSendAB_total (k q d mask : ℕ) (hq : q≤d) :
    (∑u:Fin (k+q),(d-packetSendB k q d mask u))+
      (∑u:Fin (k+q),packetSendB k q d mask u)=d*(k+q) := by
  rw [←Finset.sum_add_distrib]
  calc
    _ = ∑_u:Fin (k+q),d := by
      apply Finset.sum_congr rfl
      intro u _
      exact Nat.sub_add_cancel (packetSendB_cap k q d mask hq u)
    _ = _ := by simp [Nat.mul_comm]

#print axioms packetSendB_cap
#print axioms packetSendB_total
#print axioms packetSendAB_total
end ScalarPacketTable2039
end RectangularH3.FA2039S
