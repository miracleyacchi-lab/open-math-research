import EarlyPurePhysicalSupport98
import EarlyActualPlanLadder97

/-! Route-derived middle tickets are exactly the ladder's earliest
coordinates, not an unrelated enumeration of same-packet labels. -/
namespace RectangularH3.EarlyTransport46
open Packet

theorem physical_ticket_matches_ladder98 {I G : Type} {S : I → Nat} {Q : G → Nat}
    {w p : Nat} {ok : I → G → Prop} (plan : PhysicalPacketPlan96 S Q (w+1) ok)
    (u : Σ t, Fin (plan.sz t)) (sz : p+1 = plan.sz u.1) (hp : w ≤ p)
    (k : Fin w) :
    pureMiddleOffset98 plan u k.succ =
      (finCongr sz) (packetPick97 hp ((finCongr sz).symm u.2) k) := by
  apply Fin.ext
  have h0 : k.succ.val ≠ 0 := by simp
  simp only [pureMiddleOffset98,if_neg h0]
  let i : Fin (p+1) := (finCongr sz).symm u.2
  let j : Fin p := Fin.castLE hp k
  change (if k.val+1-1 < u.2.val then k.val+1-1 else k.val+1) =
    (i.succAbove j).val
  have hi : i.val = u.2.val := rfl
  have hj : j.val = k.val := rfl
  have hj' : j.castSucc.val = k.val := rfl
  by_cases h : k.val < u.2.val
  · have hh : j.castSucc < i := by
      change j.castSucc.val < i.val
      rwa [hi,hj']
    rw [Fin.succAbove_of_castSucc_lt _ _ hh]
    simp [h,hj]
  · have hh : i ≤ j.castSucc := by
      change i.val ≤ j.castSucc.val
      rw [hi,hj']
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ hh]
    simp [h,hj]

#print axioms physical_ticket_matches_ladder98
end RectangularH3.EarlyTransport46
