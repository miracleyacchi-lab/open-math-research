import SmallDeficitSaturation0258
import MidSpareCritical

namespace RectangularH3.Backwards107

/-- Exact test for the accepted Spare slice, valid for either owner axis
    independently of the orientation of the original Strict proof. -/
theorem spare_owner_slack_iff0258 {a b c r : Nat}
    (ha : 0<a) (hCeil : a*b*c≤r*(a+L b c)) :
    Packet.Multi.Spare.Slice a b c r ↔ (r%a)*L b c≤r*(a+L b c)-a*b*c := by
  have hdiv : r%a+a*(r/a)=r := Nat.mod_add_div r a
  have hbal : a*(r+(r/a)*L b c)+(r%a)*L b c=r*(a+L b c) := by
    calc
      _ = a*r+(r%a+a*(r/a))*L b c := by ring
      _ = _ := by rw [hdiv]; ring
  change b*c≤r+(r/a)*L b c ↔ _
  constructor
  · intro h
    have hm := Nat.mul_le_mul_left a h
    rw [←Nat.mul_assoc] at hm
    omega
  · intro h
    have hm : a*(b*c)≤a*(r+(r/a)*L b c) := by rw [←Nat.mul_assoc]; omega
    exact Nat.le_of_mul_le_mul_left hm ha

/-- At an unsaturated rank top, the official ceiling slack is just the
    Euclidean remainder of rL by the true deficit E. -/
theorem rank_top_spare_slack0258 {a b c : Nat} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c))
    (hUnsat : deficit a b c≠L a b) :
    expected a b c*(L a b+c)-a*b*c=(expected a b c*L a b)%deficit a b c := by
  let r := expected a b c
  let e := deficit a b c
  let l := L a b
  have hR : 0<r ∧ r<a*b := strict_rank_range0143 hs
  have hsum : r+e=a*b := by dsimp [e,deficit]; omega
  have htop' : c=min (Upper a b-1) (r*l/e) := htop
  have hn : c≠Upper a b-1 := fun h => hUnsat (by
    apply (rank_window_saturation0258 hs).1.mp; exact htop.symm.trans h)
  have hEq : c=r*l/e := by
    by_cases hg : Upper a b-1≤r*l/e
    · exact False.elim (hn (htop'.trans (min_eq_left hg)))
    · exact htop'.trans (min_eq_right (by omega))
  change r*(l+c)-a*b*c=(r*l)%e
  have hmul : a*b*c=r*c+e*c := by rw [←hsum,Nat.add_mul]
  have hre : (r*l)%e+e*(r*l/e)=r*l := Nat.mod_add_div (r*l) e
  rw [←hEq] at hre
  rw [Nat.mul_add,hmul]
  omega

#print axioms spare_owner_slack_iff0258
#print axioms rank_top_spare_slack0258
end RectangularH3.Backwards107
