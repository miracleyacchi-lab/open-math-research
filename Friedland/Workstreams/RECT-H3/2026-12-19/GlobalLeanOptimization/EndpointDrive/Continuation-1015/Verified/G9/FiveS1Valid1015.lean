import FiveS1Grid1015
import SmallDeficitCanonical0225
namespace RectangularH3.Backwards107

def fiveFirstExcessHit1015 : Scope := fun a b c =>
 a=5 ∧ 17≤b ∧ deficit a b c=L a b+1

theorem grid_five_first_excess1015 {b c : ℕ} (hs : Strict 5 b c)
 (hb : 17≤b) (he : deficit 5 b c=L 5 b+1) : GridSpan 5 b c (expected 5 b c) := by
 have hL : L 5 b=b+3 := by unfold L; omega
 have hE : deficit 5 b c=b+4 := by omega
 have hrange := strict_rank_range0143 hs
 have hR : expected 5 b c+4=4*b := by
   unfold deficit at hE
   have hlt := hrange.2
   omega
 have hC : (4*b-8)+8=4*b := by omega
 have hprod : expected 5 b c*L 5 b=20+(4*b-8)*deficit 5 b c := by
   rw [hL,hE]
   nlinarith [congrArg (fun z : ℕ=>z*(b+3)) hR,
     congrArg (fun z : ℕ=>z*(b+4)) hC]
 have hfloor : expected 5 b c*L 5 b/deficit 5 b c=4*b-8 := by
   have hp : 0<deficit 5 b c := by omega
   have hz : 20/deficit 5 b c=0 := Nat.div_eq_of_lt (by omega)
   rw [hprod,Nat.add_mul_div_right _ _ hp,hz]
   omega
 have htop : smallRankHigh0225 5 b (expected 5 b c)=4*b-8 := by
   unfold smallRankHigh0225
   change min (Upper 5 b-1) (expected 5 b c*L 5 b/deficit 5 b c)=4*b-8
   rw [hfloor,min_eq_right (by unfold Upper; omega)]
 apply grid_from_rank_top_under_cuts0225 rank_step_recovery_full0225 hs hrange.1 hrange.2 rfl
 intro _ _
 have hg := RectangularH3.Five.S1.grid_five_first_excess_family1015
   (n:=b-1) (by omega)
 rw [show b-1+1=b by omega,show 4*(b-1)-4=4*b-8 by omega,
   show 4*(b-1)=expected 5 b c by omega] at hg
 rwa [htop]

theorem valid_five_first_excess1015 : Valid fiveFirstExcessHit1015 := by
 rintro a b c hs ⟨rfl,hb,he⟩
 exact grid_five_first_excess1015 hs hb he
#print axioms grid_five_first_excess1015
#print axioms valid_five_first_excess1015
end RectangularH3.Backwards107
