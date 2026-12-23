import FourS1Grid0933
import SmallDeficitCanonical0225

namespace RectangularH3.Backwards107

/-- The exact first deficit layer of the four-axis for widths at least
ten; all shorter members of the same critical-rank plateau are included. -/
def fourFirstExcessHit0933 : Scope := fun a b c =>
  a=4 ∧ 10≤b ∧ deficit a b c=L a b+1

theorem grid_four_first_excess0933 {b c : ℕ} (hs : Strict 4 b c)
    (hb : 10≤b) (he : deficit 4 b c=L 4 b+1) :
    GridSpan 4 b c (expected 4 b c) := by
  have hL : L 4 b=b+2 := by unfold L; omega
  have hE : deficit 4 b c=b+3 := by omega
  have hrange := strict_rank_range0143 hs
  have hR : expected 4 b c+3=3*b := by
    unfold deficit at hE
    have hlt := hrange.2
    omega
  have hC : (3*b-6)+6=3*b := by omega
  have hprod : expected 4 b c*L 4 b=12+(3*b-6)*deficit 4 b c := by
    rw [hL,hE]
    nlinarith [congrArg (fun z : ℕ=>z*(b+2)) hR,
      congrArg (fun z : ℕ=>z*(b+3)) hC]
  have hfloor : expected 4 b c*L 4 b/deficit 4 b c=3*b-6 := by
    have hp : 0<deficit 4 b c := by omega
    have hz : 12/deficit 4 b c=0 := Nat.div_eq_of_lt (by omega)
    rw [hprod,Nat.add_mul_div_right _ _ hp,hz]
    omega
  have htop : smallRankHigh0225 4 b (expected 4 b c)=3*b-6 := by
    unfold smallRankHigh0225
    change min (Upper 4 b-1) (expected 4 b c*L 4 b/deficit 4 b c)=3*b-6
    rw [hfloor,min_eq_right (by unfold Upper; omega)]
  apply grid_from_rank_top_under_cuts0225 rank_step_recovery_full0225 hs hrange.1 hrange.2 rfl
  intro _ _
  have hg := RectangularH3.Four.S1.grid_four_first_excess_family0933
    (n:=b-1) (by omega)
  rw [show b-1+1=b by omega,show 3*(b-1)-3=3*b-6 by omega,
    show 3*(b-1)=expected 4 b c by omega] at hg
  rwa [htop]

theorem valid_four_first_excess0933 : Valid fourFirstExcessHit0933 := by
  rintro a b c hs ⟨rfl,hb,he⟩
  exact grid_four_first_excess0933 hs hb he

#print axioms grid_four_first_excess0933
#print axioms valid_four_first_excess0933
end RectangularH3.Backwards107
