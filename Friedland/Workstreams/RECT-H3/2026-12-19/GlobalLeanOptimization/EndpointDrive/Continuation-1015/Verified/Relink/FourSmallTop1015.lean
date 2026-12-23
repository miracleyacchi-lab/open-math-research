import FourP39ShiftComplete0933
import FourNativeWidth0933

namespace RectangularH3.Backwards107
/-- Every truly remaining rank-top at b<10 belongs to five exact possibilities.
The original strict-domain and ancestor conditions are consumed, not a raw sweep. -/
theorem four_p39_small_top1015 {b c : ℕ}
    (hs : Strict 4 b c) (hp : scopeAfterFive8120853 4 b c)
    (htop : c=smallRankHigh0225 4 b (expected 4 b c)) (hb : b<10) :
    (b,c)=(6,13) ∨ (b,c)=(7,16) ∨ (b,c)=(8,19) ∨
      (b,c)=(9,15) ∨ (b,c)=(9,17) := by
  have h37 := hp.1.1
  have hi := four_p37_rank_top_interior0853 hs h37 htop
  obtain ⟨d,q,u,hd,hdb,he,hr,hq,hc,hqLt,hm,hU,hEq,hULt,hSlack,_,_,hzero⟩ :=
    four_interior_width_remainder0933 hs hi
  have hcFull : c=b+2+d+d*(d+4)/(2*b-d) := by rwa [hq] at hc
  have hd4 := four_p39_shift_complete0933 hs hp hd hdb hr hcFull
  have hd3 : 3≤d := by rcases hd4 with h|h <;> omega
  have hB : b=6 ∨ b=7 ∨ b=8 ∨ b=9 := by omega
  have hD : d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
  have hs2 : deficit 4 b c ≠ L 4 b+2 := fun h => p37_no_second_excess0853 hs h37 h
  simp only [L] at hs2
  rcases hB with rfl|rfl|rfl|rfl <;> rcases hD with rfl|rfl|rfl|rfl <;>
    (try norm_num at hdb) <;> (try norm_num at hd4) <;> (try norm_num at hm) <;>
    (try norm_num at he) <;> (try norm_num at hq) <;> (try norm_num at hc) <;>
    (try norm_num at hs2) <;> (try norm_num) <;> omega

#print axioms four_p39_small_top1015
end RectangularH3.Backwards107
