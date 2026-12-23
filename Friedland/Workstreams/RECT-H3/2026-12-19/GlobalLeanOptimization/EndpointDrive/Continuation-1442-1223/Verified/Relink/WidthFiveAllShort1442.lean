import WidthSeamAll1442
import WidthShortFourRays1442
import WidthFiveShortAll1442
import FirstAxis557Grid2333
import ThirdOfficialAfterRestored387Ends
namespace RectangularH3.WidthStep
open scoped Nat

theorem expected_five_short_odd_two1442 {b:ℕ}(hb:5≤b)(he:b%2=1) :
    expected 5 b (b+2)=5*(b/2)+2 := by
  obtain ⟨n,rfl⟩ : ∃ n:ℕ,b=2*n+1 := ⟨b/2,by omega⟩
  have hn : 2≤n:=by omega
  have hnZ : (2:ℤ)≤(n:ℤ):=by exact_mod_cast hn
  have hD : 5+(2*n+1)+(2*n+1+2)-2=4*n+7 := by omega
  have h2 : (2*n+1)/2=n := by omega
  rw [h2]
  change 5*(2*n+1)*(2*n+1+2) ⌈/⌉ (5+(2*n+1)+(2*n+1+2)-2)=_
  rw [hD,ceil_eq_iff (by omega : 0<4*n+7) (by omega : 0<5*n+2)]
  constructor
  · rw [show 5*n+2-1=5*n+1 by omega]
    nlinarith
  · nlinarith

/-- The remaining a=5,d=2 odd ray starts from the already accepted
physical 5×5×7 certificate, consumed with the new full width step. -/
theorem grid_five_short_odd_two1442 {b:ℕ}(hb:5≤b)(he:b%2=1) :
    GridSpan 5 b (b+2) (expected 5 b (b+2)) := by
  have h5 : GridSpan 5 5 7 (expected 5 5 7) := by
    rw [show expected 5 5 7=12 by decide +kernel]
    exact FirstAxis557.grid_5_5_7_2333
  have hRay := width_short_ray1442 (a:=5) (b:=5) (d:=2)
    (by decide) (by decide) (by decide) h5 (by
      intro n
      rw [expected_five_short_odd_two1442 (by omega) (by omega),
        expected_five_short_odd_two1442 (by omega) (by omega)]
      omega)
  obtain ⟨n,hn⟩:∃ n,b=5+2*n:=⟨(b-5)/2,by omega⟩
  rw [hn]
  exact hRay n

/-- Full short-third-edge sector for first edge 5. All three shifts
have genuine base witnesses. -/
theorem grid_five_all_short1442 {b c:ℕ}(hb:5≤b)(hbc:b<c)(hc:c≤L 5 b) :
    GridSpan 5 b c (expected 5 b c) := by
  have hC:c=b+1∨c=b+2∨c=b+3:=by unfold L at hc;omega
  rcases hC with rfl|rfl|rfl
  · exact grid_five_short_all1442 hb
  · by_cases he:b%2=0
    · exact grid_five_short_even1442 hb he
    · exact grid_five_short_odd_two1442 hb (by omega)
  · have hL : b+3=L 5 b := by unfold L;omega
    rw [hL]
    exact grid_seam_all1442 (by decide) hb

#print axioms expected_five_short_odd_two1442
#print axioms grid_five_short_odd_two1442
#print axioms grid_five_all_short1442
end RectangularH3.WidthStep

namespace RectangularH3.Backwards107
def fiveAllShortHit1442 : Scope := fun a b c=>a=5 ∧ c≤L a b
theorem valid_five_all_short1442 : Valid fiveAllShortHit1442 := by
  rintro a b c hs ⟨rfl,hc⟩
  exact WidthStep.grid_five_all_short1442 hs.ordered₁ hs.ordered₂ hc
#print axioms valid_five_all_short1442
end RectangularH3.Backwards107
