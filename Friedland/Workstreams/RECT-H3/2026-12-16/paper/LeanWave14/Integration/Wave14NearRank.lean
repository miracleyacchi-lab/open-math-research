import PlateauEndpoint

namespace RectangularH3.SubmissionWave14
def FourNearThree (a b c : ℕ) : Prop := a = 4 ∧ c = b+3 ∧ 3 ∣ b

theorem four_gap_rank {b : ℕ} (hb : 0 < b) :
    expected 4 b (b+3) = 2*b+1 := by
  have hD : 4+b+(b+3)-2=2*b+5 := by omega
  have hlo : (2*b+5)*(2*b)+2*b=4*b*(b+3) := by ring
  have hhi : (2*b+5)*(2*b+1)=4*b*(b+3)+5 := by ring
  unfold expected
  rw [hD]
  exact (ceil_eq_iff (by omega : 0<2*b+5) (by omega : 0<2*b+1)).2
    ⟨by rw [show 2*b+1-1=2*b by omega]; omega,by omega⟩

#print axioms four_gap_rank
end RectangularH3.SubmissionWave14
