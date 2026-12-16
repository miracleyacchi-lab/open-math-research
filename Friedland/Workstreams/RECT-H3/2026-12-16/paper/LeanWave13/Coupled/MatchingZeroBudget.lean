import PlateauEndpoint

namespace RectangularH3.MatchingCaseThree

/-- At zero excess, the paper's original budget has precisely the same
cost as the exterior chart. Natural subtraction is backed by the explicit
occupancy hypotheses, including when the exterior dimension is zero. -/
theorem exact_budget_exterior {b c r t q d : ℕ}
    (hT : t=q*d+1) (hB : b=t+d+1) (hC : t+q*t≤c) (hR : t+q*t≤r)
    (h : b*c≤r+t*L b c) :
    (b-t)*(c-(t+q*t))≤r-(t+q*t) := by
  let N := t+q*t
  let v := c-N
  have hv : c=N+v := by dsimp [v,N]; omega
  have hb : b-t=d+1 := by omega
  have hL : L b c = c+(q+1)*d := by
    have hEq : t+d+1= (q+1)*d+2 := by rw [hT]; ring
    unfold L
    omega
  have he : b*c = (d+1)*v + N + t*L b c := by
    calc
      _ = (t+d+1)*(N+v) := congrArg₂ (·*·) hB hv
      _ = (d+1)*v+N+t*((N+v)+(q+1)*d) := by
        dsimp [N]
        rw [hT]
        ring
      _ = _ := by rw [hL,← hv]
  rw [he] at h
  change (b-t)*v≤r-N
  rw [hb]
  change N≤r at hR
  omega

#print axioms exact_budget_exterior
end RectangularH3.MatchingCaseThree
