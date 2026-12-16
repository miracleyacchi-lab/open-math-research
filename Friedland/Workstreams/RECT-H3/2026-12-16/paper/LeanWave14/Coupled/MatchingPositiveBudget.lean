import PlateauEndpoint

namespace RectangularH3.MatchingCaseThree

/-- The original paper's global budget pays both for the exterior
coordinates and for all t*e matched residual coordinates. -/
theorem positive_excess_budget {b c r t q d e : ℕ}
    (hpos : 0<t) (hT : t+e=q*d+1) (hB : b=t+d+1) (hC : t+q*t≤c) (hR : t+q*t≤r)
    (h : b*c≤r+t*L b c) :
    (b-t)*(c-(t+q*t)) + t*e ≤ r-(t+q*t) := by
  let N := t+q*t
  let v := c-N
  have hv : c=N+v := by dsimp [v,N]; omega
  have hb : b-t=d+1 := by omega
  have hEq : b+e=(q+1)*d+2 := by
    rw [hB]
    calc
      _ = t+e+d+1 := by ring
      _ = _ := by rw [hT]; ring
  have hL : L b c + 2 = b+c := by
    unfold L
    omega
  have he : b*c = (d+1)*v + N + t*L b c + t*e := by
    apply Nat.add_right_cancel (m:=2*t)
    calc
      b*c+2*t = (d+1)*v+N+t*(c+(q+1)*d+2) := by
        rw [hB,hv]
        dsimp only [N]
        ring
      _ = (d+1)*v+N+t*(L b c+e+2) := by
        have hq : c+(q+1)*d+2=L b c+e+2 := by omega
        rw [hq]
      _ = _ := by ring
  rw [he] at h
  change (b-t)*v+t*e≤r-N
  rw [hb]
  change N≤r at hR
  omega

#print axioms positive_excess_budget
end RectangularH3.MatchingCaseThree
