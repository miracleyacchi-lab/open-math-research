import OuterOddT4Quota0143

namespace RectangularH3.EarlyTransport46.OuterOddT4

/-- Nat form of the exact third-arm cost with all subtractions guarded. -/
theorem odd_t4_x_nat0143 {h m u v q0 q1 : Nat}
    (ha : 12≤h) (hb : h≤23) (hm : 4999≤m)
    (hu : u≤3) (hv : v≤3)
    (hc : (u+v=2 ∧ q0=6 ∧ q1=m-4) ∨
          (u+v=4 ∧ 1≤u ∧ ((q0=h ∧ q1=m+2-8*h) ∨ (q0=m-6 ∧ q1=14)))) :
    (2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))) ≤
      q0+3*q1+((h+h+1)*m+3*h+2-(m+u)-(m+v)) := by
  have hbig : 25*m≤(h+h+1)*m := Nat.mul_le_mul_right m (by omega)
  have hmul : (h+h+1)*m = 2*h*m+m := by ring
  have hrem : (h+h+1)*m+3*h+2 ≥ (m+u)+(m+v) := by omega
  rcases hc with ⟨hp,rfl,rfl⟩ | ⟨hp,hu',hq⟩
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h+2 := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h+2) (show 2*m+1-(m+u)≤m+1 by omega)
    apply hk.trans
    have hf : (m+1)*(2*h+2)=2*h*m+2*m+2*h+2 := by ring
    rw [hf]
    omega
  · have ht : 2*m+(h+h+1)+3-((m+u)+(m+v))=2*h := by omega
    rw [ht]
    have hk := Nat.mul_le_mul_right (2*h) (show 2*m+1-(m+u)≤m by omega)
    apply hk.trans
    have hf : m*(2*h)=2*h*m := by ring
    rw [hf]
    rcases hq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

#print axioms odd_t4_x_nat0143
end RectangularH3.EarlyTransport46.OuterOddT4
