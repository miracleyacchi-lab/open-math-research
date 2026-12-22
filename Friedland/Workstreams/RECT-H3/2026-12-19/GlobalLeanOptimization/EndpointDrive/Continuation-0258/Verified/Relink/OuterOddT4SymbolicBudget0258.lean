import OuterOddT4Quota0143

namespace RectangularH3.EarlyTransport46.OuterOddT4
open scoped BigOperators

/-- Nat form of the exact third-arm cost with all subtractions guarded. -/
theorem odd_t4_x_nat_symbolic0258 {h m u v q0 q1 : Nat}
    (ha : 8≤h) (hm : 10*h+12≤m)
    (hu : u≤3) (hv : v≤3)
    (hc : (u+v=2 ∧ q0=6 ∧ q1=m-4) ∨
          (u+v=4 ∧ 1≤u ∧ ((q0=h ∧ q1=m+2-8*h) ∨ (q0=m-6 ∧ q1=14)))) :
    (2*m+1-(m+u))*(2*m+(h+h+1)+3-((m+u)+(m+v))) ≤
      q0+3*q1+((h+h+1)*m+3*h+2-(m+u)-(m+v)) := by
  have hbig : 17*m≤(h+h+1)*m := Nat.mul_le_mul_right m (by omega)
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

theorem qsum_symbolic0258 {h m : ℕ} (hm : 10*h+12≤m) (j : Fin 2) :
    (∑ g,Q h m j g)=if j.val=0 then h*(m+1) else (h+1)*(m+2) := by
  fin_cases j
  · simp only [Q,if_true]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 6≤m by omega)]
    ring
  · simp only [Q,one_ne_zero,if_false]
    rw [sum_recv]
    apply Int.ofNat_inj.mp
    push_cast [Nat.cast_sub (show 4≤m by omega),Nat.cast_sub (show 8*h≤m+2 by omega)]
    ring

#print axioms odd_t4_x_nat_symbolic0258
#print axioms qsum_symbolic0258
end RectangularH3.EarlyTransport46.OuterOddT4
