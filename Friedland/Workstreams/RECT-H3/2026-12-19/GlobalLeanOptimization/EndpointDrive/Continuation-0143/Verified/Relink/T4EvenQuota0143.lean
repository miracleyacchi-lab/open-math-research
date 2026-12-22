import EvenPureQuotaPhysical1858
import ThirdShiftCapacity102
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace RectangularH3.EarlyTransport46

theorem early_even_owner_t4_quota0143 {h m : ℕ} (hh:4≤h)(hm:14≤m) :
    EvenPureQuota1858 h (2*m+1) (2*m+2*h+3) ((2*h)*m+3*h)
      (m+1) (m+2) (m+1) (m+2) := by
  have hLo : 8*m≤(2*h)*m := Nat.mul_le_mul_right m (by omega)
  have h0 : ((m+1)+(m+2))-(2*m+1)=2 := by omega
  have hT : 2*m+2*h+3-((m+1)+(m+2))=2*h := by omega
  have hs0 : 3*((m+1+(2*h)-1)/(2*h))≤m-1 := by
    have h0 := directFour_ceil_width102 (m:=m+1) (M:=m+1) (e:=2*h) (f:=8) (by decide) (by omega) (by omega)
    omega
  have hs1 : 3*((m+2+(2*h)-1)/(2*h))≤m-1 := by
    have h1 := directFour_ceil_width102 (m:=m+1) (M:=m+2) (e:=2*h) (f:=8) (by decide) (by omega) (by omega)
    omega
  have hHall : (4*h-1)*5+3*(m+2)≤(2*h)*m+3*h := by
    have h0 : 8*m≤(2*h)*m := hLo
    have hB : (2*h-3)*14≤(2*h-3)*m := Nat.mul_le_mul_left _ hm
    have hC : (2*h-3)*m=(2*h)*m-3*m := by rw [Nat.sub_mul]
    have hD : (2*h-3)*14=28*h-42 := by rw [Nat.sub_mul,show 2*h*14=28*h by ring]
    rw [hD,hC] at hB
    omega
  refine ⟨by omega,by ring,by rfl,by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h0,hT];omega
  · rw [h0];omega
  · rw [h0];omega
  · rw [h0]
    simpa only [show h*2+h*2-1=4*h-1 by omega,
      show 2*2+1=5 by decide, show max (m+1) (m+2)=m+2 by omega,
      show m+2+2*(m+2)=3*(m+2) by ring] using hHall
  · rw [h0]
    simpa only [show h*2+h*2-1=4*h-1 by omega,
      show 2*2+1=5 by decide, show max (m+1) (m+2)=m+2 by omega,
      show 2*(m+2)+(m+2)=3*(m+2) by ring] using hHall
  · rw [h0,hT];exact hs0.trans (by omega)
  · rw [h0,hT];exact hs1.trans (by omega)
  · rw [h0,hT, show 2*m+1-(m+1)=m by omega]
    have hsub : (m+1)+(m+2)≤(2*h)*m+3*h := by omega
    push_cast [Nat.cast_sub (show m+1≤2*m+1 by omega),Nat.cast_sub hsub]
    nlinarith only [show (4:ℤ)≤h by omega]
  · rw [h0,hT, show 2*m+1-(m+2)=m-1 by omega]
    have hsub : (m+1)+(m+2)≤(2*h)*m+3*h := by omega
    push_cast [Nat.cast_sub (show 1≤m by omega),Nat.cast_sub hsub]
    nlinarith only [show (4:ℤ)≤h by omega]
#print axioms early_even_owner_t4_quota0143
end RectangularH3.EarlyTransport46
