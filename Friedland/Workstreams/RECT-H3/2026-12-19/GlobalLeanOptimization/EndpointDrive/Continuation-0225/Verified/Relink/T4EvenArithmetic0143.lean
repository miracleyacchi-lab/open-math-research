import EarlyBoundsArithmetic0143
import T4EvenQuota0143

namespace RectangularH3.Backwards107
open EarlyTransport46

/-- At t=4 the exact maximum-rank threshold is quadratic.  For odd-odd
the residue is 2; in either even parity it is 4. -/
theorem early_four_exact0143 {a b : ℕ} (ha : 4≤a) (hab : a≤b) :
    expected a b (a+b+2)=(a*(2*b+4)+3)/4 ↔
      (if b%2=0 ∨ a%2=0 then a*a-a else 2*(a*a)-a)<b := by
  have h := early_rounding_exact0058 (a:=a) (b:=b) (t:=4) ha hab (by decide)
  rw [earlyDelta_eq0143,show a+b-2+4=a+b+2 by omega,
    show a+b+(a+b+2)-2=2*(a+b) by omega,
    show a*4*(2*a-4+4)=8*(a*a) by rw [show 2*a-4+4=2*a by omega]; ring] at h
  rw [h]
  have hb : b%2=0 ∨ b%2=1 := by omega
  rcases hb with h0|h1
  · rw [if_pos (Or.inl h0)]
    simp only [earlyDelta0143,h0,mul_zero,zero_add]
    have hD : (a*4+3)%4+1=4 := by omega
    rw [hD]
    omega
  · have ha : a%2=0 ∨ a%2=1 := by omega
    rcases ha with hA|hA
    · rw [if_pos (Or.inr hA)]
      simp only [earlyDelta0143,h1]
      have hD : (a*(2*1+4)+3)%4+1=4 := by omega
      rw [hD]
      omega
    · rw [if_neg (by omega)]
      simp only [earlyDelta0143,h1]
      have hD : (a*(2*1+4)+3)%4+1=2 := by omega
      rw [hD]
      omega

theorem early_four_even_hits0143 {a b : ℕ} (ha : 8≤a) (hab : a≤b)
    (he : b%2=0 ∨ a%2=0) (hb : a*a-a<b) :
    let c := a+b+2
    (∃ m : ℕ, expected a b c=a*m) ∨
      (∃ h m : ℕ, a=2*h ∧ EvenPureQuota1858 h b c (expected a b c)
        (m+1) (m+2) (m+1) (m+2)) := by
  let m:=b/2
  have hb2:b=2*m+b%2 := by dsimp [m];omega
  have hr := (early_four_exact0143 (by omega) hab).mpr (by rwa [if_pos he])
  have hr' : expected a b (a+b+2)=a*m+(a*(2*(b%2)+4)+3)/4 := by
    rw [hr]
    rw [show a*(2*b+4)+3=(a*(2*(b%2)+4)+3)+(a*m)*4 by
      conv_lhs => rw [hb2]
      ring, Nat.add_mul_div_right _ _ (by decide : 0<4)]
    omega
  by_cases hp : b%2=0
  · have hdiv : expected a b (a+b+2)=a*(m+1) := by
      rw [hr',hp]
      norm_num
      rw [show a*4+3=3+a*4 by omega,Nat.add_mul_div_right _ _ (by decide : 0<4)]
      ring
    exact Or.inl ⟨m+1,hdiv⟩
  · have hp1 : b%2=1 := by omega
    let h:=a/2
    have hae : a=2*h := by have := he.resolve_left hp; dsimp [h]; omega
    have hh : 4≤h := by omega
    have hmin : 56≤a*a-a := by
      have hm := Nat.mul_le_mul ha (show 7≤a-1 by omega)
      rwa [Nat.mul_sub_left_distrib,Nat.mul_one] at hm
    have hm : 14≤m := by omega
    have hR : expected a b (a+b+2)=2*h*m+3*h := by
      rw [hr',hp1,hae]
      norm_num
      rw [show (2*h)*6+3=3+(3*h)*4 by ring,Nat.add_mul_div_right _ _ (by decide : 0<4)]
      omega
    right
    refine ⟨h,m,hae,?_⟩
    rw [hR,show a+b+2=2*m+2*h+3 by omega,show b=2*m+1 by omega]
    exact early_even_owner_t4_quota0143 hh hm

#print axioms early_four_exact0143
#print axioms early_four_even_hits0143
end RectangularH3.Backwards107
