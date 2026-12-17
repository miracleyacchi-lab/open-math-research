import ThirdFourOwnerWidth101
import ThirdFourExactTrigger102
import Mathlib.Tactic.Ring

namespace RectangularH3.EarlyTransport46
open scoped Nat

def thirdFourM102 (b : Nat) : Nat := (2*b+3)/4
def thirdFourY102 (b : Nat) : Nat := (2*b+3)%4
def thirdFourH102 (a b : Nat) : Nat := (a*thirdFourY102 b+3)/4
def thirdFourBit102 (a h i : Nat) : Nat := ((i+1)*h)/a-(i*h)/a

theorem third_four_rank_split102 (a b : Nat) :
    thirdFourRank101 a b = a*thirdFourM102 b+thirdFourH102 a b := by
  have hx : 2*b+3=4*thirdFourM102 b+thirdFourY102 b := by
    simpa only [thirdFourM102,thirdFourY102,Nat.add_comm] using
      (Nat.mod_add_div (2*b+3) 4).symm
  have h := congrArg (fun z : ℕ => a*z+3) hx
  change a*(2*b+3)+3 = a*(4*thirdFourM102 b+thirdFourY102 b)+3 at h
  have h' : a*(4*thirdFourM102 b+thirdFourY102 b)+3 =
      4*(a*thirdFourM102 b)+(a*thirdFourY102 b+3) := by ring
  change (a*(2*b+3)+3)/4=a*thirdFourM102 b+(a*thirdFourY102 b+3)/4
  rw [h,h',Nat.mul_add_div (by decide : 0<4)]

theorem third_four_word_parity102 {a b : Nat} (ha : 4≤a) (hb : 17≤b) :
    let m := thirdFourM102 b
    let y := thirdFourY102 b
    let h := thirdFourH102 a b
    9≤m ∧ a*y≤4*h ∧ h<a ∧
      ((b=2*m ∧ y=3 ∧ 3≤h ∧ a≤2*h) ∨
        (b+1=2*m ∧ y=1 ∧ 2*h<a)) := by
  dsimp only [thirdFourM102,thirdFourY102,thirdFourH102]
  have hb' : b=2*(b/2) ∨ b=2*(b/2)+1 := by omega
  rcases hb' with hb'|hb'
  · have hy : (2*b+3)%4=3 := by omega
    rw [hy]
    simp only [Nat.mul_comm a 3]
    refine ⟨by omega,by omega,by omega,Or.inl ⟨by omega,trivial,by omega,by omega⟩⟩
  · have hy : (2*b+3)%4=1 := by omega
    rw [hy,Nat.mul_one]
    refine ⟨by omega,by omega,by omega,Or.inr ⟨by omega,rfl,by omega⟩⟩

private theorem third_four_floor_increment102 {a : Nat} (ha : 0<a) (x y : Nat) :
    y/a ≤ (x+y)/a-x/a ∧ (x+y)/a-x/a≤y/a+1 := by
  have hx : x = a*(x/a)+x%a := by rw [Nat.add_comm,Nat.mod_add_div]
  have hy : y = a*(y/a)+y%a := by rw [Nat.add_comm,Nat.mod_add_div]
  have hh : (x+y)/a = x/a+y/a+(x%a+y%a)/a := by
    calc
      _ = (a*(x/a+y/a)+(x%a+y%a))/a := by
        congr 1
        conv_lhs => rw (occs := [1]) [hx]
        conv_lhs => rw (occs := [1]) [hy]
        ring
      _ = _ := Nat.mul_add_div ha _ _
  have hrx := Nat.mod_lt x ha
  have hry := Nat.mod_lt y ha
  have hh' : (x%a+y%a)/a<2 := (Nat.div_lt_iff_lt_mul ha).2 (by omega)
  clear hx hy
  simp only [hh,Nat.add_assoc,Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.lt_succ_iff.mp hh') _⟩

theorem third_four_bit_period102 {a : Nat} (ha : 0<a) (h i : Nat) :
    thirdFourBit102 a h (i+a)=thirdFourBit102 a h i := by
  have he (j : Nat) : (j+a)*h/a=h+j*h/a := by
    rw [show (j+a)*h=a*h+j*h by ring,Nat.mul_add_div ha]
  have hh : i+a+1=(i+1)+a := by omega
  unfold thirdFourBit102
  rw [hh,he,he,Nat.add_sub_add_left]

theorem third_four_bits_exact102 {a : Nat} (ha : 0<a) (h i : Nat) :
    (h/a≤thirdFourBit102 a h i ∧ thirdFourBit102 a h i≤h/a+1) ∧
    ((2*h)/a≤thirdFourBit102 a h i+thirdFourBit102 a h (i+1) ∧
      thirdFourBit102 a h i+thirdFourBit102 a h (i+1)≤(2*h)/a+1) ∧
    (4*h)/a≤thirdFourBit102 a h i+thirdFourBit102 a h (i+1)+
      thirdFourBit102 a h (i+2)+thirdFourBit102 a h (i+3) := by
  have hdiv (k : Nat) : (k*h)/a ≤ ((i+k)*h)/a-(i*h)/a ∧
      ((i+k)*h)/a-(i*h)/a≤(k*h)/a+1 := by
    simpa only [Nat.add_mul] using third_four_floor_increment102 ha (i*h) (k*h)
  have hmono (j : Nat) : ((i+j)*h)/a ≤ ((i+j+1)*h)/a :=
    Nat.div_le_div_right (Nat.mul_le_mul_right _ (by omega))
  have h1 := hdiv 1
  rw [Nat.one_mul] at h1
  have h2 := hdiv 2
  have h4 := (hdiv 4).1
  have hm0 : (i*h)/a≤((i+1)*h)/a := by simpa only [Nat.add_zero] using hmono 0
  have hm1 : ((i+1)*h)/a≤((i+2)*h)/a := by simpa only [show i+1+1=i+2 by omega] using hmono 1
  have hm2 : ((i+2)*h)/a≤((i+3)*h)/a := by simpa only [show i+2+1=i+3 by omega] using hmono 2
  have hm3 : ((i+3)*h)/a≤((i+4)*h)/a := by simpa only [show i+3+1=i+4 by omega] using hmono 3
  simp only [thirdFourBit102,show i+1+1=i+2 by omega,show i+2+1=i+3 by omega,show i+3+1=i+4 by omega]
  omega

/-- In the exceptional e=5 width subcase, the genuine a=6 direct trigger
excludes every b<45. This is exact (not a tested range). -/
theorem third_four_six_width102 {b : Nat}
    (h : thirdLiteralExpected101 6 b (6+b+1)=(6*(2*b+3)) ⌈/⌉ 4) : 45≤b := by
  have hb := (third_four_trigger_iff102 (a:=6) (b:=b) (by decide)).mp h
  change 6*(6*6-3) < (6*(2*b+3)+4-4*((6*(2*b+3)) ⌈/⌉ 4))*(2*6+2*b-1) at hb
  rw [Nat.ceilDiv_eq_add_pred_div] at hb
  have hτ : 6*(2*b+3)+4-4*((6*(2*b+3)+4-1)/4)=2 := by omega
  rw [hτ] at hb
  omega

#print axioms third_four_rank_split102
#print axioms third_four_word_parity102
#print axioms third_four_bit_period102
#print axioms third_four_bits_exact102
#print axioms third_four_six_width102
end RectangularH3.EarlyTransport46
