import V24Combine
open RectangularH3 RectangularH3.Backwards107 RectangularH3.PaperPencil
namespace RectangularH3.V24Central

set_option maxHeartbeats 2000000

/-- The two sides of the rounding estimate in (104), with explicit integral slack. -/
theorem degree13 {a b t c r m : ℕ} (ha : 13≤a) (hb : 0<b) (hc : a+b-2+t=c)
    (hr : expected a b c=r) (hm : r/a=m) :
    b*t+ b*(a+b-2+c) < (2*m+2)*(a+b-2+c) ∧
    2*m*(a+b-2+c) < b*t + (b+1)*(a+b-2+c) := by
  obtain ⟨le,lt⟩ := native_rank_slack_738 a b c (by omega) hb
  rw [hr] at le lt
  have pos : 0<a := by omega
  have ml : m*a ≤ r := (Nat.le_div_iff_mul_le pos).mp hm.ge
  have mh : r < (m+1)*a := (Nat.div_lt_iff_lt_mul pos).mp (by omega)
  have lp : 0<a+b-2+c := by omega
  have eq : t+(a+b-2+c)=2*c := by omega
  have et := congrArg (fun x:ℕ => a*b*x) eq
  constructor
  · have h := le.trans_lt (Nat.mul_lt_mul_of_pos_right mh lp)
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    nlinarith only [et,h]
  · have h := lt_of_le_of_lt (Nat.mul_le_mul_right _ ml) lt
    apply Nat.lt_of_mul_lt_mul_left (a:=a)
    nlinarith only [et,h,Nat.mul_le_mul_right (a+b-2+c) (show 2≤a by omega)]

theorem sharpA13 {a b t : ℕ} (ha : 13≤a) :
    (a-1)*(2*b+t+a-4)+4*a < a*(2*b+t+a+1) := by
  have id : (a-1)*(2*b+t+a-4)+(2*b+t+a-4)=a*(2*b+t+a-4) := by
    rw [←Nat.succ_mul,show (a-1).succ=a by omega]
  have eq := congrArg (fun x:ℕ => a*x) (show 2*b+t+a+1=(2*b+t+a-4)+5 by omega)
  rw [Nat.mul_add _ _ 5] at eq
  omega

theorem seamBounds {a b t c r m : ℕ} (ha : 25≤a) (wide : 48*a≤b)
    (hc : a+b-2+t=c) (hr : expected a b c=r) (hm : r/a=m)
    (endpt : c+6 ≤ 2*(a+b-2)) (hi : 3*b<deficit a b c) :
    6*r+3*a<4*a*b ∧ r*(a+b-2+c)-a*b*c < a+b-2+c ∧
    (r*(a+b-2+c)-a*b*c)/a+1 ≤ b/6 ∧
    (37*b<100*t → 3*b < 20*(2*m-b)) ∧
    (4*b<5*t → 279*b < 1000*(2*m-b)) ∧
    (5*t≤4*b → (2*m-b)≤2*b/7+1 ∧ t<3*((2*m-b)+2)) := by
  have bp : 0<b := by omega
  have h := true_wide_central_854 a b c (by omega) (by omega) endpt hi
  rw [hr] at h
  obtain ⟨hl,hu⟩ := native_rank_slack_738 a b c (by omega) bp
  rw [hr] at hl hu
  obtain ⟨bot,top⟩ := degree13 (by omega) bp hc hr hm
  let W := a+b-2+c
  let D := 2*m-b
  have lo : b*t < (D+2)*W := by
    have z := Nat.mul_le_mul_right W (show 2*m+2 ≤ b+(D+2) by omega)
    rw [Nat.add_mul b] at z
    unfold W at *
    omega
  have up : D*W < b*t+W := by
    by_cases e : b ≤ 2*m
    · rw [show 2*m=b+D by omega,Nat.add_mul,Nat.add_mul,one_mul] at top
      unfold W
      omega
    · rw [show D=0 by omega,zero_mul]
      unfold W
      omega
  have lb (x y : ℕ) (z : x*W ≤ y*t) (xp:0<x) : x*b<y*(D+2) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=t)
    nlinarith only [Nat.mul_le_mul_left (D+2) z, Nat.mul_lt_mul_of_pos_left lo xp]
  refine ⟨h,by omega,?_,?_,?_,?_⟩
  · rw [Nat.add_one_le_iff,Nat.div_lt_iff_lt_mul (by omega)]
    have := Nat.mul_le_mul_left (b/6) ha
    omega
  · intro e
    have := lb 888 5788 (by unfold W;omega) (by decide)
    omega
  · intro e
    have := lb 96 341 (by unfold W;omega) (by decide)
    omega
  · intro e
    have z : 7*t≤2*W := by unfold W;omega
    have u : 7*D<2*b+7 := by
      apply Nat.lt_of_mul_lt_mul_right (a:=W)
      nlinarith only [up,Nat.mul_le_mul_left b z]
    have v : t < 3*(D+2) := by
      apply Nat.lt_of_mul_lt_mul_left (a:=b)
      nlinarith only [lo, Nat.mul_le_mul_left (D+2) (show W≤3*b by unfold W;omega)]
    change D ≤ _ ∧ _
    exact ⟨by omega,v⟩
end RectangularH3.V24Central
