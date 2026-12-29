import Book718
namespace RectangularH3.Upper.Ridge.Eight
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 110000
variable {a b c e l r d m n lo hi : ℕ}

theorem step720 {x y:ℕ} (hd:10≤d) (u:x≤y) (v:y<9) (n:ℕ) :
    y+d*(9-y)≤x+d*(9-x) ∧ n-x-d*(9-x)≤n-y-d*(9-y) := by
  have s:=Nat.mul_le_mul_left (y-x) (show 1≤d by omega)
  have t:=Nat.mul_sub d 9 x
  have g:=Nat.mul_sub d 9 y
  have p:=Nat.mul_le_mul_left d (show x≤9 by omega)
  have q:=Nat.mul_le_mul_left d (show y≤9 by omega)
  have k:=Nat.mul_sub d y x
  have z:=Nat.mul_le_mul_left d u
  rw [Nat.mul_comm (y-x) d] at s
  omega

theorem safe720 (ok:box a b d lo hi) (N:ℕ) (h:lo+10-d-(b-1)*9≤N)
    (g:N≤hi+10-(d-1)-(b-1)*9) :
    safe652 (a-10) (b-1) 9 d (d-9+(d-9+1)-1) N ((b-1)*(d-9)+(9*9-(b-1))) := by
  unfold box at ok
  dsimp only at ok
  obtain ⟨hd,_,yt,xt,vol,rate,cap⟩:=ok
  let x:=(lo+10-d-(b-1)*9)/(a-10)
  let y:=(hi+10-(d-1)-(b-1)*9)/(a-10)
  let z:=N/(a-10)
  let A (t:ℕ):=b-1-t-d*(9-t)
  let v:=d-9
  let w:=v+(v+1)-1
  have xz:x≤z:=Nat.div_le_div_right h
  have zy:z≤y:=Nat.div_le_div_right g
  have lt:z<9:=zy.trans_lt yt
  have less:=step720 hd xz lt (b-1)
  have l:A x≤A z:=less.2
  have u:A z≤A y:=(step720 hd zy yt (b-1)).2
  refine ⟨lt,less.1.trans xt,vol.trans ((Nat.mul_le_mul_left (a-10) l).trans (Nat.le_add_right _ _)),.inr ?_⟩
  have rise:=Nat.mul_le_mul_right (A z-A x) cap
  change w*(A z-A x)≤(a-10)*(A z-A x) at rise
  rw [Nat.mul_sub w (A z) (A x),Nat.mul_sub (a-10) (A z) (A x)] at rise
  have t:=Nat.mul_le_mul_left w l
  have t':=Nat.mul_le_mul_left (a-10) l
  have f:=Nat.mul_le_mul_right (v+1) (show A z+(d-1)+z≤A y+(d-1)+y by omega)
  change w*A x+(A y+(d-1)+y)*(v+1)<(a-10)*A x at rate
  change w*A z+(A z+(d-1)+z)*(v+1)<(a-10)*A z+(A z+(d-1)-1)
  omega

theorem box720 (ha:48≤a) (ab:a≤b) (lo':lo≤e) (hi':e≤hi) (hd:(e+9)/b+1=d)
    (ok:box a b d lo hi) : ticket654 a b e 9 := by
  unfold ticket654
  dsimp only
  rw [hd]
  exact ⟨by decide,by omega,ab,ok.1,ok.2.1,by omega,
    safe720 ok _ (by omega) (by omega),safe720 ok _ (by omega) (by omega)⟩
#print axioms box720
end RectangularH3.Upper.Ridge.Eight
