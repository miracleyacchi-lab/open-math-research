import WideScaledRibbon36
import WideDilatedTiling36

/-! Consecutive scales of arbitrary size. The first uses only
unit strips; the second needs both unit and double strips. -/
namespace RectangularH3.Wide29
open Split26
variable {a K q p e t g m u v l r x : ℕ}

theorem staircase_strip (ht : 0<t) (he : 1≤e) (hg : 1≤g)
    (ha : a=e*g+2) (hp : p*t=q*t+m*g) (hgq : g≤q*t)
    (hr : m≤q*t) (hr' : v=0 ∨ 2*m≤q*t)
    (hc : q*t+e*g≤(e*g+1)*e+m)
    (hu : u+v=m+1) (hn : u+2*v=q*t-g) (hw : K=e*(q*t-g)) :
    Scaled a q p t K := by
  have ht' : u*1+v*(1+1)=q*t-g := by omega
  have hr₀ : m*1≤q*t := by omega
  have hr₁ : v=0 ∨ m*(1+1)≤q*t := by omega
  have hm := dilated_tally hgq hu ht' hr₀ hr₁
  refine tiled_scale ht he hg (le_refl 1) ha hp hr₀ hr₁ ?_ (hm.trans hp.symm) ?_
  · rwa [Nat.mul_one,Nat.mul_one]
  · rw [hw,←ht'];ring

namespace Ladder

def A (l r : ℕ) := l*(l+1)*r+2
def Q (r x : ℕ) := r+x
def P (l r x : ℕ) := x*(l*r+1)
def W (l x : ℕ) := l*(l+1)*x

theorem identity (hl : 2≤l) (hx : 1≤x) (r t : ℕ) :
    P l r x*t=Q r x*t+(l*x-1)*(t*r) := by
  have hm : l*x-1+1=l*x :=
    Nat.sub_add_cancel (hx.trans (Nat.le_mul_of_pos_left _ (by omega)))
  unfold P Q
  calc
    _ = t*x+t*(l*x)*r := by ring
    _ = t*x+t*(l*x-1+1)*r := by rw [hm]
    _ = _ := by ring

theorem lower (hl : 2≤l) (hr : 1≤r) (hx : 1≤x) :
    Scaled (A l r) (Q r x) (P l r x) l (W l x) := by
  have h₁ := Nat.le_mul_of_pos_left r (show 0<l by omega)
  have h₂ := Nat.le_mul_of_pos_left x (show 0<l by omega)
  have h₃ := Nat.le_mul_of_pos_left (l*r) (show 0<l+1 by omega)
  have h₄ := Nat.le_mul_of_pos_left ((l+1)*(l*r)) (show 0<l by omega)
  have hq : Q r x*l=l*r+l*x := by unfold Q;ring
  refine staircase_strip (e:=l+1) (g:=l*r) (m:=l*x-1) (u:=l*x) (v:=0)
    (by omega) (by omega) (by omega) (by unfold A;ring)
    (identity hl hx r l) (by omega) (by omega) (.inl rfl) ?_
    (by omega) (by omega) ?_
  · rw [show ((l+1)*(l*r)+1)*(l+1)=l*((l+1)*(l*r))+(l+1)*(l*r)+l+1 by ring]
    omega
  · rw [show Q r x*l-l*r=l*x by omega]
    unfold W;ring

theorem upper (hl : 2≤l) (hr : 1≤r) (hx : 1≤x)
    (hc : (l-1)*x≤(l+1)*r+1) :
    Scaled (A l r) (Q r x) (P l r x) (l+1) (W l x) := by
  have h₁ := Nat.le_mul_of_pos_left r (show 0<l+1 by omega)
  have h₂ := Nat.le_mul_of_pos_left x (show 0<l by omega)
  have h₃ := Nat.mul_le_mul_right ((l+1)*r) hl
  have h₄ := Nat.mul_le_mul_right (l*((l+1)*r)) hl
  have h₅ := Nat.le_mul_of_pos_left x (show 0<l-1 by omega)
  have h₆ : (l-1)*x+x=l*x := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  have hq : Q r x*(l+1)=(l+1)*r+l*x+x := by unfold Q;ring
  refine staircase_strip (e:=l) (g:=(l+1)*r) (m:=l*x-1) (u:=(l-1)*x) (v:=x)
    (by omega) (by omega) (by omega) (by unfold A;ring)
    (identity hl hx r (l+1)) (by omega) (by omega) (.inr (by omega)) ?_
    (by omega) (by omega) ?_
  · rw [show (l*((l+1)*r)+1)*l=l*(l*((l+1)*r))+l by ring]
    omega
  · rw [show Q r x*(l+1)-(l+1)*r=l*x+x by omega]
    unfold W;ring

#print axioms lower
#print axioms upper
end Ladder
#print axioms staircase_strip
end RectangularH3.Wide29
