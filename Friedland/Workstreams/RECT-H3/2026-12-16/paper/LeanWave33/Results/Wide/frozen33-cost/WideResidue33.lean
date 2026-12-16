import WideContactCost32

/-! Eliminate the apparent slack obstruction for every fixed full
charge layer at sufficiently large width. -/
namespace RectangularH3.Wide29
open Packet.Multi.Spare
variable {a b c R n t k d : ℕ}

/-- The exact ceiling residue is congruent to a*n*(n−m) modulo b+n.
A nonnegative representative strictly below b+n is a lower bound.
No periodicity assumption on b, c or the expected rank is used. -/
theorem residue_floor (H : Strict a b c) (he : deficit a b c=b+n)
    (hm : a-2≤n) (hu : a*n*(n-(a-2))<b+n) :
    a*n*(n-(a-2))≤slack32 a b c := by
  let m := a-2
  let p := a-1
  let r := expected a b c
  let E := b+n
  let X := p*(b+m)
  let Y := a*n+c
  let Z := a*n*(n-m)
  have ha := H.first
  obtain ⟨_,hr,hs,_⟩ := ceiling_bounds H
  have hsum : r+E=a*b := by unfold r E;rw [←he];unfold deficit;omega
  have hp : p+1=a := by unfold p;omega
  have hrn : r+n=p*b := by
    have hb' : p*b+b=a*b := by rw [←Nat.succ_mul,Nat.succ_eq_add_one,hp]
    unfold E at hsum
    omega
  have hz : Z+a*n*m=a*n*n := by
    unfold Z
    rw [←Nat.mul_add,Nat.sub_add_cancel hm]
  have formula : slack32 a b c+Y*E=Z+X*E := by
    have hsl : slack32 a b c+a*b*c=(b+m+c)*r := by
      unfold slack32
      rw [Nat.sub_add_cancel hs, show a+b+c-2=b+m+c by unfold m;omega]
    have hcross : slack32 a b c+c*E=r*(b+m) := by
      suffices slack32 a b c+c*E+r*c=r*(b+m)+r*c from Nat.add_right_cancel this
      calc
        _ = slack32 a b c+(r+E)*c := by ring
        _ = _ := by rw [hsum,hsl];ring
    calc
      _ = slack32 a b c+c*E + a*n*E := by unfold Y;ring
      _ = r*(b+m) + a*n*E := by rw [hcross]
      _ = r*(b+m)+a*n*b+(Z+a*n*m) := by rw [hz]; unfold E;ring
      _ = Z+(r+n)*(b+m)+p*n*(b+m) := by rw [←hp];ring
      _ = _ := by rw [hrn];unfold X E;ring
  change Z≤slack32 a b c
  by_contra! h
  have hy : X<Y := by
    by_contra! h'
    have := Nat.mul_le_mul_right E h'
    omega
  have ht := Nat.mul_le_mul_right E (show X.succ≤Y from hy)
  rw [Nat.succ_mul] at ht
  change Z<E at hu
  omega

theorem layers_fit (H : Strict a b c) (he : deficit a b c=b+(a-2)*k) :
    k<b ∧ c+(a-2)*k≤(a-1)*b := by
  have ha := H.first
  have hb := H.ordered₂
  obtain ⟨hc,hr,_,_⟩ := ceiling_bounds H
  have hsum : deficit a b c + expected a b c=a*b := by unfold deficit;omega
  have hx : (a-2)*b+b+b=a*b := by
    rw [←Nat.succ_mul,←Nat.succ_mul,Nat.succ_eq_add_one,
      show a-2+1+1=a by omega]
  have hy : (a-1)*b+b=a*b := by
    rw [←Nat.succ_mul,Nat.succ_eq_add_one,show a-1+1=a by omega]
  exact ⟨Nat.lt_of_mul_lt_mul_left (show (a-2)*k<(a-2)*b by omega),by omega⟩

/-- The residue lower bound absorbs the entire rounding loss. -/
theorem residue_payment (ha : 4≤a) (ht : 0<t) (hd : d<k)
    (hb : b=t*k+d) (hc : c+(a-2)*k≤(a-1)*b) :
    (a-2)*d*(a-2+c)≤t*(a*((a-2)*k)*((a-2)*k-(a-2))) := by
  let m := a-2
  have hk : 1≤k := by omega
  have H₁ : m≤m*k := Nat.le_mul_of_pos_right m hk
  have H₂ : k≤t*k := Nat.le_mul_of_pos_left k ht
  have H₃ : m+c≤(a-1)*(2*(t*k)) := by
    have H₄ := Nat.mul_le_mul_left (a-1) (show b≤2*(t*k) by omega)
    change c+m*k≤(a-1)*b at hc
    omega
  have H₄ : 2*(a-1)≤a*m := by
    have := Nat.mul_le_mul_left a (show 2≤m by unfold m;omega)
    omega
  change m*d*(m+c)≤t*(a*(m*k)*(m*k-m))
  calc
    _ ≤ m*(k-1)*((a-1)*(2*(t*k))) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left m (by omega)) H₃
    _ = 2*(a-1)*(m*(k-1)*t*k) := by ring
    _ ≤ a*m*(m*(k-1)*t*k) := Nat.mul_le_mul_right _ H₄
    _ = t*(a*(m*k)*(m*(k-1))) := by ring
    _ = _ := by rw [Nat.mul_sub,Nat.mul_one]

#print axioms residue_floor
#print axioms layers_fit
#print axioms residue_payment
end RectangularH3.Wide29
