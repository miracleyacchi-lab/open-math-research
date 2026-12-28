import Whole97
namespace RectangularH3.Upper.Shared97
open Backwards107
set_option Elab.async false
set_option maxHeartbeats 19500000
set_option maxRecDepth 140000
variable {a b c r l y e m : ℕ}
theorem choose6 (hi:l≤154) (py:0<y) (gap:y+42<l) :
    ∃ m u : ℕ,1≤m ∧ m≤4 ∧ u≤6 ∧ m*l≤u*(y+30) ∧ u*y≤m*l := by
  rcases (show (1*l≤6*(y+30) ∧ 6*y≤1*l) ∨
    (1*l≤4*(y+30) ∧ 4*y≤1*l) ∨
    (1*l≤3*(y+30) ∧ 3*y≤1*l) ∨
    (1*l≤2*(y+30) ∧ 2*y≤1*l) ∨
    (2*l≤3*(y+30) ∧ 3*y≤2*l) ∨
    (3*l≤4*(y+30) ∧ 4*y≤3*l) ∨
    (4*l≤5*(y+30) ∧ 5*y≤4*l) by omega) with w|w|w|w|w|w|w
  · exact ⟨1,6,by decide,by decide,by decide,w⟩
  · exact ⟨1,4,by decide,by decide,by decide,w⟩
  · exact ⟨1,3,by decide,by decide,by decide,w⟩
  · exact ⟨1,2,by decide,by decide,by decide,w⟩
  · exact ⟨2,3,by decide,by decide,by decide,w⟩
  · exact ⟨3,4,by decide,by decide,by decide,w⟩
  · exact ⟨4,5,by decide,by decide,by decide,w⟩
def hyp6 (a b c r l e y m : ℕ) : Prop :=
  let k:=y+6*(6-1)
  let v:=c*y ⌈/⌉ l
  let x:=v*l-c*y
  let h:=v ⌈/⌉ m
  let z:=v-(h-1)*m
  let K:=m*l ⌈/⌉ k
  let J:=(z*l-x) ⌈/⌉ k
  let N:=r-K*6-m-k-3
  l+2=a+b ∧ e=6*l+y ∧ 0<y ∧ y+6*(6+1)<l ∧ 1≤m ∧ m≤4 ∧
  0<v ∧ 6*c+v≤r ∧ x<l ∧ 0<h ∧ 0<z ∧ z≤m ∧ 0<J ∧ J≤K ∧ 2≤K ∧ K≤6 ∧
  (h-1)*K+J≤c ∧ 2*k<c ∧ 6*K+2*(k/2)+1<c ∧
  3*6+m≤a ∧ 6*k+9≤(a-6-m)*(b-6-m) ∧
  a*(a+1)/2≤N ∧ m*l+2*a*K+b<N ∧ (K-2)*k+K<2*6*(l-2*6+1)-e

theorem numeric6 (ha : 48≤a) (ab : a≤b) (hb : b≤78) (ll : l+2=a+b)
    (long : 2*l≤c) (total : r+e=a*b) (vol : c*e≤r*l) (bal : e=6*l+y)
    (py : 0<y) (gap : y+42<l) :
    ∃ m, hyp6 a b c r l e y m := by
  let k:=y+30
  let v:=c*y ⌈/⌉ l
  let x:=v*l-c*y
  obtain ⟨m,u,pm,hm,hu,f,g⟩:=choose6 (l:=l) (by omega) py gap
  let h:=v ⌈/⌉ m
  let z:=v-(h-1)*m
  let K:=m*l ⌈/⌉ k
  let J:=(z*l-x) ⌈/⌉ k
  have l0 : 0<l:=by omega
  have pc : 0<c:=by omega
  have pk : 0<k:=by unfold k;omega
  obtain ⟨vp,xl,hp,zp,zm,jp,jk,ku,room⟩:=seating pc l0 pm py pk f g
  have vbudget : 6*c+v≤r:=by
    have limit : 6*c≤r:=by
      apply Nat.le_of_mul_le_mul_right (c:=l) _ l0
      rw [bal] at vol
      nlinarith only [vol,Nat.zero_le (c*y)]
    have u : c*y≤(r-6*c)*l:=by
      rw [bal] at vol
      zify [limit] at vol ⊢
      nlinarith only [vol]
    have vv : v≤r-6*c:=ceilLimit l0 u
    omega
  have lk : k+10<l:=by unfold k;omega
  have nu : k=y+30:=rfl
  have km : m*l≤K*k ∧ K*k<m*l+k:=ceilBounds pk
  have lt : l≤m*l:=by simpa using Nat.mul_le_mul_right l pm
  have gt : m*l≤4*l:=Nat.mul_le_mul_right _ hm
  have low : 2≤K:=by
    by_contra! w
    have h:=Nat.mul_le_mul_right k (show K≤1 by omega)
    omega
  have pay : (K-2)*k+K<2*6*(l-2*6+1)-e := by
    rw [Nat.sub_mul];omega
  have mon:=Nat.zero_le ((a-48)*(b-48))
  have rich : 24*l≤a*b:=by
    zify [ha,show 48≤b by omega] at mon
    nlinarith only [mon,ll,ha,ab]
  have qty:=Nat.mul_le_mul_left a ab
  have dim:=Nat.mul_le_mul (show 37≤a-6-m by omega) (show b-11≤b-6-m by omega)
  have cost:=Nat.mul_le_mul_left (2*a) (show K≤6 by omega)
  have half : a*(a+1)/2≤r-K*6-m-k-3:=by rw [Nat.mul_add,Nat.mul_one];omega
  refine ⟨m,ll,bal,py,gap,pm,hm,vp,vbudget,xl,hp,zp,zm,jp,jk,low,ku.trans hu,room,?_⟩
  have heights : 6*K+2*(k/2)+1<c:=by omega
  have fee : m*l+2*a*K+b<r-K*6-m-k-3:=by omega
  exact ⟨by omega,heights,by omega,by omega,half,fee,pay⟩

#print axioms numeric6
theorem choose7 (hi:l≤236) (py:0<y) (gap:y+56<l) :
    ∃ m u : ℕ,1≤m ∧ m≤4 ∧ u≤6 ∧ m*l≤u*(y+42) ∧ u*y≤m*l := by
  rcases (show (1*l≤6*(y+42) ∧ 6*y≤1*l) ∨
    (1*l≤4*(y+42) ∧ 4*y≤1*l) ∨
    (1*l≤3*(y+42) ∧ 3*y≤1*l) ∨
    (1*l≤2*(y+42) ∧ 2*y≤1*l) ∨
    (2*l≤3*(y+42) ∧ 3*y≤2*l) ∨
    (3*l≤4*(y+42) ∧ 4*y≤3*l) ∨
    (4*l≤5*(y+42) ∧ 5*y≤4*l) by omega) with w|w|w|w|w|w|w
  · exact ⟨1,6,by decide,by decide,by decide,w⟩
  · exact ⟨1,4,by decide,by decide,by decide,w⟩
  · exact ⟨1,3,by decide,by decide,by decide,w⟩
  · exact ⟨1,2,by decide,by decide,by decide,w⟩
  · exact ⟨2,3,by decide,by decide,by decide,w⟩
  · exact ⟨3,4,by decide,by decide,by decide,w⟩
  · exact ⟨4,5,by decide,by decide,by decide,w⟩
def hyp7 (a b c r l e y m : ℕ) : Prop :=
  let k:=y+7*(7-1)
  let v:=c*y ⌈/⌉ l
  let x:=v*l-c*y
  let h:=v ⌈/⌉ m
  let z:=v-(h-1)*m
  let K:=m*l ⌈/⌉ k
  let J:=(z*l-x) ⌈/⌉ k
  let N:=r-K*7-m-k-3
  l+2=a+b ∧ e=7*l+y ∧ 0<y ∧ y+7*(7+1)<l ∧ 1≤m ∧ m≤4 ∧
  0<v ∧ 7*c+v≤r ∧ x<l ∧ 0<h ∧ 0<z ∧ z≤m ∧ 0<J ∧ J≤K ∧ 2≤K ∧ K≤6 ∧
  (h-1)*K+J≤c ∧ 2*k<c ∧ 6*K+2*(k/2)+1<c ∧
  3*7+m≤a ∧ 7*k+9≤(a-7-m)*(b-7-m) ∧
  a*(a+1)/2≤N ∧ m*l+2*a*K+b<N ∧ (K-2)*k+K<2*7*(l-2*7+1)-e

theorem numeric7 (ha : 48≤a) (ab : a≤b) (hb : b≤119) (ll : l+2=a+b)
    (long : 2*l≤c) (total : r+e=a*b) (vol : c*e≤r*l) (bal : e=7*l+y)
    (py : 0<y) (gap : y+56<l) :
    ∃ m, hyp7 a b c r l e y m := by
  let k:=y+42
  let v:=c*y ⌈/⌉ l
  let x:=v*l-c*y
  obtain ⟨m,u,pm,hm,hu,f,g⟩:=choose7 (l:=l) (by omega) py gap
  let h:=v ⌈/⌉ m
  let z:=v-(h-1)*m
  let K:=m*l ⌈/⌉ k
  let J:=(z*l-x) ⌈/⌉ k
  have l0 : 0<l:=by omega
  have pc : 0<c:=by omega
  have pk : 0<k:=by unfold k;omega
  obtain ⟨vp,xl,hp,zp,zm,jp,jk,ku,room⟩:=seating pc l0 pm py pk f g
  have vbudget : 7*c+v≤r:=by
    have limit : 7*c≤r:=by
      apply Nat.le_of_mul_le_mul_right (c:=l) _ l0
      rw [bal] at vol
      nlinarith only [vol,Nat.zero_le (c*y)]
    have u : c*y≤(r-7*c)*l:=by
      rw [bal] at vol
      zify [limit] at vol ⊢
      nlinarith only [vol]
    have vv : v≤r-7*c:=ceilLimit l0 u
    omega
  have lk : k+10<l:=by unfold k;omega
  have nu : k=y+42:=rfl
  have km : m*l≤K*k ∧ K*k<m*l+k:=ceilBounds pk
  have lt : l≤m*l:=by simpa using Nat.mul_le_mul_right l pm
  have gt : m*l≤4*l:=Nat.mul_le_mul_right _ hm
  have low : 2≤K:=by
    by_contra! w
    have h:=Nat.mul_le_mul_right k (show K≤1 by omega)
    omega
  have pay : (K-2)*k+K<2*7*(l-2*7+1)-e := by
    rw [Nat.sub_mul];omega
  have mon:=Nat.zero_le ((a-48)*(b-48))
  have rich : 24*l≤a*b:=by
    zify [ha,show 48≤b by omega] at mon
    nlinarith only [mon,ll,ha,ab]
  have qty:=Nat.mul_le_mul_left a ab
  have dim:=Nat.mul_le_mul (show 37≤a-7-m by omega) (show b-11≤b-7-m by omega)
  have cost:=Nat.mul_le_mul_left (2*a) (show K≤6 by omega)
  have half : a*(a+1)/2≤r-K*7-m-k-3:=by rw [Nat.mul_add,Nat.mul_one];omega
  refine ⟨m,ll,bal,py,gap,pm,hm,vp,vbudget,xl,hp,zp,zm,jp,jk,low,ku.trans hu,room,?_⟩
  have heights : 6*K+2*(k/2)+1<c:=by omega
  have fee : m*l+2*a*K+b<r-K*7-m-k-3:=by omega
  exact ⟨by omega,heights,by omega,by omega,half,fee,pay⟩

#print axioms numeric7
end RectangularH3.Upper.Shared97
