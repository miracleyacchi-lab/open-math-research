import OrbitRays38
import FluxGrid39

/-! A relaxed three-party budget. It allows unused marks and slack in
one receiver's head to be spent on its own tail, without duplicating
a donor. There is no simultaneous-rank assumption in this definition. -/
namespace RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
structure Terms (b c m K D l k d n j s t : ℕ) : Prop where
  hD : 1≤D
  hK : d+2≤K
  hk : D+3≤k
  hb : b=K+D
  hb' : b=k+d
  hm : m=b+D
  hn : n=b+d
  hc : c=m+l
  hc' : c=n+j
  hd : D≤d
  hd' : d≤D+1
  ha : D+1≤l-t
  hq : d+1≤j-s
  hm' : l≤m
  bs : s≤b
  bt : t≤b
  tailB : j+t+s≤m+1
  tailA : j+1+s≤m+1
  lenA : l+t≤m+1
  topB : k*s+(j-s)≤2*b+s*(D+1)
  topA : K*t+(l-t)≤2*b+t*d
  cutB : (D+2)*m<k*(j-s)
  cutA : (D+3)*(m+1)<K*(l-t)
  cutH : (d+2)*n<(K-1)*(l-1)
  payB : k*j≤(D+2)*m+2*(b+(D+1))+s*(D+1)
  payA : K*l+(D+1)*s≤(D+3)*(m+1)+2*(b+d)+t*d
  payH : (K-1)*(l-1)-(d+2)*n+d*t≤2*m

variable {b c m K D l u : ℕ}

theorem edgebill (h₀ : 1≤K) (h₁ : 1≤l) :
    (K-1)*(l-1)+K+l=K*l+1 := by
  obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le h₀
  obtain ⟨y,hy⟩ := Nat.exists_eq_add_of_le h₁
  rw [show K-1=x by omega,show l-1=y by omega,hx,hy];ring

theorem basebill (hb : b=K+D) (hm : m=b+D) (hc : c=m+l)
    (he : 2*b*c=m*(b+c+4)+u) : K*l=(D+4)*m+u := by
  rw [hc,hm,hb] at he
  rw [hm,hb]
  nlinarith only [he]

set_option maxHeartbeats 600000 in
theorem one (hD : 1≤D) (hk : D+3≤K) (hb : b=K+D) (hm : m=b+D)
    (hc : c=m+l) (hl : D+4≤l) (hm' : l+3≤m)
    (he : 2*b*c=m*(b+c+4)+u) (head : K+l≤5*D+6)
    (h₀ : K<4*D+u) (h₁ : u≤3*D+5) (h₂ : u≤K+D)
    (h₃ : u+D+1≤K+l) (h₄ : 3<D+u) :
    Terms b c m K D l K D m l 3 1 := by
  have h := basebill hb hm hc he
  have h' := edgebill (K:=K) (l:=l) (by omega) (by omega)
  have h₅ : (D+3)*(m+1)=(D+2)*m+m+D+3 := by ring
  have h₆ : K*l=(D+2)*m+2*m+u := by rw [h];ring
  have h₇ : K*(l-3)=K*l-K*3 := Nat.mul_sub _ _ _
  have h₈ : K*(l-1)=K*l-K := by rw [Nat.mul_sub,Nat.mul_one]
  constructor <;> omega

set_option maxHeartbeats 600000 in
theorem two (hD : 1≤D) (hk : D+4≤K) (hb : b=K+D) (hm : m=b+D)
    (hc : c=m+l) (hl : D+5≤l) (hm' : l+3≤m)
    (he : 2*b*c=m*(b+c+4)+u) (head : K+l≤5*D+6)
    (h₀ : 2*K+3<D+u) (h₁ : u≤K+l+2*D+3) (h₂ : u≤m+2*D+6)
    (h₃ : u+2*D+1≤K+l+m) (h₄ : l+2<D+u) :
    Terms b c m K D l (K-1) (D+1) (m+1) (l-1) 2 3 := by
  have h := basebill hb hm hc he
  have h' := edgebill (K:=K) (l:=l) (by omega) (by omega)
  have h₅ : (D+3)*(m+1)=(D+2)*m+m+D+3 := by ring
  have h₆ : K*l=(D+2)*m+2*m+u := by rw [h];ring
  have h₇ : K*(l-3)=K*l-K*3 := Nat.mul_sub _ _ _
  have h₈ : (K-1)*(l-1-2)=(K-1)*(l-1)-(K-1)*2 := Nat.mul_sub _ _ _
  have h₉ : (D+1+2)*(m+1)=(D+3)*(m+1) := by ring
  constructor <;> omega

#print axioms edgebill
#print axioms basebill
#print axioms one
#print axioms two
end RectangularH3.Four.Bins.Shape.Opposite.Asym.Cascade.Split.Double.Seam
