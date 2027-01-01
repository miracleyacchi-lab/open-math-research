import U2Bare128
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}

theorem rent129 (size:8*(d+7)≤m) (hl:4≤l)
    (ha:shape128 a h s) (eq:r=a*m+h) (cost:b+d=2*m)
    (hi:i<a) (g:Nat):
    M a r (half127 a m) g i≤F a b r (half127 a m) g i*l:=by
  obtain ⟨_,cap,_,sp⟩:=bounds128 ha eq cost hi
  have small:active (half127 a m) g i≤m-m/2:=by
    unfold active
    split
    · change m/2≤m-m/2
      omega
    split
    · exact Nat.le_refl _
    exact Nat.zero_le _
  unfold M F
  split
  · omega
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hl)
  omega

theorem need129 (k:Nat) (le:k≤m) (_base:3≤a)
    (u:l≤(a-3)+(p+1)) (v:l≤(a-3)+(q+1)) (count1:(a-3)*m≤W):
    k*l≤0+W+(m/2*(p+1)+(m-m/2)*(q+1)):=by
  have main:=Nat.mul_le_mul_right l le
  have f:=Nat.mul_le_mul_left (m/2) u
  have t:=Nat.mul_le_mul_left (m-m/2) v
  rw [Nat.mul_add] at f t
  have r1:m/2*l+(m-m/2)*l=m*l:=by rw [←Nat.add_mul,show m/2+(m-m/2)=m by omega]
  have r2:m/2*(a-3)+(m-m/2)*(a-3)=(a-3)*m:=by
    rw [←Nat.add_mul,show m/2+(m-m/2)=m by omega,Nat.mul_comm]
  omega

theorem rows129 (ha:shape128 a h s) (big:8*(d+7)≤m) (edge:5≤2*d+s)
    (eq:r=a*m+h) (cost:b+d=2*m) (ce:c+2=2*m+d+s+a) (hg:g<a):
    valid a b c r (half127 a m) g=true:=by
  obtain ⟨hi,hj,ig,jg,ij,ni,nj,pr,npr,_,_,s1,t1,s2,t2⟩:=form128 ha hg
  have ma:=ha.1
  have sm:s≤3:=by
    obtain ⟨a56,sm,lo,up⟩:=ha
    rcases a56 with rfl|rfl <;> omega
  have hn:0<a:=by omega
  have eh:ell a c r g+vv128 a h (prev a g)+2=d+s+a:=by
    have v:vv128 a h (prev a g)≤2:=(form128 ha pr).2.2.2.2.2.2.2.2.2.2.1
    unfold ell
    rw [val128 hn eq,val128 hn eq]
    unfold vv128 at v ⊢
    rw [npr] at v ⊢
    omega
  have vp:vv128 a h (prev a g)≤2:=(form128 ha pr).2.2.2.2.2.2.2.2.2.2.1
  have hl:4≤ell a c r g:=by omega
  have hu:ell a c r g≤d+7:=by omega
  have dime:K a b r g≤m:=by
    unfold K
    rw [val128 hn eq]
    omega
  have pi:=share128 hn eq cost (ar127 a g)
  have qj:=share128 hn eq cost (br127 a g)
  have ua:3*ell a c r g≤m/2:=by omega
  have ub:3*ell a c r g≤m-m/2:=by omega
  have w1:shared a b r (ar127 a g)+2≤ell a c r g:=by omega
  have w2:shared a b r (br127 a g)+2≤ell a c r g:=by omega
  have enough:=mass127 (r:=r) (m:=m) (u:=half127 a m) hg pr hi hj
    (show m/2+(m-m/2)=m by omega) (fun t ht=>(bounds128 ha eq cost ht).1)
  unfold valid
  dsimp only [half127]
  rw [Bool.and_eq_true]
  constructor
  · apply decide_eq_true
    obtain ⟨mi,_,_,si⟩:=bounds128 ha eq cost hi
    obtain ⟨mj,_,_,sj⟩:=bounds128 ha eq cost hj
    exact ⟨hi,hj,ig,jg,ij,ni,nj,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact fast126 (by omega) (by omega) (cover126 ua w1) (cover126 ub w2) _ _
    (need129 _ dime (by omega) (by omega) (by omega) enough)
    (fun t ht=>rent129 big hl ha eq cost ht g)

#print axioms rows129
end RectangularH3.U2Jan.Num120
