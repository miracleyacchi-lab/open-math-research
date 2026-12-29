import Finite749
namespace RectangularH3.Upper.Ridge
open Move Link Backwards107 CrossRange
set_option Elab.async false
set_option maxHeartbeats 14000000
set_option maxRecDepth 140000
variable {a b c e s j l m d N z H r : ℕ}

theorem plainCost752 (hs:110≤s) (ha:3*s<a) (ab:a≤b) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:b≤5*(s*s))
    (bill:(s+2)*(s+2)≤(b-1)*2) (dl:s+1≤d) (du:d≤s+2)
    (hd:(e+(s+2))/b+1=d) :
    ∃ q:Fin b→ℕ,(∑ i,q i)=e+(s+2+1) ∧ (∀i,0<q i) ∧ Plan a b (s+2) q := by
  have h:(e+(s+2))<(s+2)*b:=(Nat.div_lt_iff_lt_mul (by omega:0<b)).mp (by omega)
  have u:=congrArg (fun t=>s*t) ll
  have w:=Nat.mul_le_mul_left s (show 3*s≤a by omega)
  have y:=Nat.mul_le_mul_left s hs
  have base:1≤b:=by omega
  refine plain745 (by omega) (by omega) ab hd (by omega) du bill ?_ ?_
  · rw [show s+2-2=s by omega]
    zify [base]
    zify at u w y lo hs
    nlinarith only [u,w,y,lo,hs]
  have v:=Nat.mul_le_mul_right (2*s+5) up
  have x:=Nat.mul_le_mul_left b (show 3*s≤a by omega)
  have z:=Nat.mul_le_mul_left (s*s) hs
  have p:e≤b*(s+2):=by rw [Nat.mul_comm];omega
  have f:=Nat.mul_le_mul_left (s+2) lo
  have g:=congrArg (fun t=>(s+2)*t) u
  zify [base,p,show s+2+1≤a by omega]
  zify at f g sq v x y z hs
  nlinarith only [f,g,sq,v,x,y,z,hs]


def Choice752 (s l b e j : ℕ) : Prop :=
  (j=s+2 ∧ (14*(s*s)≤10*b ∨ 100*e≤100*(s*l)+65*b ∨
    (5*(s*s)≤4*b ∧ 100*e≤100*(s*l)+88*b))) ∨
  (j=s+3 ∧ 10*b≤14*(s*s) ∧ 100*(s*l)+65*b≤100*e ∧
    (4*b≤5*(s*s) ∨ 100*(s*l)+88*b≤100*e))

theorem choose752 (s l b e:ℕ) : ∃ j,Choice752 s l b e j := by
  by_cases w:14*(s*s)≤10*b ∨ 100*e≤100*(s*l)+65*b ∨
    (5*(s*s)≤4*b ∧ 100*e≤100*(s*l)+88*b)
  · exact ⟨s+2,.inl ⟨rfl,w⟩⟩
  exact ⟨s+3,.inr ⟨rfl,by omega,by omega,by omega⟩⟩
theorem local752 (hs:110≤s) (_ha:3*s<a) (up:a≤4*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (sq:100*b≤438*(s*s)) (dh:d≤s+6)
    (choice:Choice752 s l b e j) (hm:m+(j+1)=a)
    (n: e+(j+1)≤N+d+(b-1)*j) (z0:N<m*(z+1)) (bp:1≤b) :
    100*(m*(j-z))≤179*b := by
  by_cases jz:j≤z
  · rw [Nat.sub_eq_zero_of_le jz];simp
  have h:=Nat.mul_le_mul_left s hs
  have u:=congrArg (fun t=>s*t) ll
  have v:=congrArg (fun t=>t*(j+1)) hm
  have goal:100*(m*(j+1))≤179*b+100*N:=by
    rcases choice with ⟨rfl,_⟩|⟨rfl,cut,fee,_⟩
    · zify [bp] at n
      zify at h u v up lo sq dh hs ⊢
      nlinarith only [n,h,u,v,up,lo,sq,dh,hs]
    · zify [bp] at n
      zify at h u v up cut fee dh hs ⊢
      nlinarith only [n,h,u,v,up,cut,fee,dh,hs]
  rw [Nat.mul_sub]
  rw [Nat.mul_add,Nat.mul_one] at z0 goal
  omega

theorem broad752 (hs:110≤s) (_ha:3*s<a) (up:a≤22*s)
    (ll:l+2=a+b) (lo:s*l≤e+60) (_sq:100*b≤438*(s*s)) (dh:d≤s+32)
    (choice:Choice752 s l b e j) (hm:m+(j+1)=a)
    (n: e+(j+1)≤N+d+(b-1)*j) (z0:N<m*(z+1)) (bp:1≤b) :
    100*(m*(j-z))≤235*b := by
  by_cases jz:j≤z
  · rw [Nat.sub_eq_zero_of_le jz];simp
  have h:=Nat.mul_le_mul_left s hs
  have u:=congrArg (fun t=>s*t) ll
  have v:=congrArg (fun t=>t*(j+1)) hm
  have goal:100*(m*(j+1))≤235*b+100*N:=by
    rcases choice with ⟨rfl,_⟩|⟨rfl,cut,fee,_⟩
    · zify [bp] at n
      zify at h u v up lo dh hs ⊢
      nlinarith only [n,h,u,v,up,lo,dh,hs]
    · zify [bp] at n
      zify at h u v up cut fee dh hs ⊢
      nlinarith only [n,h,u,v,up,cut,fee,dh,hs]
  rw [Nat.mul_sub]
  rw [Nat.mul_add,Nat.mul_one] at z0 goal
  omega


#print axioms plainCost752
#print axioms local752
#print axioms broad752
end RectangularH3.Upper.Ridge
