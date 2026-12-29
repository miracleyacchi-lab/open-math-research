import Blocks1013
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 4000000
variable {b d m s p w k r R h : Nat}

/-- Complete numerical bill for the combined block in Incidence.ja.md. -/
def Filled1014 (R h m p w k r x y : Nat) : Prop :=
  0<y ∧ k*y<x ∧ x+(p*x+y)=h ∧
  x*(m+1)+(p*x+y)*m=R ∧ (x-k*y)*w≤y*r

theorem pay1014 (data:Local1013 b d m s p w k r)
    (bill:d*R≤(m*d+s)*h)
    (tight:((k*(p+1)+1)*m+k)*h<(k*(p+1)+1)*R) :
    ∃x y,Filled1014 R h m p w k r x y := by
  obtain ⟨dp,sk,wp,_,_,_,_⟩:=data
  let x:=R-h*m
  have le:h*m≤R:=by
    apply Classical.byContradiction
    intro bad
    have h0:=Nat.mul_le_mul_left (k*(p+1)+1) (show R≤h*m by omega)
    have h1:=Nat.mul_le_mul_right h (Nat.le_add_right ((k*(p+1)+1)*m) k)
    rw [Nat.mul_comm h m,←Nat.mul_assoc] at h0
    omega
  have rx:R=h*m+x:=(Nat.add_sub_of_le le).symm
  have by0:d*x≤s*h:=by
    rw [rx] at bill
    simp only [Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm] at bill ⊢
    omega
  have more:k*h<(k*(p+1)+1)*x:=by
    rw [rx] at tight
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at tight ⊢
    omega
  have pos:0<x:=by
    apply Classical.byContradiction
    intro bad
    rw [show x=0 by omega,Nat.mul_zero] at more
    omega
  have free:(p+1)*x<h:=by
    have z:=Nat.mul_pos wp pos
    have total:s*((p+1)*x)+w*x≤s*h:=by
      rw [dp,Nat.add_mul,Nat.mul_comm (p+1) s,Nat.mul_assoc] at by0
      exact by0
    apply Classical.byContradiction
    intro bad
    have v:=Nat.mul_le_mul_left s (show h≤(p+1)*x by omega)
    omega
  let y:=h-(p+1)*x
  have q:h=(p+1)*x+y:=(Nat.add_sub_of_le (Nat.le_of_lt free)).symm
  have extra:k*y<x:=by
    rw [q,Nat.mul_add k,Nat.add_mul (k*(p+1)) 1 x,Nat.one_mul,Nat.mul_assoc k] at more
    omega
  have cnt:x+(p*x+y)=h:=by rw [Nat.add_mul,Nat.one_mul] at q;omega
  refine ⟨x,y,show 0<y by unfold y;omega,extra,cnt,?_,?_⟩
  · have v:=congrArg (fun i=>i*m) cnt
    change (x+(p*x+y))*m=h*m at v
    rw [Nat.add_mul] at v
    rw [Nat.mul_add,Nat.mul_one]
    omega
  rw [dp,Nat.add_mul,Nat.mul_comm (p+1) s,Nat.mul_assoc,q,Nat.mul_add s] at by0
  have v:w*x≤s*y:=by omega
  rw [sk,Nat.add_mul, Nat.mul_comm k w,Nat.mul_assoc,Nat.mul_comm r y] at v
  rw [Nat.mul_comm _ w,Nat.mul_sub]
  omega

theorem alternative1014 (data:Local1013 b d m s p w k r)
    (bill:d*R≤(m*d+s)*h) :
    (∃q P:Nat,0<q ∧ P≤b ∧ d*P≤q*(m*d+s) ∧ q*R≤P*h) ∨
      (∃x y,Filled1014 R h m p w k r x y) := by
  by_cases cheap:(k*(p+1)+1)*R≤((k*(p+1)+1)*m+k)*h
  · left
    obtain ⟨dp,sk,_,_,_,_,width⟩:=data
    refine ⟨_,_,by omega,?_,?_,cheap⟩
    · simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm] at width ⊢
      omega
    have v:k*d≤(k*(p+1)+1)*s:=by
      rw [dp, Nat.mul_add k, Nat.add_mul (k*(p+1)) 1 s,Nat.one_mul,Nat.mul_assoc k]
      omega
    simp only [Nat.mul_add,Nat.mul_one,Nat.mul_comm,Nat.mul_left_comm] at v ⊢
    omega
  exact .inr (pay1014 data bill (by omega))

#print axioms pay1014
#print axioms alternative1014
end U2Bounds
