import Incidence1012
namespace U2Bounds
set_option Elab.async false
set_option maxHeartbeats 3000000
variable {a b d e m s t u n k j w r f h p : Nat}

def Local1013 (b d m s p w k r : Nat) : Prop :=
  d=(p+1)*s+w ∧ s=k*w+r ∧ 1≤w ∧ 1≤r ∧ (w=1 → k=0) ∧
  k+(w+r-1)≤m ∧ (k+1)*((p+1)*m+1)+m≤b

theorem width1013 (dp:d=(p+1)*s+w) (bat:2*(m*d+s)≤3*b)
    (lo:2≤s) (wk:(w=1 ∧ k=0) ∨ (2≤w ∧ 1≤k ∧ k*w<s)) :
    (k+1)*((p+1)*m+1)+m≤b := by
  have count:3*((k+1)*(p+1)+1)≤2*d ∧ 3*(k+1)≤2*s:=by
    rcases wk with ⟨rfl,rfl⟩|⟨hw,hk,h⟩
    · have q:=Nat.mul_le_mul_left (p+1) lo
      rw [Nat.zero_add,Nat.one_mul]
      omega
    have q:=Nat.mul_le_mul_left k hw
    have j:=Nat.mul_le_mul_right (p+1) (show 3*(k+1)≤2*s by omega)
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm s] at j
    omega
  have z:=Nat.mul_le_mul_right m count.1
  rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul,Nat.mul_assoc,Nat.mul_assoc 2 d,Nat.mul_comm d] at z
  rw [Nat.mul_add (k+1),Nat.mul_one]
  omega

theorem split1013 (sm:s<m) (lo:2≤s) (sd:s<d) (bat:2*(m*d+s)≤3*b)
    (cop:¬s∣d) : ∃ p w k r, Local1013 b d m s p w k r := by
  let p:=(d-s-1)/s
  let w:=(d-s-1)%s+1
  have ww:=Nat.mod_lt (d-s-1) (show 0<s by omega)
  have ew:=Nat.div_add_mod (d-s-1) s
  rw [Nat.mul_comm] at ew
  have dp:d=(p+1)*s+w:=by unfold p w;rw [Nat.add_mul,Nat.one_mul];omega
  have wp:1≤w:=by unfold w;omega
  have ws:w<s:=by
    apply Classical.byContradiction
    intro bad
    apply cop
    have eq:w=s:=by unfold w at *;omega
    refine ⟨p+1+1,?_⟩
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm s]
    omega
  by_cases wh:w=1
  · refine ⟨p,w,0,s,dp,by simp,wp,by omega,by simp,by omega,?_⟩
    exact width1013 dp bat lo (.inl ⟨wh,rfl⟩)
  let k:=(s-1)/w
  let r:=(s-1)%w+1
  have kp:1≤k:=(Nat.le_div_iff_mul_le wp).mpr (by omega)
  have eq:=Nat.div_add_mod (s-1) w
  rw [Nat.mul_comm] at eq
  have sk:s=k*w+r:=by unfold k r;omega
  have rp:1≤r:=by unfold r;omega
  have sub:=Nat.mul_le_mul_left (k-1) (show 1≤w by omega)
  rw [Nat.mul_one,Nat.sub_mul,Nat.one_mul] at sub
  have v:=Nat.mul_le_mul_right w kp
  rw [Nat.one_mul] at v
  exact ⟨p,w,k,r,dp,sk,wp,rp,by omega,by omega,
    width1013 dp bat lo (.inr ⟨by omega,kp,by omega⟩)⟩

theorem combined1013 (up:2≤u) (sm:s<m) (lo:2≤s) (data:Local1013 b d m s p w k r)
    (need:j*u<s+w-1) :
    ∃h:Nat,h≤w+r-1 ∧ (k+h)*d+j*(d+u)≤m*d+s ∧
      j*d+(k*w)+(w+r-1)≤j*(d+u)+k*w+h := by
  obtain ⟨dp,sk,wp,rp,one,fits,_⟩:=data
  have bound:=Nat.mul_le_mul_right s (show 1≤p+1 by omega)
  rw [Nat.one_mul] at bound
  by_cases pay:j*u≤w+r-1
  · refine ⟨w+r-1-j*u,by omega,toll1012 up (by omega) fits pay,?_⟩
    rw [Nat.mul_add]
    omega
  have tp:2≤w:=by
    by_cases wh:w=1
    · rw [one wh, Nat.zero_mul] at sk
      omega
    omega
  have cost:=private1012 (d:=s+w) (n:=w+r-1) up tp rfl sm sk rp (by omega)
    (by omega) need
  have low:k+j≤m:=by
    apply Classical.byContradiction
    intro bad
    have q:=Nat.mul_le_mul_right (s+w) (show m+1≤k+j by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_mul] at q
    rw [Nat.mul_add j (s+w)] at cost
    omega
  have margin:=Nat.mul_le_mul_right (d-(s+w)) low
  rw [Nat.add_mul, Nat.mul_sub, Nat.mul_sub, Nat.mul_sub] at margin
  have r1:=Nat.mul_le_mul_left k (show s+w≤d by omega)
  have r2:=Nat.mul_le_mul_left j (show s+w≤d by omega)
  have r3:=Nat.mul_le_mul_left m (show s+w≤d by omega)
  rw [Nat.mul_add j (s+w)] at cost
  refine ⟨0,by omega,?_,?_⟩
  · rw [Nat.add_zero,Nat.mul_add j d];omega
  rw [Nat.mul_add j d];omega

theorem two58 :
    Local1013 25482 58 440 25 1 8 3 1 ∧ Local1013 25492 58 440 35 0 23 1 12 := by
  unfold Local1013
  decide +kernel

#print axioms split1013
#print axioms combined1013
#print axioms two58
end U2Bounds
