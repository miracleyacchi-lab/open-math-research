import U2Bare138
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {H:Nat}
variable {Q:Nat→Nat}

theorem charge139 (hg:g<a) (ha:5≤a) (pq:∀i,i<a→Q i≤count a r i)
    (bill:∀i,i<a→bill134 a b c r i+Q i*shared a b r i≤
        offer134 a b r i+Q (prev a i)*shared a b r (prev a i)):
    let u:=move138 a r Q
    K a b r g*ell a c r g≤0+sumV (M a r u g) a+
      (u.P g*(shared a b r (u.i g)+1)+u.Q g*(shared a b r (u.j g)+1)):=by
  obtain ⟨hi,hj,_,_,_,_,_,hp,back⟩:=idx138 ha hg
  have cap:=pq _ hi
  have sum:=mass138 (u:=move138 a r Q) (r:=r) hg hp hi hj
  have pay:=bill _ hi
  unfold bill134 at pay
  rw [back] at pay
  unfold offer134 want134 at pay
  have refresh:count a r (first138 a g)*shared a b r (first138 a g)=
      (count a r (first138 a g)-Q (first138 a g))*shared a b r (first138 a g)+
        Q (first138 a g)*shared a b r (first138 a g):=by
    rw [←Nat.add_mul,Nat.sub_add_cancel cap]
  change r≤sumV (M a r (move138 a r Q) g) a+
    (count a r g+(count a r (prev a g)+
      ((count a r (first138 a g)-Q (first138 a g))+Q (prev a (first138 a g))))) at sum
  change K a b r g*ell a c r g≤0+sumV (M a r (move138 a r Q) g) a+
    ((count a r (first138 a g)-Q (first138 a g))*(shared a b r (first138 a g)+1)+
      Q (prev a (first138 a g))*(shared a b r (prev a (first138 a g))+1))
  rw [Nat.mul_add,Nat.mul_one,Nat.mul_add (Q (prev a (first138 a g))),Nat.mul_one]
  omega

theorem chargeLocal139 (sz:16*(d+5)≤m) (ht:8≤l)
    (cap:x≤m+1) (sp:m-2*(d+2)≤s) (small:p≤m+1-m/4) (k:Nat):
    x-p≤(s-(p-k))*l:=by
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ ht)
  omega

namespace Strip137
variable (s0:Strip137 a b c r m d H)
include s0
theorem rent (u:Plan) (g i:Nat) (sm:active u g i≤m+1-m/4):
    M a r u g i≤F a b r u g i*ell a c r g:=by
  have v:=s0.share i
  have j:=s0.share (prev a i)
  have lo:=s0.bounds i
  have h:=s0.height g
  have u1:=s0.gap
  have u2:=s0.big
  have sp:m-2*(d+2)≤spare a b r i:=by unfold spare;omega
  unfold M F
  split
  · exact Nat.zero_le _
  exact chargeLocal139 s0.size (by omega) lo.2 sp sm _

end Strip137
#print axioms charge139
#print axioms Strip137.rent
end RectangularH3.U2Jan.Num120
