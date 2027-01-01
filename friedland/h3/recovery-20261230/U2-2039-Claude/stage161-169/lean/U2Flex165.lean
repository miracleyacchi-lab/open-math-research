import U2Flex164
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem price165 (gap:d+2≤l) (lo:2*d+4≤x) (high:p+(d+2)≤x)
    (le:i≤d+1) (le':j≤d+1):
    x-p≤(x-(i+j)-(p-i))*l:=by
  by_cases eq:i≤p
  · have e:x-(i+j)-(p-i)=x-p-j:=by omega
    rw [e]
    exact price162 (by omega) (by omega)
  have v:2≤x-(i+j):=by omega
  have t:=Nat.mul_le_mul_left (x-(i+j)) gap
  have z:=Nat.mul_le_mul_right (d+1) v
  rw [show d+2=d+1+1 by omega,Nat.mul_add,Nat.mul_one] at t
  rw [show p-i=0 by omega,Nat.sub_zero]
  omega

namespace Flex
variable (u:Flex a b c r m d H)
include u

theorem rent (w:Plan) (hg:g<a) (hi:i<a) (sm:active w g i≤m+1-H):
    M a r w g i≤F a b r w g i*ell a c r g:=by
  have lo:=u.bounds i
  have h:=u.height hg
  have p:=u.room
  have z:=u.gap
  have v:=u.share hi
  have v':=u.share (inside164 hi)
  unfold M F
  split
  · exact Nat.zero_le _
  unfold spare
  exact price165 (d:=d) (by omega) (by omega) (by omega) v.2 v'.2

#print axioms rent
end Flex
end RectangularH3.U2Jan.Num120
