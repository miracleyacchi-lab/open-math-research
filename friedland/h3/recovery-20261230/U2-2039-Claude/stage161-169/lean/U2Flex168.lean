import U2Flex167
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem easy168 (hd:37≤d) (hs:3*H≤m):H*(d+1)+4*(3*m)+8<(m-H+1)*d:=by
  have t:=Nat.mul_le_mul_right (m-2*H+1) hd
  have u:(m-H+1)*d=(m-2*H+1)*d+H*d:=by rw [←Nat.add_mul,show m-2*H+1+H=m-H+1 by omega]
  rw [Nat.mul_add,Nat.mul_one,u,Nat.mul_comm (m-2*H+1) d]
  omega

theorem Flex.make (ha:5≤a) (cap:a≤8) (hd:37≤d) (hs:3*H≤m) (gap:d+6≤H)
    (lt:b+d=2*r/a) (rt:c=b+d+H) (ct:m=r/a):Flex a b c r m d H:=
  ⟨ha,cap,by omega,by omega,gap,lt,rt,ct,easy168 hd hs⟩

#print axioms Flex.make
end RectangularH3.U2Jan.Num120
