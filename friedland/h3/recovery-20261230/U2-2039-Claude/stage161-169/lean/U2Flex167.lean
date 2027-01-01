import U2Flex166
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 9000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J X H U:Nat} {D B G lo hi:Nat→Nat}

theorem Flex.rates (s0:Flex a b c r m d H):
    3≤a ∧ 0<c ∧ a*b≤2*r ∧ 3*r≤a*(2*b) ∧ 2*r≤a*c:=by
  have pos:=s0.start
  have hi:=s0.last
  have big:=s0.room
  have b0:=s0.bands
  have c0:=s0.right
  have h:=s0.gap
  have low:=s0.pos
  have st:r=a*m+r%a:=by rw [s0.cut,Nat.div_add_mod]
  have sm:r%a<a:=Nat.mod_lt _ (by omega)
  have range:a=5 ∨ a=6 ∨ a=7 ∨ a=8:=by omega
  rcases range with rfl|rfl|rfl|rfl <;>omega

theorem Flex.paper (s0:Flex a b c r m d H)
    (vol:c*e+a*d≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):∃u,pass a b c r u=true:=by
  obtain ⟨_,hc,lb,ub,ac⟩:=s0.rates
  exact s0.verify vol sum ll hc lb ub ac

#print axioms Flex.paper
end RectangularH3.U2Jan.Num120
