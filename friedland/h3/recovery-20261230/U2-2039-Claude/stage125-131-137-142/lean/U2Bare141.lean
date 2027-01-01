import U2Bare140
namespace RectangularH3.U2Jan.Num120
set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
variable {a b c r m s n g i j p q d h e l x W:Nat}
variable {T J:Nat} {D B G lo hi:Nat→Nat}
variable {H:Nat}

theorem Strip137.paper (s0:Strip137 a b c r m d H)
    (vol:c*e+a*(d+1)≤r*l) (sum:r+e=a*b) (ll:l+2=a+b):∃u,pass a b c r u=true:=by
  have pos:=s0.start
  have hi:=s0.last
  have big:=s0.size
  have b0:=s0.left
  have c0:=s0.right
  have h:=s0.gap
  have L:=s0.cut
  have st:r=a*m+r%a:=by rw [L,Nat.div_add_mod]
  have sm:r%a<a:=Nat.mod_lt _ (by omega)
  have range:a=5 ∨ a=6 ∨ a=7 ∨ a=8:=by omega
  have rates:a*b≤2*r ∧ 3*r≤a*(2*b) ∧ 2*r≤a*c:=by
    rcases range with rfl|rfl|rfl|rfl <;>omega
  exact s0.verify vol sum ll (by omega) rates.1 rates.2.1 rates.2.2

#print axioms Strip137.paper
end RectangularH3.U2Jan.Num120
