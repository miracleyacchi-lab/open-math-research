import FBV4LocalOriginalTemplateV5_2039
namespace RectangularH3.FBOriginalV24
def v4FinCastExact {n m:Nat} (h:n=m) : Fin n≃Fin m where
  toFun i:=⟨i.val,lt_of_lt_of_le i.isLt (le_of_eq h)⟩
  invFun i:=⟨i.val,lt_of_lt_of_le i.isLt (le_of_eq h.symm)⟩
  left_inv _i:=Fin.ext rfl
  right_inv _i:=Fin.ext rfl
def v4RecvEquiv (p:Fin 19):LD p≃LA p×LBdst p where
  toFun j:=(v4localRecvA p j,v4localRecvB p j)
  invFun t:=⟨t.1.val*(v4lt p).width+t.2.val,by
    have ha:t.1.val<v4la p:=t.1.isLt
    have hb:t.2.val<(v4lt p).width:=t.2.isLt
    change t.1.val*(v4lt p).width+t.2.val<v4la p*(v4lt p).width
    have h1:t.1.val*(v4lt p).width+t.2.val<(t.1.val+1)*(v4lt p).width:=by
      rw [Nat.add_mul,one_mul]
      exact Nat.add_lt_add_left hb _
    exact h1.trans_le (Nat.mul_le_mul_right ((v4lt p).width) ha)⟩
  left_inv j:=by
    apply Fin.ext
    change j.val/(v4lt p).width*(v4lt p).width+j.val%(v4lt p).width=j.val
    rw [Nat.mul_comm (j.val/(v4lt p).width) ((v4lt p).width)]
    exact Nat.div_add_mod j.val ((v4lt p).width)
  right_inv t:=by
    rcases t with ⟨i,b⟩
    have hb:b.val<(v4lt p).width:=b.isLt
    have hpos:0<(v4lt p).width:=(v4l_shape_gates p).2.2.1
    apply Prod.ext
    · apply Fin.ext
      change (i.val*(v4lt p).width+b.val)/(v4lt p).width=i.val
      rw [Nat.mul_comm i.val ((v4lt p).width),Nat.mul_add_div hpos,Nat.div_eq_of_lt hb,add_zero]
    · apply Fin.ext
      change (i.val*(v4lt p).width+b.val)%(v4lt p).width=b.val
      rw [Nat.mul_comm i.val ((v4lt p).width),Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
#print axioms v4FinCastExact
#print axioms v4RecvEquiv
end RectangularH3.FBOriginalV24
