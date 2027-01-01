import U2G152
namespace RectangularH3.U2Jan.Binary
set_option Elab.async false
set_option maxRecDepth 65000
set_option maxHeartbeats 6000000
set_option exponentiation.threshold 32000000
variable {a b c r k n w m h t i j x y z q : Nat}
namespace Raw
variable {D:Raw}

def flat (o:D.OK) (f:Fin D.T→Fin D.n→F) (u:Fin D.W):F:=
  let v:Fin D.T × Fin D.d:=finProdFinEquiv.symm u
  f v.1 (sel o v.1 v.2)

theorem flat153 (o:D.OK) (f:Fin D.T→Fin D.n→F)
    (t:Fin D.T) (l:Fin D.d):flat o f (finProdFinEquiv (t,l))=f t (sel o t l):=by
  simp [flat]

theorem certified153 (o:D.OK) (f:Fin D.T→Fin D.n→F)
    (loc:∀t p,p<D.height→dot (f t) (D.A t.val) p=0)
    (common:∀(g:Fin D.k) (i:Fin D.n),∑t:Fin D.T,bit (D.gb g.val t.val)*f t i=0)
    (s:Fin D.T) (j:Fin D.n):f s j=0:=by
  have z (g:Fin D.k) (i:Fin D.n):
      dot (flat o f) D.whole (g.val*D.n+i.val)=0:=by
    unfold dot
    let E:Fin D.T × Fin D.d ≃ Fin D.W:=finProdFinEquiv
    rw [←Equiv.sum_comp E,
      Fintype.sum_prod_type,←common g i]
    refine Finset.sum_congr rfl (fun t _=>?_)
    conv =>rhs; rw [expand151 o t (f t) (loc t) i,Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _=>?_)
    dsimp only [E]
    erw [flat153 o f t l,prodval t l,whole152 o g i t l,mul_assoc]
  have z':∀u,u<D.k*D.n→dot (flat o f) D.whole u=0:=by
    intro u hu
    obtain ⟨⟨g,i⟩,h⟩:=(finProdFinEquiv (m:=D.k) (n:=D.n)).surjective ⟨u,hu⟩
    have h':=(congrArg Fin.val h)
    rw [prodval] at h'
    rw [←show g.val*D.n+i.val=u from h']
    exact z g i
  rw [expand151 o s (f s) (loc s) j]
  refine Finset.sum_eq_zero (fun l _=>?_)
  have v:=direct149 (flat o f) (Nat.mul_pos o.hk o.hn) z' o.gl (finProdFinEquiv (s,l))
  rw [flat153] at v
  rw [v,mul_zero]

#print axioms certified153
end Raw
end RectangularH3.U2Jan.Binary
