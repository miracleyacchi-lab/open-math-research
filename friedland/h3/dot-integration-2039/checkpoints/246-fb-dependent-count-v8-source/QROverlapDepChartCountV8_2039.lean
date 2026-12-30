import QROverlapDepChartCoreV7_2039
namespace FAHall2039
open Matrix MvPolynomial
open scoped BigOperators
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 5000000
/-- For any actual finite dimension shape covered by the original
    polynomial-image theorem, the same total bound follows. -/
theorem qrOverlapDepCardInEq2039 {E p g D k N B Q cap:ℕ}
    (d:QROverlapDims2039 E g B cap)
    (pg:g≤p) (pe:p≤E)
    (qcount:Fintype.card (Fin p→Fin E)=Q+1)
    (h:Fintype.card (QRCountOutput2039 E p D N B)≤
      Fintype.card (QROverlapDepParam2039 E p g D k N B Q cap d)):
    D+N*g+B*(2*g)≤p*(E-p)+k*g*(p-g)+cap := by
  classical
  change Fintype.card (((Fin N⊕Fin B)×Fin E) ⊕ (Fin D×(Fin p→Fin E))) ≤
    Fintype.card (((Fin (E-p)×Fin p) ⊕ (Fin k×Fin (p-g)×Fin g)) ⊕
      (((Fin N×Fin (E-g))⊕(Σ r:Fin B,Fin (E-(2*g-(d.val r).val)))) ⊕ (Fin D×Fin Q))) at h
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_sigma,Fintype.card_fin,qcount] at h
  have hfree : (∑r:Fin B,(E-(2*g-(d.val r).val)))+B*(2*g)=B*E+∑r:Fin B,(d.val r).val :=by
    have each (r:Fin B):E-(2*g-(d.val r).val)+2*g=E+(d.val r).val:=by
      have aa:2*g-(d.val r).val≤E:=d.property.1 r
      have bb:(d.val r).val≤2*g:=by have cc:=(d.val r).isLt;omega
      omega
    have hh:(∑r:Fin B,((E-(2*g-(d.val r).val))+2*g))=(∑r:Fin B,(E+(d.val r).val)):=
      Finset.sum_congr rfl (fun r _=>each r)
    simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
    exact hh
  have capSum:=d.property.2
  have nh:N*(E-g)+N*g=N*E:=by rw [←Nat.mul_add,Nat.sub_add_cancel (pg.trans pe)]
  have dh:D*Q+D=D*(Q+1):=by rw [Nat.mul_add,Nat.mul_one]
  have sum:(N+B)*E=N*E+B*E:=Nat.add_mul _ _ _
  have reorder:(E-p)*p=p*(E-p):=Nat.mul_comm _ _
  have reorder2:k*((p-g)*g)=k*g*(p-g):=by ring
  rw [sum,reorder,reorder2] at h
  omega

/-- The required global rank/count conclusion, conditional ONLY on an
    actual dense incidence covered by the explicit finite charts. -/
theorem qrOverlapDepCount2039 {E p g D k N B Q cap:ℕ}
    (own:Fin N→Fin k) (left right:Fin B→Fin k)
    (S:Set (QRCountOutput2039 E p D N B→ℂ))
    (covers:∀x∈S,∃shape:QROverlapDepShape2039 E p g k N B Q cap,
      ∃u:QROverlapDepParam2039 E p g D k N B Q cap shape.1→ℂ,
      x=fun t=>MvPolynomial.eval u (qrOverlapDepChart2039 own left right shape t))
    (dense:∀q:MvPolynomial (QRCountOutput2039 E p D N B) ℂ,q≠0→∃x∈S,MvPolynomial.eval x q≠0)
    (pg:g≤p) (pe:p≤E) (qcount:Fintype.card (Fin p→Fin E)=Q+1) :
    D+N*g+B*(2*g)≤p*(E-p)+k*g*(p-g)+cap := by
  classical
  let _ : Fintype (QROverlapDepShape2039 E p g k N B Q cap) := Fintype.ofFinite _
  obtain ⟨c,good⟩:=denseDependentPolynomialChartCount2039
    (fun c:QROverlapDepShape2039 E p g k N B Q cap=>QROverlapDepParam2039 E p g D k N B Q cap c.1)
    S (qrOverlapDepChart2039 own left right) covers dense
  exact qrOverlapDepCardInEq2039 c.1 pg pe qcount good

#print axioms qrOverlapDepCardInEq2039
#print axioms qrOverlapDepCount2039
end
end FAHall2039
