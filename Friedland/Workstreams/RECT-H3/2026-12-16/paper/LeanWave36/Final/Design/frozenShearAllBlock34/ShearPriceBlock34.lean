import ShearMaximum34

/-! An independent two-size packet, regardless of the multiplicities,
has a constituent type at no more than the available owner density. -/
namespace RectangularH3.PencilBudget31

theorem mixed_available {N L c r d e p q u v W : Nat}
    (d₀ : 0<d) (dW : d≤W) (e₀ : 0<e) (eW : e≤W)
    (A : d*N≤d*r+p*L) (B : e*N≤e*r+q*L)
    (hc : 0<c) (h : c=d*u+e*v) (m : u*p+v*q≤r) :
    ∃ P, Quotas N L c r P ∧ ∀ x ∈ P, 0<x.1 ∧ x.1≤W := by
  apply (quota_max_iff hc).mpr
  by_cases h₁ : c*p≤d*r
  · exact ⟨d,p,d₀,dW,A,h₁⟩
  by_cases h₂ : c*q≤e*r
  · exact ⟨e,q,e₀,eW,B,h₂⟩
  have bound : c*(u*p+v*q)≤c*r := Nat.mul_le_mul_left c m
  have a : c*(u*p+v*q)=u*(c*p)+v*(c*q) := by
    rw [Nat.mul_add,Nat.mul_left_comm c u p,Nat.mul_left_comm c v q]
  have b : c*r=u*(d*r)+v*(e*r) := by
    rw [h,Nat.add_mul,Nat.mul_comm d u,Nat.mul_comm e v,Nat.mul_assoc,Nat.mul_assoc v]
  rw [a,b] at bound
  have m₁ : u*(d*r)+u≤u*(c*p) := by
    have := Nat.mul_le_mul_left u (show d*r+1≤c*p by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    exact this
  have m₂ : v*(e*r)+v≤v*(c*q) := by
    have := Nat.mul_le_mul_left v (show e*r+1≤c*q by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    exact this
  have hU : u=0 := by omega
  have hV : v=0 := by omega
  rw [hU,hV,Nat.mul_zero,Nat.mul_zero] at h
  omega

#print axioms mixed_available
end RectangularH3.PencilBudget31
