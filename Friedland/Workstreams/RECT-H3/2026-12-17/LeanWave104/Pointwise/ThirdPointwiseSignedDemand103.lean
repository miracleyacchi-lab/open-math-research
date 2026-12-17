import ThirdPointwiseNumericTransport103

namespace RectangularH3.ThirdGap.Pointwise
open scoped BigOperators

/-- The signed receiver deficit in the geometry terminal is exactly the
certificate's natural demand. No negative demand is silently truncated. -/
theorem signed_demand_eq103 {u : Cert} (checked : check u = true) (g : Fin u.a) :
    (u.b-owners u g)*(c u-(owners u g+owners u ((finRotate u.a).symm g))) = K u g.val*e u g.val := by
  have h := check_sound checked
  have ha : 2≤u.a := by have hh := h.1.1; omega
  simp only [owners,K,e,prev_val_eq103 ha]

theorem signed_demand_eq_actual103 {u : Cert} (checked : check u = true) (g : Fin u.a) :
    ((((u.b-owners u g)*(c u-(owners u g+owners u ((finRotate u.a).symm g)))) : Nat) : Int) -
      ((((∑ i,owners u i)-owners u g-owners u ((finRotate u.a).symm g)) : Nat) : Int)
      = (X u g.val : Int) := by
  have H := check_sound checked
  have A := numeric_transport_of_check103 checked
  have ha : 2≤u.a := by have hh := H.1.1; omega
  have hR := A.rankEnough
  have he := (exact_cyclic_row103 H g).2.2.2.1
  have h₁ : owners u g ≤ R u := by omega
  have h₂ : owners u ((finRotate u.a).symm g) ≤ R u-owners u g := by omega
  have hX := (checked_row H g.isLt).2.2.2.2.2
  have hP := signed_demand_eq103 checked g
  rw [hP,A.ownerTotal,Nat.cast_sub h₂,Nat.cast_sub h₁]
  unfold X
  rw [Nat.cast_sub hX]
  simp only [Xplus,Nat.cast_add,Nat.cast_mul,owners,prev_val_eq103 ha]
  ring

#print axioms signed_demand_eq_actual103
end RectangularH3.ThirdGap.Pointwise
