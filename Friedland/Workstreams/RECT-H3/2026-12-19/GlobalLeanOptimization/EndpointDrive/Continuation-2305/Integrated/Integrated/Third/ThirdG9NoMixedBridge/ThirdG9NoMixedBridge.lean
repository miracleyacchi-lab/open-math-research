import ThirdG9LiteralStarBudget

namespace RectangularH3.ThirdG9
/-- At c=L+3 a nondivisible odd-demand G9 roster always has EVEN
singleton count t. The original Step B mixed special/singleton bridge
and the two-singleton exception cannot occur in this subproblem. -/
theorem odd_demand_no_mixed_bridge {a b t L R n σ : ℕ}
    (ht : 6≤t) (hL : 4*t≤L) (hab : L+2=a+b)
    (hR : R+t*(L-t+1)=a*b) (hn : n+R=(L+3)*t)
    (hσ : σ<2*L+3) (hes : n*L+σ=(L+3)*(t*(t-1)))
    (hD : Odd ((t-1)*(L-t))) :
    n/(t-1)=t ∧ Even (n/(t-1)) ∧ Even (n%(t-1)) := by
  obtain ⟨hnlow,hnhigh⟩ := shortfall_bounds ht hL hσ hes
  obtain ⟨hnEven,htEven⟩ := odd_demand_even_shortfall
    (by omega : 1≤t) hab (by omega : t≤L) hR hn hD
  have hT : Even (t*(t-1)) := htEven.mul_right _
  have hlow : t*(t-1) ≤ n := by
    have h₁ := Nat.even_iff.mp hnEven
    have h₂ := Nat.even_iff.mp hT
    omega
  have hu : n/(t-1)=t := by
    apply Nat.div_eq_of_lt_le hlow
    rw [Nat.add_mul, Nat.one_mul]
    exact hnhigh
  refine ⟨hu,?_,?_⟩
  · rw [hu]
    exact htEven
  · have hrem := Nat.mod_add_div n (t-1)
    rw [hu, Nat.mul_comm (t-1) t] at hrem
    exact Nat.even_iff.mpr (by
      have h₁ := Nat.even_iff.mp hnEven
      have h₂ := Nat.even_iff.mp hT
      omega)

#print axioms odd_demand_no_mixed_bridge
end RectangularH3.ThirdG9
