import EvenDivisorTwoConditions1302
namespace RectangularH3.EvenDivisor

/-- Coefficient equations of the genuine shift pencil [e₁,…,e_k]
minus T[e₀,…,e_{k-1}], acting on k coefficient columns. Both boundary
rows are included. This proves the nonzero witness for the all-slope
pencil condition of V24 §6.160. -/
theorem shift_pencil_coefficient_zero1405 (k : ℕ) (X : ℕ→ℕ→ℂ)
    (hExt : ∀ r j,k≤r → X r j=0)
    (h0 : ∀ j<k,X 0 (j+1)=0)
    (hs : ∀ r≤k, ∀ j<k, X (r+1) (j+1)=X r j) :
    ∀ r<k,∀ j≤k,X r j=0 := by
  have hUp (r j:ℕ) (hr:r<k) (hj:j≤k) (hjr:r<j):X r j=0 := by
    induction r generalizing j with
    | zero =>
      obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      exact h0 u (by omega)
    | succ r ih =>
      obtain ⟨u,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
      rw [hs r (by omega) u (by omega)]
      exact ih u (by omega) (by omega) (by omega)
  have hDown (n r j:ℕ) (hr:r≤k) (hj:j≤r) (hn:k-r≤n) : X r j=0 := by
    induction n generalizing r j with
    | zero => exact hExt r j (by omega)
    | succ n ih =>
      by_cases he:k≤r
      · exact hExt r j he
      · rw [←hs r (by omega) j (by omega)]
        exact ih (r+1) (j+1) (by omega) (by omega) (by omega)
  intro r hr j hj
  by_cases hh:r<j
  · exact hUp r j hr hj hh
  · exact hDown k r j (by omega) (by omega) (by omega)

#print axioms shift_pencil_coefficient_zero1405
end RectangularH3.EvenDivisor
