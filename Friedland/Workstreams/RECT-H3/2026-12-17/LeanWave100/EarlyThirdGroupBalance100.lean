import EarlyThirdAnalyticBalance100

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Sum on original owners, then regroup by exact degree labels, preserving
all multiplicities. -/
theorem third_group_balance100 {a : ℕ} (M : Fin a → ℕ)
    (d : Fin a → Bool) (n : Bool → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j}) :
    (∑ i, (if d i then 2 else 1)*M i) =
      (∑ i,M (cls false i).val)+2*(∑ i,M (cls true i).val) := by
  let f : Fin a → ℕ := fun i => (if d i then 2 else 1)*M i
  have h := Equiv.sum_comp (Equiv.sigmaFiberEquiv d) f
  change (∑ u : Σ j, {i : Fin a // d i = j}, f u.2.val) = ∑ i,f i at h
  rw [← h, Fintype.sum_sigma]
  have hg (j : Bool) : (∑ i : {i : Fin a // d i = j}, f i.val) =
      (if j then 2 else 1)*(∑ i, M (cls j i).val) := by
    rw [← Equiv.sum_comp (cls j)]
    have hh (i : Fin (n j)) : d ((cls j i).val) = j := (cls j i).property
    simp only [f,hh, Finset.mul_sum]
  simp_rw [hg]
  simp [Nat.add_comm]

/-- Get the exact padded quota sum from the signed physical identity:
no arbitrary arithmetic capacity enters besides the single balanced surplus. -/
theorem third_padded_group_balance100 {a b c r σ : ℕ} (M : Fin a → ℕ)
    (d : Fin a → Bool) (n : Bool → ℕ)
    (cls : ∀ j, Fin (n j) ≃ {i : Fin a // d i = j})
    (D : Fin a → ℕ) (hD : (∑ g : Fin a, D g) = σ)
    (hR : ∑ g,M g = r)
    (hσ : (σ : ℤ) = (r : ℤ)*((a : ℤ)+b+c-2)-(a : ℤ)*b*c)
    (hm : ∀ g, M g ≤ b)
    (hfull : ∀ g, b ≤ M g+M (finRotate a g))
    (hc : ∀ g, M g+M ((finRotate a).symm g) ≤ c)
    (hr : ∀ g, M g+M ((finRotate a).symm g) ≤ r)
    (hX : ∀ g, 0 ≤ thirdX100 b c r M g)
    (hweight : ∀ i, (if d i then 2 else 1) = M i+M (finRotate a i)-b) :
    (∑ g : Fin a, ((thirdX100 b c r M g).toNat + D g)) =
      (∑ i,M (cls false i).val)+2*(∑ i,M (cls true i).val) := by
  have hh := third_actual_budget_identity100 M hR hσ hm hfull hc hr
  simp_rw [← hweight] at hh
  rw [third_group_balance100 M d n cls] at hh
  have hcast : (↑(∑ g : Fin a, ((thirdX100 b c r M g).toNat + D g)) : ℤ) =
      (∑ g,thirdX100 b c r M g)+(σ : ℤ) := by
    rw [Finset.sum_add_distrib,Nat.cast_add,hD,Nat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl (fun g _ => Int.toNat_of_nonneg (hX g))
  exact Int.ofNat.inj (hcast.trans hh)

#print axioms third_group_balance100
#print axioms third_padded_group_balance100
end RectangularH3.EarlyTransport46
