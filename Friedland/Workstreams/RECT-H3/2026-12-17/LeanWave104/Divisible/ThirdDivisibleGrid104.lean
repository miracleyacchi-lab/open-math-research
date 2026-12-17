import ThirdDivisibleRank104
import ThirdCyclicShiftPlan102
import EarlyCanonicalPurePhysical101

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Full G49B divisible branch for the third gap, on the original grid.
All owners are equal, so one cyclic shift of their actual labels suffices. -/
theorem third_gap_divisible_grid104 {a b : Nat} (ha : 4≤a) (hab : a≤b)
    (hdiv : a ∣ expected a b (a+b+1)) :
    GridSpan a b (a+b+1) (expected a b (a+b+1)) := by
  classical
  obtain ⟨m,hr,hb,hm⟩ := third_divisible_rank104 ha hab hdiv
  let r := expected a b (a+b+1)
  change r=a*m at hr
  let M : Fin a → Nat := fun _ => m
  let d : Fin a → Unit := fun _ => ()
  let w : Unit → Nat := fun _ => 1
  let Q := thirdShiftQuota102 (thirdRotate102 a) M d
  let plan := thirdCyclicShiftPlan102 ha M d w (fun _ => by change 2≤m; omega)
  have htotal : (∑ g,M g)=r := by simp [M,hr]
  let roster : (Σ g, Fin (M g)) ≃ Fin r :=
    (Fintype.equivFin _).trans <| finCongr <| by
      simpa only [Fintype.card_sigma,Fintype.card_fin] using htotal
  have hQ (g : Fin a) (j : Unit) : Q j g=m := by cases j; simp [Q,thirdShiftQuota102,d,M]
  have hW : a+b+1-(m+m)=a := by omega
  have hK : b-m=m-1 := by omega
  have he : 0<a := by omega
  have hk2 : 2≤m-1 := by omega
  apply grid_of_canonical_pure_physical_plan101 (by omega) M roster d Q w plan
  · intro g
    change m≤b
    omega
  · intro g
    change m+m<a+b+1
    omega
  · intro g
    change b≤m+m
    omega
  · intro i
    change b-m+1=m
    omega
  · intro g j
    change 3≤a+b+1-(m+m)
    rw [hW]
    omega
  · intro g
    change (∑ j : Unit, 2*((Q j g+(a+b+1-(m+m))-1)/(a+b+1-(m+m))))≤b-m
    simp only [hQ,hW,hK,Finset.univ_unique,Finset.sum_singleton]
    have hc : (m+a-1)/a≤1 := by
      apply Nat.lt_succ_iff.mp
      exact (Nat.div_lt_iff_lt_mul he).2 (by omega)
    omega
  · intro g
    change (((b-m)*(a+b+1-(m+m)) : Nat) : Int) -
      (((∑ i,M i)-m-m : Nat):Int) ≤ (∑ j : Unit, (1*Q j g : Nat))
    simp only [hW,hK,htotal,hQ,Finset.univ_unique,Finset.sum_singleton,one_mul,hr]
    have ha2 : 2*m≤a*m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤m),
      Nat.cast_sub (by omega : m≤a*m-m), Nat.cast_sub (by omega : m≤a*m),Nat.cast_mul]
    push_cast
    have hma : (m : Int)≤a := by omega
    nlinarith only [hma]

#print axioms third_gap_divisible_grid104
end RectangularH3.EarlyTransport46
