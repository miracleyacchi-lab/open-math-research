import EvenT5GenericShape0933
import EvenT5GenericRank0933
import T5ActiveBudgetCommon0933

namespace RectangularH3.Backwards107
open scoped Nat BigOperators
open EarlyTransport46

/-- The same a-variable owner roster feeds the exact old ActivePermutation
gate in every even-width fifth diagonal with a≥7,m≥3a². No externally
supplied allocation, geometry, or finite upper bound on either axis. -/
theorem even_t5_generic_active_of_rank0933 {a m : ℕ}
    (ha : 7≤a) (hm41 : 41≤m)
    (hr : expected a (2*m) (2*m+a+3)=a*m+a+(a+3)/4) :
    activePermutationHit0338 a (2*m) (2*m+a+3) := by
  let q:=(a+3)/4
  have hq : 1≤q := by dsimp [q]; omega
  have hq2 : 2*q+2≤a := by dsimp [q]; omega
  have hq4 : a≤4*q := by dsimp [q]; omega
  let u := EvenT5.U a q
  let ρ := EvenT5.perm a q (by omega)
  have hD : ∀ i,u i+u (finRotate a i)-0≤3 := by
    intro i
    have h := EvenT5.u_pair hq hq2 i
    dsimp [u]
    split_ifs at h <;> omega
  have hPrev : ∀ g,u g+u ((finRotate a).symm g)-0≤3 := by
    intro g
    have h := EvenT5.u_prev hq hq2 g
    dsimp [u]
    split_ifs at h <;> omega
  have hPay : ∀ g,5≤(u g+u ((finRotate a).symm g)-0)+
      (u (ρ.symm g)+u (finRotate a (ρ.symm g))-0) := by
    intro g
    simpa only [Nat.sub_zero] using EvenT5.pay hq hq2 hq4 g
  exact t5_active_of_roster0933 (p:=0) (K:=a+q) ha hm41 (by decide) u ρ
    (EvenT5.u_bounds a q) (EvenT5.u_sum (by omega)) (by omega)
    hD hPrev (EvenT5.legal hq hq2) hPay
    (by simpa only [Nat.add_zero, Nat.add_assoc] using hr)

theorem even_t5_generic_active_hit0933 {a m : ℕ}
    (ha : 7≤a) (hm : 3*(a*a)≤m) :
    activePermutationHit0338 a (2*m) (2*m+a+3) := by
  have h49 : 7*7≤a*a := Nat.mul_le_mul ha ha
  exact even_t5_generic_active_of_rank0933 ha (by omega) (expected_even_t5_generic0933 ha hm)

theorem even_t5_generic_grid0933 {a m : ℕ} (ha : 7≤a) (hm : 3*(a*a)≤m) :
    GridSpan a (2*m) (2*m+a+3) (expected a (2*m) (2*m+a+3)) :=
  grid_of_active_gate0338 (by omega) (even_t5_generic_active_hit0933 ha hm)

#print axioms even_t5_generic_active_of_rank0933
#print axioms even_t5_generic_active_hit0933
#print axioms even_t5_generic_grid0933
end RectangularH3.Backwards107
