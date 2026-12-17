import EarlyPureNumericGrid102

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Exact global third-gap derivative balance in signed arithmetic.
In particular the integer surplus is distributed once, not once per class. -/
theorem third_signed_budget_identity100 {a : ℕ} (b c r : ℤ) (M : Fin a → ℤ)
    (rot : Equiv.Perm (Fin a)) (hR : ∑ g, M g = r) :
    (∑ g, ((b-M g)*(c-(M g+M (rot.symm g)))-(r-M g-M (rot.symm g))))+
      (r*((a:ℤ)+b+c-2)-(a:ℤ)*b*c) =
      ∑ g, (M g+M (rot g)-b)*M g := by
  have hprev : (∑ g, M (rot.symm g)) = r := (rot.symm.sum_comp M).trans hR
  have hpair : (∑ g, M g*M (rot.symm g)) = ∑ g, M g*M (rot g) := by
    calc
      (∑ g, M g*M (rot.symm g)) = ∑ g, M (rot g)*M (rot.symm (rot g)) :=
        (Equiv.sum_comp rot (fun g => M g*M (rot.symm g))).symm
      _ = ∑ g, M g*M (rot g) := by simp [mul_comm]
  simp_rw [show ∀ (u v : ℤ), (b-u)*(c-(u+v))-(r-u-v) =
      (b*c-r) + (1-b-c)*u + (1-b)*v + u*u + u*v by intro u v; ring,
    show ∀ (u v : ℤ), (u+v-b)*u = u*u+u*v-b*u by intro u v; ring,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    hR, hprev, hpair]
  ring_nf
  rw [Finset.sum_add_distrib]
  ring

#print axioms third_signed_budget_identity100
end RectangularH3.EarlyTransport46
