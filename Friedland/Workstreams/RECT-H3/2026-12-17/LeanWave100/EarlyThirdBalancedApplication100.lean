import EarlyThirdGridFromQuotas100
import EarlyThirdGroupBalance100
import EarlyBalancedClassCounts100
import EarlyThirdPopulation100

namespace RectangularH3.EarlyTransport46
open scoped BigOperators

/-- Actual canonical cyclic owner roster, from the arithmetic rank window and
the pointwise paper parity bounds. No free margins, roster, or classification. -/
theorem third_grid_of_balanced_pointwise100 {a b c r m σ : ℕ}
    (ha : 25 ≤ a) (hm : 348 ≤ m) (hb : 2*m ≤ b)
    (lo : a*(7*b+9) ≤ 7*(2*r)) (hi : 2*(2*r) < a*(2*b+3))
    (hσ : (σ : ℤ) = (r : ℤ)*((a : ℤ)+b+c-2)-(a : ℤ)*b*c)
    (hM : ∀ g, m ≤ balancedOwner100 a r g ∧ balancedOwner100 a r g ≤ m+2)
    (he : ∀ g, 24 ≤ c-(balancedOwner100 a r g+balancedOwner100 a r ((finRotate a).symm g)))
    (hK : ∀ g, m-1 ≤ b-balancedOwner100 a r g)
    (hxlo : ∀ g, (m:ℤ) ≤ 4*thirdX100 b c r (balancedOwner100 a r) g)
    (hxhi : ∀ g, 2*((thirdX100 b c r (balancedOwner100 a r) g).toNat+
      balancedOwner100 a σ g) ≤ 5*m) :
    GridSpan a b c r := by
  classical
  let M := balancedOwner100 a r
  let D := thirdDegree100 a b r
  let d (i : Fin a) : Bool := decide (D i = 2)
  let n (j : Bool) := Fintype.card {i : Fin a // d i = j}
  let cls (j : Bool) : Fin (n j) ≃ {i : Fin a // d i = j} :=
    (Fintype.equivFin _).symm
  have ha0 : 0 < a := by omega
  have hD := third_degree_two_classes100 ha0 lo hi
  have hR : ∑ g,M g = r := balanced_owner_total100 ha0
  have hweights (i : Fin a) : thirdBoolWeight100 (d i) = D i := by
    rcases hD i with h | h
    · change D i = 1 at h
      simp [thirdBoolWeight100,d,h]
    · change D i = 2 at h
      simp [thirdBoolWeight100,d,h]
  have hna (j : Bool) : n j ≤ a := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun i : {i : Fin a // d i = j} => i.val) Subtype.val_injective)
  have hn1 : n false = thirdClassCount100 a b r 1 := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    change decide (D i=2) = false ↔ D i=1
    rcases hD i with h | h
    · simp [show D i=1 from h]
    · simp [show D i=2 from h]
  have hn2 : n true = thirdClassCount100 a b r 2 := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro i
    change decide (D i=2) = true ↔ D i=2
    simp
  have hns : n false+n true=a := by
    have hh := Fintype.card_congr (Equiv.sigmaFiberEquiv d)
    rw [Fintype.card_sigma,Fintype.sum_bool,Fintype.card_fin,add_comm] at hh
    exact hh
  obtain ⟨_,_,hnlo1,hnlo2⟩ := third_class_counts_exact100 ha0 lo hi
  rw [← hn1] at hnlo1
  rw [← hn2] at hnlo2
  have hm' (g : Fin a) : M g ≤ b := by
    have h := (hM g).2
    change M g≤m+2 at h
    omega
  have hfull (g : Fin a) : b ≤ M g+M (finRotate a g) := by
    have h := hD g
    change M g+M (finRotate a g)-b=1 ∨ M g+M (finRotate a g)-b=2 at h
    omega
  have hc (g : Fin a) : M g+M ((finRotate a).symm g) ≤ c := by
    have h := he g
    change 24 ≤ c-(M g+M ((finRotate a).symm g)) at h
    omega
  have hr (g : Fin a) : M g+M ((finRotate a).symm g) ≤ r := by
    rw [← hR]
    exact third_pair_le_total100 M g (cyclic_prev_ne98 (by omega) g)
  let Z (g : Fin a) := (thirdX100 b c r M g).toNat+balancedOwner100 a σ g
  have hsigma : ∑ g,balancedOwner100 a σ g = σ := balanced_owner_total100 ha0
  have hxpos (g : Fin a) : 0 ≤ thirdX100 b c r M g := by
    have h := hxlo g
    change (m:ℤ) ≤ 4*thirdX100 b c r M g at h
    omega
  have hsum := third_padded_group_balance100 M d n cls (balancedOwner100 a σ) hsigma hR
    hσ hm' hfull hc hr hxpos hweights
  have hN := (analytic_class_populations100 ha hns hnlo1 hnlo2
    (fun i => M (cls false i).val) (fun i => M (cls true i).val)
    (fun i => (hM _).1) (fun i => (hM _).1) (fun i => (hM _).2) (fun i => (hM _).2)).2.2.2.2.2.2
  exact grid_of_third_padded_quotas100 ha hm hb M hR d n cls hnlo1 hnlo2 hna hM hweights he hK Z
    hsum (by rw [show ∑ g,Z g = _ from hsum]; exact hN)
    (fun g => ⟨by
      have h := hxlo g
      change (m:ℤ)≤4*thirdX100 b c r M g at h
      have hcast := Int.toNat_of_nonneg (hxpos g)
      dsimp only [Z]
      omega, hxhi g⟩)
    (fun g => by change thirdX100 b c r M g ≤ (Z g : ℤ); dsimp [Z]; omega)

#print axioms third_grid_of_balanced_pointwise100
end RectangularH3.EarlyTransport46
