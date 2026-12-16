import Early33Prices

/-! Sufficient conditions in the orientation not admitting Strict.
The charge, mark budget and geometric grid are all carried at the
original critical label count, without a floor or ceiling approximation. -/
namespace RectangularH3.Middle33
open Wide29 Packet.Multi.Spare

theorem price_at_exact_division {A B c R k t : ℕ}
    (hc : c < R) (hk : 0 < k) (ht : B = t*k)
    (he : R + (A-2)*k = (A-1)*B)
    (hcost : ((A-2)*k+B)*c ≤ R*(A-2+B)) :
    price A c R (A-2) ≤ t := by
  let m := A-2
  change R + m*k = (A-1)*B at he
  change (m*k+B)*c ≤ R*(m+B) at hcost
  apply (price_le hc).mpr
  apply Nat.le_of_mul_le_mul_right _ hk
  rw [Nat.mul_assoc (R-c+(A-1)*(A-2)) t k,←ht]
  apply Nat.le_of_add_le_add_right (b:=B*c)
  change m*(c+m)*k + B*c ≤ (R-c+(A-1)*m)*B + B*c
  calc
    _ = (m*k+B)*c + m*(m*k) := by ring
    _ ≤ R*(m+B) + m*(m*k) := Nat.add_le_add_right hcost _
    _ = R*B + m*(R+m*k) := by ring
    _ = R*B + m*((A-1)*B) := by rw [he]
    _ = (R-c+c)*B + m*((A-1)*B) := by rw [Nat.sub_add_cancel hc.le]
    _ = _ := by ring

theorem tariff_exact_division {A B c R k : ℕ} (ha : 3 ≤ A) (hc : c < R)
    (hk : 0 < k) (hd : k ∣ B) (he : R + (A-2)*k = (A-1)*B)
    (hcost : ((A-2)*k+B)*c ≤ R*(A-2+B)) :
    Tariff A B c R := by
  obtain ⟨t,ht⟩ := hd
  rw [Nat.mul_comm k t] at ht
  have hh := price_at_exact_division hc hk ht he hcost
  have hh' : (A-1)*B-R = (A-2)*k := by omega
  refine ⟨ha,hc,by omega,?_⟩
  rw [hh',Nat.mul_div_cancel_left k (by omega : 0<A-2),Nat.mul_mod_right,zero_price A hc,Nat.add_zero]
  exact (Nat.mul_le_mul_right k hh).trans ht.ge

theorem swapped_divisible_gate {a b c k : ℕ} (H : Strict a b c)
    (hk : 0 < k) (hd : k ∣ a) (he : deficit a b c = a + (b-2)*k) :
    Tariff b a c (expected a b c) := by
  have ha := H.first
  have hb := H.ordered₁
  obtain ⟨hc,hr,hcost,_⟩ := ceiling_bounds H
  let R := expected a b c
  have hprod : R + (a + (b-2)*k) = a*b := by
    rw [←he]
    exact Nat.add_sub_of_le hr.le
  have howner : R + (b-2)*k = (b-1)*a := by
    have hBA : (b-1)*a+a = a*b := by
      rw [←Nat.succ_mul,show Nat.succ (b-1)=b by omega,Nat.mul_comm]
    omega
  apply tariff_exact_division (by omega) hc hk hd howner
  have hden : a+b+c-2 = (b-2+a)+c := by omega
  change a*b*c ≤ (a+b+c-2)*R at hcost
  rw [←hprod,hden,Nat.add_mul R _ c,Nat.add_mul (b-2+a) c R,Nat.mul_comm c R,
      Nat.mul_comm (b-2+a) R,Nat.add_comm a ((b-2)*k)] at hcost
  change ((b-2)*k+a)*c ≤ R*(b-2+a)
  omega

theorem swapped_divisible_grid {a b c k : ℕ} (H : Strict a b c)
    (hk : 0 < k) (hd : k ∣ a) (he : deficit a b c = a + (b-2)*k) :
    GridSpan a b c (expected a b c) :=
  Boundary.Matching.swap_first (tariff_grid (swapped_divisible_gate H hk hd he))

theorem all_even_swapped_second {a b c : ℕ} (H : Strict a b c) (ha : 2 ∣ a)
    (he : deficit a b c = a + (b-2)*2) :
    GridSpan a b c (expected a b c) :=
  swapped_divisible_grid H (by decide : 0 < 2) ha he

#print axioms swapped_divisible_gate
#print axioms swapped_divisible_grid
#print axioms all_even_swapped_second
end RectangularH3.Middle33
