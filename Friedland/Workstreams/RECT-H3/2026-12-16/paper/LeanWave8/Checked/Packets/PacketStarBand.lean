import PacketStarBandBounds
import PacketStarUniform

/-!
# All uniform lower-band dimensions, directly at the official grid rank

For e=c−2m≤m the polynomial star interpolation supplies the missing
rank. For e≥m the previously proved plain cyclic criterion applies.
The inequalities meet at equality; no finite lower atlas is required.
-/
namespace RectangularH3.Packet.Star

variable {a b c m : ℕ}

theorem uniform_strip (ha : 4≤a) (hab : a≤b) (hbc : b<c)
    (hlo : a+b-2 ≤ c) (hhi : c+3≤2*(a+b-2))
    (hr : expected a b c = a*m) : GridSpan a b c (expected a b c) := by
  obtain ⟨hw,hn,hu⟩ := uniform_sizes ha hab hbc rfl hr hlo hhi
  let k := b-m
  let e := c-m-m
  have hb : b=m+k := by unfold k; omega
  have hc : c=m+m+e := by unfold e; omega
  have hk : 0<k := by omega
  have hk' : k≤m := by omega
  have he : 0<e := by omega
  by_cases hem : e≤m
  · exact uniform_expected (by omega) hr hb hc hk hk' he hem
  have hroom := transfer_budget (by omega : 3≤a) hr hb hc hk' (exact_budget (by omega) hr hb rfl)
  have hcount : m+m+m ≤ expected a b c := by
    have := Nat.mul_le_mul_right m ha
    omega
  have hcap : (b-m)*(c-m-m) ≤ expected a b c-m-m + m*(m+m-b) := by
    rw [show m+m-b = m-k by omega,Nat.mul_comm m (m-k)]
    rw [Nat.add_mul,one_mul] at hroom
    change k*e ≤ _
    omega
  apply cyclic_primary (fun _ => m) (by omega) _ (by omega)
  · intro i
    exact ⟨hw,by omega,hw,by omega,by omega,hcap,hcount⟩
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using hr.symm

theorem lower_divisible (hs : Strict a b c) (hlo : L a b ≤ c) (hhi : c+3≤2*L a b)
    (hd : a ∣ expected a b c) : GridSpan a b c (expected a b c) := by
  obtain ⟨m,hm⟩ := hd
  exact uniform_strip hs.first hs.ordered₁ hs.ordered₂ hlo hhi hm

#print axioms lower_divisible
end RectangularH3.Packet.Star
