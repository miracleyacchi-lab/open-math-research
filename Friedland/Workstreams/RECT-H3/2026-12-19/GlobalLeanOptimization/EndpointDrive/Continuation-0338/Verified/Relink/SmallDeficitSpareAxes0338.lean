import SmallDeficitSpareSlack0258
import OfficialAfterAllPencilSpare0243

namespace RectangularH3.Backwards107

/-- The two accepted owner axes, tested with the same literal ceiling slack. -/
theorem spare_axes_slack_iff0338 {a b c : ℕ} (hs : Strict a b c) :
    (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
      Packet.Multi.Spare.Slice b a c (expected a b c)) ↔
    ((expected a b c%a)*L b c≤expected a b c*(L a b+c)-a*b*c ∨
      (expected a b c%b)*L a c≤expected a b c*(L a b+c)-a*b*c) := by
  have ha : 0<a := by have := hs.first; omega
  have hb : 0<b := by have := hs.first; have := hs.ordered₁; omega
  have hD₀ : a+b+c-2=L a b+c := by unfold L; have := hs.first; omega
  have hD₁ : a+L b c=L a b+c := by unfold L; have := hs.first; have := hs.ordered₁; omega
  have hD₂ : b+L a c=L a b+c := by unfold L; have := hs.first; have := hs.ordered₁; omega
  obtain ⟨_,_,hceil,_⟩ := Packet.Multi.Spare.ceiling_bounds hs
  rw [hD₀,Nat.mul_comm (L a b+c)] at hceil
  rw [spare_owner_slack_iff0258 ha (by rwa [hD₁] : a*b*c≤expected a b c*(a+L b c)),
    spare_owner_slack_iff0258 hb
      (by rwa [hD₂,Nat.mul_comm b a] : b*a*c≤expected a b c*(b+L a c)),
    hD₁,hD₂,Nat.mul_comm b a]

theorem spare_top_axes_iff0338 {a b c : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c)) (hUnsat : deficit a b c≠L a b) :
    (Packet.Multi.Spare.Slice a b c (expected a b c) ∨
      Packet.Multi.Spare.Slice b a c (expected a b c)) ↔
    ((expected a b c%a)*L b c≤(expected a b c*L a b)%deficit a b c ∨
      (expected a b c%b)*L a c≤(expected a b c*L a b)%deficit a b c) := by
  rw [spare_axes_slack_iff0338 hs,rank_top_spare_slack0258 hs htop hUnsat]

theorem grid_from_rank_top_spare_residue0338 {a b c : ℕ} (hs : Strict a b c)
    (htop : c=smallRankHigh0225 a b (expected a b c)) (hUnsat : deficit a b c≠L a b)
    (h : (expected a b c%a)*L b c≤(expected a b c*L a b)%deficit a b c ∨
        (expected a b c%b)*L a c≤(expected a b c*L a b)%deficit a b c) :
    GridSpan a b c (expected a b c) :=
  allPencilSpareHit_valid_0243 hs (.inr ((spare_top_axes_iff0338 hs htop hUnsat).mpr h))

theorem spare_hit_zero_rank_mod0338 {a b c : ℕ} (hs : Strict a b c)
    (h : expected a b c%a=0 ∨ expected a b c%b=0) :
    allPencilSpareHit0243 a b c := by
  apply Or.inr
  apply (spare_axes_slack_iff0338 hs).mpr
  rcases h with h | h
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

theorem spare_hit_deficit_divisor0338 {a b c : ℕ} (hs : Strict a b c)
    (h : deficit a b c%a=0 ∨ deficit a b c%b=0) :
    allPencilSpareHit0243 a b c := by
  have hr := (strict_rank_range0143 hs).2
  have hER : deficit a b c+expected a b c=a*b := by unfold deficit; omega
  have hm (k : ℕ) (hk : (a*b)%k=0) (hE : deficit a b c%k=0) :
      expected a b c%k=0 := by
    have he := congrArg (·%k) hER
    rw [Nat.add_mod,hE,zero_add,Nat.mod_mod,hk] at he
    exact he
  apply spare_hit_zero_rank_mod0338 hs
  rcases h with h | h
  · exact Or.inl (hm a (by simp) h)
  · exact Or.inr (hm b (by simp) h)

theorem grid_deficit_axis_divisor0338 {a b c : ℕ} (hs : Strict a b c)
    (h : deficit a b c%a=0 ∨ deficit a b c%b=0) : GridSpan a b c (expected a b c) :=
  allPencilSpareHit_valid_0243 hs (spare_hit_deficit_divisor0338 hs h)

#print axioms spare_axes_slack_iff0338
#print axioms spare_top_axes_iff0338
#print axioms grid_from_rank_top_spare_residue0338
#print axioms spare_hit_zero_rank_mod0338
#print axioms spare_hit_deficit_divisor0338
#print axioms grid_deficit_axis_divisor0338
end RectangularH3.Backwards107
