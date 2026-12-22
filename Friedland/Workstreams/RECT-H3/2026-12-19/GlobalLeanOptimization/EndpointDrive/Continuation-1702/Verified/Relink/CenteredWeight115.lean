import PacketAssembly

/-! A finite weighted version of the ordered limits in SPLIT_LADDER §2.
A slope height and a velocity height need not increase in the same order.
No evaluation, row or receiver gets its own deformation variable. -/
namespace RectangularH3.Centered
open Packet Filter Topology
noncomputable section
variable {I : Type*}

def price (p q u v : ℕ) := max p q + min u v

def signedLead (p q u v : ℕ) (E G : I → ℂ) : I → ℂ :=
  (if q < p then (1 : ℂ) else -1) •
    (if v < u then G else -E)

def paid (p q u v : ℕ) (E G : I → ℂ) (ρ : ℂ) : I → ℂ :=
  (slopeAt q ρ - slopeAt p ρ)⁻¹ • (ρ^v • G - ρ^u • E)

theorem height_limit {p q : ℕ} (h : p ≠ q) :
    Tendsto (fun ρ : ℂ => (slopeAt q ρ - slopeAt p ρ) * ρ^(max p q))
      (𝓝[≠] 0) (𝓝 (if q < p then 1 else -1)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_neg h.not_gt]
    have ht := (vanish_pow h).sub (tendsto_const_nhds (x := (1 : ℂ)))
    rw [zero_sub] at ht
    refine ht.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
    dsimp only
    rw [slopeAt,slopeAt,neg_sub_neg,max_eq_right h.le,sub_mul,
      inv_mul_cancel₀ (pow_ne_zero q hρ)]
    conv_rhs => lhs; rhs; rw [show ρ^q = ρ^p * ρ^(q-p) by rw [← pow_add,Nat.add_sub_of_le h.le]]
    rw [inv_mul_cancel_left₀ (pow_ne_zero p hρ)]
  · rw [if_pos h]
    have ht := (tendsto_const_nhds (x := (1 : ℂ))).sub (vanish_pow h)
    rw [sub_zero] at ht
    refine ht.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
    dsimp only
    rw [slopeAt,slopeAt,neg_sub_neg,max_eq_left h.le,sub_mul,
      inv_mul_cancel₀ (pow_ne_zero p hρ)]
    conv_rhs => rhs; rhs; rw [show ρ^p = ρ^q * ρ^(p-q) by rw [← pow_add,Nat.add_sub_of_le h.le]]
    rw [inv_mul_cancel_left₀ (pow_ne_zero q hρ)]

theorem velocity_limit {u v : ℕ} (h : u ≠ v) (E G : I → ℂ) :
    Tendsto (fun ρ : ℂ => (ρ^(min u v))⁻¹ • (ρ^v • G - ρ^u • E))
      (𝓝[≠] 0) (𝓝 (if v < u then G else -E)) := by
  rcases lt_or_gt_of_ne h with h | h
  · rw [if_neg h.not_gt]
    have ht := ((vanish_pow h).smul (tendsto_const_nhds (x := G))).sub
      (tendsto_const_nhds (x := E))
    rw [zero_smul,zero_sub] at ht
    refine ht.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
    dsimp only
    rw [min_eq_left h.le,show ρ^v = ρ^u * ρ^(v-u) by rw [← pow_add,Nat.add_sub_of_le h.le],
      mul_smul,← smul_sub, inv_smul_smul₀ (pow_ne_zero u hρ)]
  · rw [if_pos h]
    have ht := (tendsto_const_nhds (x := G)).sub
      ((vanish_pow h).smul (tendsto_const_nhds (x := E)))
    rw [zero_smul,sub_zero] at ht
    refine ht.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
    dsimp only
    rw [min_eq_right h.le,show ρ^u = ρ^v * ρ^(u-v) by rw [← pow_add,Nat.add_sub_of_le h.le],
      mul_smul,← smul_sub, inv_smul_smul₀ (pow_ne_zero v hρ)]

theorem paid_limit {p q u v : ℕ} (hp : p ≠ q) (hu : u ≠ v) (E G : I → ℂ) :
    Tendsto (fun ρ => (ρ^(price p q u v))⁻¹ • paid p q u v E G ρ)
      (𝓝[≠] (0 : ℂ)) (𝓝 (signedLead p q u v E G)) := by
  have ht := ((height_limit hp).inv₀ (by split <;> simp)).smul (velocity_limit hu E G)
  have hs : (if q < p then (1 : ℂ) else -1)⁻¹ = (if q < p then (1 : ℂ) else -1) := by
    split <;> simp
  rw [hs] at ht
  refine ht.congr' (Eventually.of_forall fun ρ => ?_)
  simp only [paid,price,pow_add,smul_smul,mul_inv_rev]
  congr 1
  ring

theorem paid_after {p q u v t : ℕ} (hp : p ≠ q) (hu : u ≠ v)
    (ht : t < price p q u v) (E G : I → ℂ) :
    Tendsto (fun ρ => (ρ^t)⁻¹ • paid p q u v E G ρ)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  have hh := (vanish_pow ht).smul (paid_limit hp hu E G)
  rw [zero_smul] at hh
  refine hh.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
  have he : ρ^(price p q u v) = ρ^t * ρ^(price p q u v-t) := by
    rw [← pow_add,Nat.add_sub_of_le ht.le]
  rw [smul_smul,he,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hρ),one_mul]

#print axioms paid_limit
#print axioms paid_after
end
end RectangularH3.Centered
