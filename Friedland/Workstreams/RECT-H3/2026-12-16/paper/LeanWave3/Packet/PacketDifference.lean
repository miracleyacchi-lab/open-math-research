import PacketSeparate

/-!
# Plain core divided differences

Use xₕ=ρʰ, slope −1/xₕ and velocity xₕ times the assigned color vector.
This absorbs the common signed power of ρ in SPLIT_LADDER §2 into the
row normalization. The leading term comes from the smaller label.
The identities hold for any complex vector of contributions, so the
same normalization acts on all receiver components at once.
-/
namespace RectangularH3.Packet

open Filter Topology

noncomputable section

variable {I : Type*}

def slopeAt (j : ℕ) (ρ : ℂ) := -(ρ^j)⁻¹

def normalized (v t : ℕ) (ρ : ℂ) : ℂ := (ρ^v * ρ^t)⁻¹

def divided (v j : ℕ) (E G : I → ℂ) (ρ : ℂ) : I → ℂ :=
  (slopeAt j ρ - slopeAt v ρ)⁻¹ • (ρ^j • G - ρ^v • E)

def secant (v j : ℕ) (E G : I → ℂ) (ρ : ℂ) : I → ℂ :=
  (ρ^j - ρ^v)⁻¹ • (ρ^j • G - ρ^v • E)

theorem norm_identity (v j : ℕ) (E G : I → ℂ) (ρ : ℂ) (h : ρ ≠ 0) :
    normalized v j ρ • divided v j E G ρ = secant v j E G ρ := by
  have h₁ := pow_ne_zero v h
  have h₂ := pow_ne_zero j h
  have hs : (slopeAt j ρ - slopeAt v ρ) * (ρ^v * ρ^j) = ρ^j - ρ^v := by
    rw [slopeAt,slopeAt,neg_sub_neg,sub_mul,← mul_assoc,inv_mul_cancel₀ h₁,one_mul,
      mul_comm (ρ^v),← mul_assoc,inv_mul_cancel₀ h₂,one_mul]
  rw [normalized,divided,smul_smul,← mul_inv_rev,hs]
  rfl

theorem secant_swap (v j : ℕ) (E G : I → ℂ) (ρ : ℂ) :
    secant v j E G ρ = secant j v G E ρ := by
  unfold secant
  rw [← neg_sub (ρ^v) (ρ^j),← neg_sub (ρ^v • E) (ρ^j • G),inv_neg,neg_smul,smul_neg,neg_neg]

theorem vanish_pow {a b : ℕ} (h : a < b) :
    Tendsto (fun ρ : ℂ => ρ^(b-a)) (𝓝[≠] 0) (𝓝 0) := by
  simpa only [zero_pow (Nat.sub_ne_zero_of_lt h)] using punctured_tendsto.pow (b-a)

theorem power_separated {a b : ℕ} (h : a < b) :
    ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ρ^a ≠ ρ^b := by
  refine (punctured_ne_zero.and ((vanish_pow h).eventually_ne zero_ne_one)).mono
    fun ρ hρ he => ?_
  apply hρ.2
  apply mul_left_cancel₀ (pow_ne_zero a hρ.1)
  rw [← pow_add,Nat.add_sub_of_le h.le,mul_one,he]

theorem slope_separated {a b : ℕ} (h : a ≠ b) :
    ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), slopeAt a ρ ≠ slopeAt b ρ := by
  have hp : ∀ᶠ ρ in 𝓝[≠] (0 : ℂ), ρ^a ≠ ρ^b := by
    rcases lt_or_gt_of_ne h with hab | hab
    · exact power_separated hab
    exact (power_separated hab).mono fun _ he => Ne.symm he
  exact hp.mono fun _ he h' => he (inv_injective (neg_injective h'))

theorem secant_left {v j : ℕ} (h : v < j) (E G : I → ℂ) :
    Tendsto (secant v j E G) (𝓝[≠] 0) (𝓝 E) := by
  have ht := (((vanish_pow h).sub (tendsto_const_nhds (x := (1 : ℂ)))).inv₀
    (by simp)).smul (((vanish_pow h).smul (tendsto_const_nhds (x := G))).sub
      (tendsto_const_nhds (x := E)))
  simp only [zero_sub,inv_neg,inv_one,zero_smul,neg_smul,one_smul,neg_neg] at ht
  refine ht.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
  have he : ρ^j = ρ^v * ρ^(j-v) := by rw [← pow_add,Nat.add_sub_of_le h.le]
  unfold secant
  rw [he,← mul_sub_one, mul_inv_rev,mul_smul,mul_smul,← smul_sub,
    inv_smul_smul₀ (pow_ne_zero v hρ)]

theorem norm_limit {v j : ℕ} (h : v ≠ j) (E G : I → ℂ) :
    Tendsto (fun ρ => normalized v j ρ • divided v j E G ρ) (𝓝[≠] 0)
      (𝓝 (if v < j then E else G)) := by
  have hsec : Tendsto (secant v j E G) (𝓝[≠] 0) (𝓝 (if v < j then E else G)) := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [if_pos h]
      exact secant_left h E G
    rw [if_neg h.not_gt]
    exact (secant_left h G E).congr' (Eventually.of_forall fun ρ => secant_swap j v G E ρ)
  exact hsec.congr' (punctured_ne_zero.mono fun ρ hρ => (norm_identity v j E G ρ hρ).symm)

theorem later_zero {v j t : ℕ} (ht : t < j) (hv : v ≠ j) (E G : I → ℂ) :
    Tendsto (fun ρ => normalized v t ρ • divided v j E G ρ) (𝓝[≠] 0)
      (𝓝 (0 : I → ℂ)) := by
  have hh := (vanish_pow ht).smul (norm_limit hv E G)
  rw [zero_smul] at hh
  refine hh.congr' (punctured_ne_zero.mono fun ρ hρ => ?_)
  have he : ρ^j = ρ^t * ρ^(j-t) := by rw [← pow_add,Nat.add_sub_of_le ht.le]
  rw [smul_smul,normalized,he,← mul_assoc,mul_inv_rev,
    ← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hρ),one_mul]
  rfl

end

#print axioms norm_identity
#print axioms norm_limit
#print axioms later_zero

end RectangularH3.Packet
