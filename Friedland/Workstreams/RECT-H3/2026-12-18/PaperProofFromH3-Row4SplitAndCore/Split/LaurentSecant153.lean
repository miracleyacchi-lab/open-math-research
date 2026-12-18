import PacketDifference

/-! A normalized divided difference of two monomial slopes and two
monomial velocity vectors.  Support limits are computed before any
receiver projection, so this scalar normalization does not split the
genuine row into independently chosen receiver components. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {I : Type*}

def slopeLead (u v : ℕ) (A B : ℂ) (τ : ℂ) : ℂ :=
  τ^(v-min u v)*B-τ^(u-min u v)*A

def velocityLead (e f : ℕ) (X Y : I → ℂ) (τ : ℂ) : I → ℂ :=
  τ^(f-min e f) • Y-τ^(e-min e f) • X

def normalizedMonomial (s t u v e f : ℕ) (A B : ℂ) (X Y : I → ℂ) (τ : ℂ) : I → ℂ :=
  (τ^s/τ^t) • (τ^v*B-τ^u*A)⁻¹ • (τ^f • Y-τ^e • X)

/-- Unsigned anchors avoid any division by a zero formal valuation;
all actual normalizations are taken at nonzero parameters. -/
theorem monomial_identity (s t u v e f : ℕ) (A B : ℂ) (X Y : I → ℂ) (τ : ℂ)
    (hτ : τ ≠ 0) (hex : t+min u v≤s+min e f) :
    normalizedMonomial s t u v e f A B X Y τ =
      τ^(s+min e f-(t+min u v)) • (slopeLead u v A B τ)⁻¹ • velocityLead e f X Y τ := by
  let a := min u v
  let b := min e f
  have fact (n m : ℕ) (h : m≤n) : τ^n = τ^m*τ^(n-m) := by
    rw [← pow_add,Nat.add_sub_of_le h]
  have hden : τ^v*B-τ^u*A = τ^a*slopeLead u v A B τ := by
    unfold slopeLead
    rw [fact v a (min_le_right ..),fact u a (min_le_left ..),mul_sub]
    ring
  have hnum : τ^f • Y-τ^e • X = τ^b • velocityLead e f X Y τ := by
    unfold velocityLead
    rw [fact f b (min_le_right ..),fact e b (min_le_left ..),smul_sub,smul_smul,smul_smul]
  have hscalar : (τ^s/τ^t) * (τ^a)⁻¹ * τ^b = τ^(s+b-(t+a)) := by
    calc
      _ = τ^(s+b)*(τ^(t+a))⁻¹ := by
        rw [pow_add,pow_add,mul_inv_rev,div_eq_mul_inv]
        ring
      _ = _ := by
        rw [fact (s+b) (t+a) hex,mul_comm (τ^(t+a)),
          mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hτ),mul_one]
  unfold normalizedMonomial
  rw [hden,hnum,mul_inv_rev]
  simp only [smul_smul]
  congr 1
  linear_combination (slopeLead u v A B τ)⁻¹ * hscalar

/-- Strictly higher monomial valuations drop out.  At equal valuation
the exact retained vector is the leading numerator divided by the
leading slope difference; this is valid for arbitrary complex vectors. -/
theorem normalized_monomial_limit (s t u v e f : ℕ) (A B : ℂ) (X Y : I → ℂ)
    (hex : t+min u v≤s+min e f) (hden : slopeLead u v A B 0 ≠ 0) :
    Tendsto (normalizedMonomial s t u v e f A B X Y) (𝓝[≠] (0 : ℂ))
      (𝓝 ((0:ℂ)^(s+min e f-(t+min u v)) •
        (slopeLead u v A B 0)⁻¹ • velocityLead e f X Y 0)) := by
  have hd : Tendsto (slopeLead u v A B) (𝓝[≠] (0 : ℂ)) (𝓝 (slopeLead u v A B 0)) :=
    ((punctured_tendsto.pow _).mul tendsto_const_nhds).sub
      ((punctured_tendsto.pow _).mul tendsto_const_nhds)
  have hn : Tendsto (velocityLead e f X Y) (𝓝[≠] (0 : ℂ)) (𝓝 (velocityLead e f X Y 0)) :=
    ((punctured_tendsto.pow _).smul tendsto_const_nhds).sub
      ((punctured_tendsto.pow _).smul tendsto_const_nhds)
  exact ((punctured_tendsto.pow _).smul ((hd.inv₀ hden).smul hn)).congr'
    (punctured_ne_zero.mono fun τ hτ => (monomial_identity s t u v e f A B X Y τ hτ hex).symm)

#print axioms monomial_identity
#print axioms normalized_monomial_limit
end
end RectangularH3.SmallWide.Split153
