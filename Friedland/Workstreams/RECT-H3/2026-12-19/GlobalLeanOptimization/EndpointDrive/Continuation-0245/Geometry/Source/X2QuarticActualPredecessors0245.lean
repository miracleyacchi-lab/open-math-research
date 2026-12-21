import X2QuarticScaledRow0245

namespace RectangularH3.X2

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- V24 §8.40 ordinary index: the two more distant physical
coefficients carry at least one extra ε (or are zero). -/
theorem quartet_plain_index_0245
    (τ lam tag ε : ℂ) (hτ : τ^3 = 1) (e : ℕ) (X next old2 old3 : V) :
    let s := (chainSlope0245 τ lam tag).eval ε
    (s^3-1) • (ε^e • next) + s^2 • (ε^(e+1) • X) +
      s • (ε^(e+2) • old2) + ε^(e+2) • old3 =
      (ε^(e+1)*τ^2) • normalizedChainRow0245 τ lam tag ε next X (ε • old2) (ε • old3) := by
  simpa only [smul_smul, pow_succ ε (e+1)] using
    (literal_chain_row_factor_0245 τ lam tag ε hτ e next X (ε • old2) (ε • old3))

/-- V24 §8.40 boundary index: coefficient before the newly inserted
link is the final value of the old interval, on the same mark. -/
theorem quartet_link_index_0245
    (τ lam tag ε : ℂ) (hτ : τ^3 = 1) (e : ℕ) (X next link old3 : V) :
    let s := (chainSlope0245 τ lam tag).eval ε
    (s^3-1) • (ε^e • next) + s^2 • (ε^(e+1) • link) +
      s • (ε^(e+1) • X) + ε^(e+2) • old3 =
      (ε^(e+1)*τ^2) • normalizedChainRow0245 τ lam tag ε next link X (ε • old3) := by
  simpa only [smul_smul, pow_succ ε (e+1)] using
    (literal_chain_row_factor_0245 τ lam tag ε hτ e next link X (ε • old3))

theorem quartet_plain_origin_0245
    (τ lam tag : ℂ) (hτ : τ^3 = 1) (hLam : lam ≠ 0) (X next old2 old3 : V) :
    normalizedChainRow0245 τ lam tag 0 next X ((0:ℂ) • old2) ((0:ℂ) • old3) =
      (-lam⁻¹ : ℂ) • next + X := by
  rw [normalized_chain_row_origin_0245 τ lam tag hτ hLam]
  simp

theorem quartet_link_origin_0245
    (τ lam tag : ℂ) (hτ : τ^3 = 1) (hLam : lam ≠ 0) (X next link old3 : V) :
    normalizedChainRow0245 τ lam tag 0 next link X ((0:ℂ) • old3) =
      (-lam⁻¹ : ℂ) • next + link + τ⁻¹ • X := by
  rw [normalized_chain_row_origin_0245 τ lam tag hτ hLam]
  simp

#print axioms quartet_plain_index_0245
#print axioms quartet_link_index_0245
#print axioms quartet_plain_origin_0245
#print axioms quartet_link_origin_0245
end RectangularH3.X2
