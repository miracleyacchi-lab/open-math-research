import TailRows153

/-! At fixed ρ a core-to-core pair retains the checked plain secant.
A tail term has strictly higher τ valuation at every core evaluation.
Use the already checked slopeAt(ℓ,ρ) and ρ^ℓ core path in place of the
equivalent shifted powers in the paper. Tail limits accept arbitrary
core coefficients at fixed ρ and therefore do not change. -/
namespace RectangularH3.SmallWide.Split153
open RectangularH3.Packet Filter Topology
noncomputable section

variable {I : Type*}

/-- The τ-normalized inner expression is exactly the existing plain
divided difference at every nonzero τ. -/
theorem inner_core_to_core (s t v j : ℕ) (X Y : I → ℂ) (ρ : ℂ) :
    Tendsto (normalizedMonomial s t s s t t (slopeAt v ρ) (slopeAt j ρ) (ρ^v • X) (ρ^j • Y))
      (𝓝[≠] (0 : ℂ)) (𝓝 (divided v j X Y ρ)) := by
  refine tendsto_const_nhds.congr' (punctured_ne_zero.mono fun τ hτ => ?_)
  have hex : t+min s s≤s+min t t := by rw [min_self,min_self]; omega
  rw [monomial_identity _ _ _ _ _ _ _ _ _ _ _ hτ hex]
  simp [slopeLead,velocityLead,divided,show s+t-(t+s)=0 by omega]

/-- When the evaluation belongs to the core all tail terms are higher
τ order, since P*n+n>q+1 for every positive tail number n. -/
theorem inner_core_to_tail (P q n : ℕ) (hP : q<P) (hn0 : 0<n) (hn : n≤q)
    (A : ℂ) (X Y : I → ℂ) :
    Tendsto (normalizedMonomial (P*q) (q+1) (P*q) (tailExp P q n) (q+1) n A 1 X Y)
      (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
  let u := P*q
  let v := tailExp P q n
  have hv : v<u := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hs : min u v=v := min_eq_right hv.le
  have he : min (q+1) n=n := min_eq_right (by omega)
  have hsplit : v+P*n=u := by
    change P*(q-n)+P*n=P*q
    rw [← Nat.mul_add,Nat.sub_add_cancel hn]
  have hprod : P≤P*n := by
    simpa using Nat.mul_le_mul_left P (show 1≤n by omega)
  have hgt : q+1+v<u+n := by omega
  have hex : q+1+min u v≤u+min (q+1) n := by rw [hs,he]; exact hgt.le
  have hd : slopeLead u v A 1 0 ≠ 0 := by
    simp [slopeLead,hs,zero_pow (Nat.sub_ne_zero_of_lt hv)]
  have hl := normalized_monomial_limit u (q+1) u v (q+1) n A 1 X Y hex hd
  have hpow : (0:ℂ)^(u+min (q+1) n-(q+1+min u v)) = 0 := by
    rw [he,hs]
    exact zero_pow (by omega)
  simpa only [hpow,zero_smul] using hl

/-- At a fixed outer parameter the final input labels are separable
for sufficiently small nonzero τ whenever they come from different
power ranges. -/
theorem core_tail_gap (P q n : ℕ) (hP : 0<P) (hn0 : 0<n) (hn : n≤q) (A : ℂ) :
    ∀ᶠ τ in 𝓝[≠] (0 : ℂ), τ^(tailExp P q n)*1 ≠ τ^(P*q)*A := by
  have hv : tailExp P q n<P*q := Nat.mul_lt_mul_of_pos_left (by omega) hP
  apply eventual_slope_gap
  simp [slopeLead,min_eq_right hv.le,zero_pow (Nat.sub_ne_zero_of_lt hv)]

#print axioms inner_core_to_core
#print axioms inner_core_to_tail
#print axioms core_tail_gap
end
end RectangularH3.SmallWide.Split153
