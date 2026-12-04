import Std

namespace Erdos1052.SharedRecipient

/-- Every distinct monomial below D remains distinct on reduction mod D;
all its residues lie in the listed allowed sign classes. -/
theorem small_monomials {D : Nat} {monomials allowed : List Nat}
    (distinct : monomials.Nodup)
    (small : ∀ m ∈ monomials, m < D)
    (targets : ∀ m ∈ monomials, m % D ∈ allowed) :
    monomials.length ≤ allowed.length := by
  apply distinct.length_le_of_subset
  intro m hm
  have h := targets m hm
  simpa [Nat.mod_eq_of_lt (small m hm)] using h

/-- The box exceeds all admissible residues, so at least one monomial
reaches the modulus. The bound on its size works for every monomial. -/
theorem shared_modulus_bound {D height : Nat} {monomials allowed : List Nat}
    (distinct : monomials.Nodup)
    (targets : ∀ m ∈ monomials, m % D ∈ allowed)
    (crowd : allowed.length < monomials.length)
    (ceiling : ∀ m ∈ monomials, m ≤ height) : D ≤ height := by
  by_cases h : D ≤ height
  · exact h
  · exfalso
    have allSmall : ∀ m ∈ monomials, m < D := by
      intro m hm
      have := ceiling m hm
      omega
    have := small_monomials distinct allSmall targets
    omega

theorem product_cap {cap : Nat} (values : List Nat)
    (small : ∀ m ∈ values, m ≤ cap) : values.prod ≤ cap^values.length := by
  induction values with
  | nil => simp
  | cons a tail ih =>
    have hd := small a (by simp)
    have tl := ih (fun m hm => small m (by simp [hm]))
    simpa [Nat.pow_succ, Nat.mul_comm] using Nat.mul_le_mul hd tl

/-- An ownerless source in a hypothetical deficient Hall subset cannot
have a primitive product exceeding cap^(h−1). -/
theorem no_deficient_ownerless {cap h : Nat} (values : List Nat)
    (positive : 0<cap)
    (component : ∀ m ∈ values, m ≤ cap)
    (large : cap^(h-1) < values.prod) : h ≤ values.length := by
  by_cases hlt : h ≤ values.length
  · exact hlt
  · exfalso
    have sz : values.length ≤ h-1 := by omega
    have top := Nat.pow_le_pow_right positive sz
    have bot := product_cap values component
    omega

#print axioms shared_modulus_bound
#print axioms no_deficient_ownerless
end Erdos1052.SharedRecipient
