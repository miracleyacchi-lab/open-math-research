import Mathlib

/-! UNCOMPILED helpers for THEOREM.md. Not an official proof of
Friedland's conjecture. The algebraic-geometric/minor lifting and full
receiver-wise construction still require formalization. -/
namespace FriedlandOpenRouting
open scoped BigOperators

/-- The extra mask evaluation is forced by the actual adjustment constraints.
Here the additivity hypothesis models a bilinear form in its first argument. -/
theorem mask_forces {A B K : Type*} [Add A] [AddMonoid K]
    (H G : A → B → K) (x_i x_j : A) (y : B)
    (hadd : G (x_i + x_j) y = G x_i y + G x_j y)
    (hmask : G (x_i + x_j) y = 0)
    (hlater : G x_j y = 0) (hmatch : H x_i y = G x_i y) :
    H x_i y = 0 := by
  rw [hadd, hlater, add_zero] at hmask
  exact hmatch.trans hmask

/-- The suffix adjustment is equivalent to membership in a sum of subspaces. -/
theorem suffix_adjustment {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (N W : Submodule K V) (H : V) :
    H ∈ N ⊔ W ↔ ∃ G : V, G ∈ W ∧ H - G ∈ N := by
  constructor
  · intro h
    obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp h
    refine ⟨v, hv, ?_⟩
    rw [← heq, add_sub_cancel_right]
    exact hu
  · rintro ⟨G, hG, hsub⟩
    exact Submodule.mem_sup.mpr ⟨H-G, hsub, G, hG, sub_add_cancel H G⟩

/-- The polynomial minors can be chosen independently; their product is nonzero
in a domain. Existence of a common complex evaluation is a separate step. -/
theorem finite_nonzero_product {ι R : Type*} [CommRing R] [IsDomain R]
    (S : Finset ι) (f : ι → R) (h : ∀ i ∈ S, f i ≠ 0) :
    (∏ i ∈ S, f i) ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      exact mul_ne_zero (h i (Finset.mem_insert_self i S))
        (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Exact deficit before truncation. -/
def raw (a b r t : ℤ) : ℤ := (a-t)*(b-t)-(r-t)

theorem raw_expand (a b r t : ℤ) :
    raw a b r t = a*b-r-(a+b-2)*t+t*(t-1) := by
  unfold raw
  ring

/-- The suffix capacity identity, using the truncated deficit and surplus. -/
theorem suffix_capacity (a b r t δ₁ δ₀ e₁ e₀ : ℤ)
    (h₁ : δ₁ = raw a b r t + e₁)
    (h₀ : δ₀ = raw a b r (t-1) + e₀) :
    a+b-2+δ₁-δ₀ = 2*(t-1)+e₁-e₀ := by
  rw [h₁, h₀, raw_expand, raw_expand]
  ring

/-- Perfect-band sizes, for an arbitrary number k of large senders. -/
theorem small_deficit (a b r m k u : ℤ)
    (hD : a*b-r = ((k+1)*m+k)*u)
    (hs : a+b-2 = (k+1)*u) :
    raw a b r m = k*u+m*(m-1) := by
  rw [raw_expand, hD, hs]
  ring

theorem large_deficit (a b r m k u : ℤ)
    (hD : a*b-r = ((k+1)*m+k)*u)
    (hs : a+b-2 = (k+1)*u) :
    raw a b r (m+1) = m*(m+1)-u := by
  rw [raw_expand, hD, hs]
  ring

theorem perfect_budget (a b m k u L : ℤ)
    (hab : a*b = ((k+1)*m+k)*(L+u))
    (hs : a+b-2 = (k+1)*u) :
    (((k+1)*m+k)*L)*(a+b+(k+1)*L-2) = a*b*((k+1)*L) := by
  have h : a+b+(k+1)*L-2 = (k+1)*u+(k+1)*L := by linarith
  rw [h, hab]
  ring

/-- The previously obstructed family has enough channels for all masks. -/
theorem obstruction_family_channels (t : ℤ) (ht : 1 ≤ t) :
    0 ≤ 11*t-2 ∧ 3*(11*t-2) ≤ 44*t-2 ∧
    3*(11*t-2) ≤ 33+187*t-13 := by omega

end FriedlandOpenRouting

#print axioms FriedlandOpenRouting.mask_forces
#print axioms FriedlandOpenRouting.suffix_adjustment
#print axioms FriedlandOpenRouting.finite_nonzero_product
#print axioms FriedlandOpenRouting.raw_expand
#print axioms FriedlandOpenRouting.suffix_capacity
#print axioms FriedlandOpenRouting.small_deficit
#print axioms FriedlandOpenRouting.large_deficit
#print axioms FriedlandOpenRouting.perfect_budget
#print axioms FriedlandOpenRouting.obstruction_family_channels
