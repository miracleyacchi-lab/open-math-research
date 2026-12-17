import PaperLiftPreimage78

/-! The linear rank at a fixed marked configuration, after a support
differential has been constructed and its fixed-support kernel identified. -/
namespace RectangularH3.Paper
open Module
variable {K V W T : Type*} [Field K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  [AddCommGroup T] [Module K T]

theorem marked_support_rank78 (F : V →ₗ[K] W) (P : Submodule K W)
    (hP : P ≤ LinearMap.range F)
    (D : P.comap F →ₗ[K] T)
    {r s h p : ℕ}
    (hker : finrank K (LinearMap.ker D) = r*s)
    (hPdim : finrank K P = h*p) :
    finrank K (LinearMap.range D) + r*s =
      finrank K (LinearMap.ker F) + h*p := by
  have hr := D.finrank_range_add_finrank_ker
  rw [hker, lift_preimage_finrank78 F P hP, hPdim] at hr
  exact hr

/-- Support charge when either the support equals the enclosing plane
or its rank equals the third axis. No geometric fibre bound is inferred. -/
theorem enclosing_charge78 (r c p z w n movement : ℕ)
    (hp : p ≤ z) (hcase : p = z ∨ p = c)
    (hmove : movement + c*p + p*(z-p) ≥ n+r*w) :
    movement + c*z ≥ n+r*w := by
  rcases hcase with h | h
  · simpa [h] using hmove
  · subst p
    have he : c*c + c*(z-c) = c*z := by
      rw [← Nat.mul_add, Nat.add_sub_of_le hp]
    rwa [Nat.add_assoc, he] at hmove

#print axioms marked_support_rank78
#print axioms enclosing_charge78
end RectangularH3.Paper
