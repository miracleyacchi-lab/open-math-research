import EarlyBalancedOwners100
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Exact THIRD_GAP §3 definition of Z with the one distributed
Jacobian surplus, never redistributing it within each class. -/
namespace RectangularH3.EarlyTransport46
open scoped BigOperators

def thirdBalancedQuota104 {a : ℕ} (X : Fin a → ℤ) (σ : ℕ) (g : Fin a) : ℕ :=
  (X g).toNat + balancedOwner100 a σ g

theorem third_balanced_quota104 {a : ℕ} (ha : 0<a)
    (X : Fin a → ℤ) (σ T : ℕ) (hX : ∀ g, 0≤X g)
    (budget : (∑ g, X g)+(σ : ℤ)=(T : ℤ)) :
    (∑ g, thirdBalancedQuota104 X σ g)=T ∧ ∀ g,
      (thirdBalancedQuota104 X σ g : ℤ) =
        X g + (((g.val+1)*σ)/a : ℕ) - ((g.val*σ)/a : ℕ) ∧
      (X g).toNat + σ/a ≤ thirdBalancedQuota104 X σ g ∧
      thirdBalancedQuota104 X σ g ≤ (X g).toNat + σ/a + 1 := by
  refine ⟨?_,fun g => ⟨?_,?_,?_⟩⟩
  · have hx (g : Fin a) : ((X g).toNat : ℤ)=X g := Int.toNat_of_nonneg (hX g)
    have hz : ((∑ g, thirdBalancedQuota104 X σ g : ℕ) : ℤ) = (∑ g,X g)+(σ : ℤ) := by
      unfold thirdBalancedQuota104
      rw [Finset.sum_add_distrib,balanced_owner_total100 ha,Nat.cast_add,Nat.cast_sum]
      simp only [hx]
    have hh := hz.trans budget
    exact_mod_cast hh
  · have hle : (g.val*σ)/a ≤ ((g.val+1)*σ)/a :=
      Nat.div_le_div_right (Nat.mul_le_mul_right σ (Nat.le_succ _))
    simp only [thirdBalancedQuota104,balancedOwner100,Nat.cast_add,Nat.cast_sub hle,
      Int.toNat_of_nonneg (hX g),add_sub_assoc]
  · exact Nat.add_le_add_left (balanced_owner_bounds100 (R:=σ) ha g).1 _
  · exact (Nat.add_le_add_left (balanced_owner_bounds100 (R:=σ) ha g).2 _).trans_eq
      (Nat.add_assoc _ _ _).symm

#print axioms third_balanced_quota104
end RectangularH3.EarlyTransport46
