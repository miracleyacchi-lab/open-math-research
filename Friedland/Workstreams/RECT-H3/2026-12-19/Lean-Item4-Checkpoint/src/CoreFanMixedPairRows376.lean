import CoreFanFullStationaryRank364
import CoreFanFullStationaryAssembly362

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial RectangularH3.Projective.MotionLift
noncomputable section

theorem mixed_pair_left376 {a b c r : ℕ}
    (m : Mark293 a b c r) (i : Fin r) (f : Fin a × Fin b → ℂ) (j : Fin a) :
    (fixedPairMatrix364 m i *ᵥ f) (.inl j) = ∑ k, m.y i k*f (j,k) := by
  classical
  have hm (p : Fin a × Fin b) : fixedPairMatrix364 m i (.inl j) p =
      if p.1=j then m.y i p.2 else 0 := by
    have h := literal_pair_read362 m i (Pi.single (Sum.inl j) 1) p
    rw [Matrix.mulVec_single_one] at h
    change (literalPairMatrix362 m i) p (.inl j)=_ at h
    change (literalPairMatrix362 m i) p (.inl j)=_
    by_cases hJ : p.1=j <;> simpa [hJ] using h
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,hm,ite_mul,zero_mul]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj'
    simp [hj']
  · simp

theorem mixed_pair_right376 {a b c r : ℕ}
    (m : Mark293 a b c r) (i : Fin r) (f : Fin a × Fin b → ℂ) (k : Fin b) :
    (fixedPairMatrix364 m i *ᵥ f) (.inr k) = ∑ j, m.x i j*f (j,k) := by
  classical
  have hm (p : Fin a × Fin b) : fixedPairMatrix364 m i (.inr k) p =
      if p.2=k then m.x i p.1 else 0 := by
    have h := literal_pair_read362 m i (Pi.single (Sum.inr k) 1) p
    rw [Matrix.mulVec_single_one] at h
    change (literalPairMatrix362 m i) p (.inr k)=_ at h
    change (literalPairMatrix362 m i) p (.inr k)=_
    by_cases hK : p.2=k <;> simpa [hK] using h
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,hm,ite_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single k]
  · simp
  · intro k' _ hk'
    simp [hk']
  · simp

#print axioms mixed_pair_left376
#print axioms mixed_pair_right376
end
end RectangularH3.FortyEight.SmallWide
