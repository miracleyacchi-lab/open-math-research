import CoreFanMixedFixedPair369

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap RectangularH3.Projective.MotionLift
noncomputable section

/-- A rank-one support perturbation into the annihilator of all original
marked radials preserves their actual third equations identically. -/
theorem mixed_rank_one_radials381 {a b c r : ℕ}
    (m : Mark293 a b c r) (T : Matrix (Fin a × Fin b) (Fin c) ℂ)
    (G : Fin a × Fin b → ℂ) (l : (Fin c → ℂ) →ₗ[ℂ] ℂ)
    (hT : ∀ i k, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*T p k=0)
    (hG : ∀ i, ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*G p=0)
    (t : ℂ) (i : Fin r) (k : Fin c) :
    ∑ p : Fin a × Fin b, m.x i p.1*m.y i p.2*(T+t • mixedRankOne369 G l) p k=0 := by
  classical
  have hS (p : Fin a × Fin b) : mixedRankOne369 G l p k=l (Pi.single k 1)*G p := by
    have h := congrFun (mixed_rank_one_apply369 G l (Pi.single k 1)) p
    rwa [Matrix.mulVec_single_one] at h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,hS,mul_add,Finset.sum_add_distrib,hT,zero_add]
  have heq (p : Fin a × Fin b) : m.x i p.1*m.y i p.2*(t*(l (Pi.single k 1)*G p)) =
      (t*l (Pi.single k 1))*(m.x i p.1*m.y i p.2*G p) := by ring
  simp_rw [heq]
  rw [← Finset.mul_sum,hG,mul_zero]

/-- The pair test depends on the original first and second coordinates only. -/
theorem mixed_pair_fix_of_xy381 {a b c r : ℕ}
    (m n : Mark293 a b c r) (hx : n.x=m.x) (hy : n.y=m.y) (i : Fin r) :
    fixedPairMatrix364 n i=fixedPairMatrix364 m i := by
  ext q p
  cases q <;>
    simp only [fixedPairMatrix364,pairPoly300,Matrix.transpose_apply,Matrix.map_apply,Matrix.of_apply] <;>
    split_ifs <;> simp [literalMarkPack294,hx,hy]

#print axioms mixed_rank_one_radials381
end
end RectangularH3.FortyEight.SmallWide
