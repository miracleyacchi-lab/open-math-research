import X2PrimaryPhysicalOwner0857
import X2NativeKernelFrame0203
import X2LiteralLeadingCoefficient0203

namespace RectangularH3.X2
open LinearMap Submodule TensorProduct Module RectangularH3.X1
open scoped BigOperators
variable {k B Q T W WP I J H : Type*} [Field k] [Fintype B] [Fintype Q]
  [Fintype T]
  [AddCommGroup H] [Module k H]

/-- Actual primary bank independence detects nonzero projected W on the same
physical owner: the basic-difference column of an unused basic label
is exactly the projection of the stripe tensored with its third vector. -/
theorem x2_short_primary_physical_nonzero1059
    (D : LiteralDonor0134 k B (Q⊕T) I J) (w : W → B → k) (ws : WP → B → k)
    (Jp : (B⊕(Q⊕T) → k) →ₗ[k] H) (P : H →ₗ[k] (I→k))
    (hy : D.y=(P.comp Jp)∘literalCoordinate0330)
    (hs : Function.Injective D.slope) (hv : D.speed=D.slope)
    (hLead : LinearIndependent k (primaryColumn0134 D w ws))
    (j : W) (b : B) :
    (P.comp Jp) (nativeBasicLift0203 (K:=k) (E:=Q⊕T) (w j)) ≠ 0 := by
  classical
  let lift := nativeBasicLift0203 (K:=k) (B:=B) (E:=Q⊕T)
  let Y := P.comp Jp
  have hsum : (∑ l : B,w j l • literalCoordinate0330 (k:=k) (.inl l : B⊕(Q⊕T))) = lift (w j) := by
    funext a
    cases a with
    | inl a =>
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, literalCoordinate0330,
        Pi.basisFun_apply]
      simp [Pi.single_apply]
      rfl
    | inr a =>
      simp [literalCoordinate0330,Pi.basisFun_apply]
      rfl
  have hY : (∑ l : B,w j l • D.y (.inl l)) = Y (lift (w j)) := by
    rw [←hsum,map_sum]
    simp only [hy,Function.comp_apply,map_smul,Y]
  intro hz
  have hsumzero : (∑ l : B,w j l • D.y (.inl l))=0 :=
    hY.trans hz
  have hcol : primaryColumn0134 D w ws (.basicDiff b j) =
      (-w j b) • primaryColumn0134 D w ws (.basicOrd b) := by
    change primaryDifference0134 D (.inl b) (w j) = (-w j b) • ordinary0134 D (.inl b)
    rw [primary_difference_eq_free_shear_0203 D hs hv,hsumzero]
    funext ij
    simp [freeThirdColumn_apply0134,primaryShortDiag0203,ordinary0134,sub_eq_add_neg,mul_assoc]
  have he := hLead.eq_of_smul_apply_eq_smul_apply (1:k) (-w j b)
    (.basicDiff b j) (.basicOrd b) one_ne_zero (by simpa only [one_smul] using hcol)
  cases he
#print axioms x2_short_primary_physical_nonzero1059
end RectangularH3.X2
