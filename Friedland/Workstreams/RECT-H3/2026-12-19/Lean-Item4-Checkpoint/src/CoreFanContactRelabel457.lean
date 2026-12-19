import CoreFanActualContactStationary370
import CoreFanRawWordRelabel308

namespace RectangularH3.FortyEight.SmallWide
open Matrix MvPolynomial LinearMap RectangularH3.Projective.MotionLift
noncomputable section
variable {a b c r : ℕ}

def contactMarkRelabel457 (m : Mark293 a b c r) (π : Equiv.Perm (Fin r)) : Mark293 a b c r :=
  ⟨m.x ∘ π,m.y ∘ π,m.z ∘ π⟩

theorem contact_pair_relabel457 (m : Mark293 a b c r)
    (π : Equiv.Perm (Fin r)) (i : Fin r) :
    literalPairMatrix362 (contactMarkRelabel457 m π) i=literalPairMatrix362 m (π i) := by
  classical
  ext p u
  have H₁ := literal_pair_read362 (contactMarkRelabel457 m π) i (Pi.single u 1) p
  have H₂ := literal_pair_read362 m (π i) (Pi.single u 1) p
  rw [Matrix.mulVec_single_one] at H₁ H₂
  exact H₁.trans H₂.symm

theorem contact_hess_relabel457 (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (π : Equiv.Perm (Fin r)) (i : Fin r) :
    literalHessMatrix362 (contactMarkRelabel457 m π) T i=literalHessMatrix362 m T (π i) := by
  ext (p|p) (q|q) <;>
    simp [literalHessMatrix362,hessianPoly300,Matrix.map_apply,literalMarkPack294,contactMarkRelabel457]

theorem contact_image_relabel457 (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (π : Equiv.Perm (Fin r)) (i : Fin r) :
    contactImage132 (literalBorderFirst365 (contactMarkRelabel457 m π) T i)
      (literalBorderHess365 (contactMarkRelabel457 m π) T i)
      (literalPairMatrix362 (contactMarkRelabel457 m π) i).mulVecLin =
    contactImage132 (literalBorderFirst365 m T (π i)) (literalBorderHess365 m T (π i))
      (literalPairMatrix362 m (π i)).mulVecLin := by
  rw [literalBorderFirst365,literalBorderFirst365,literalBorderHess365,literalBorderHess365,
    contact_pair_relabel457,contact_hess_relabel457]

theorem stationary_contact_relabel457 (m : Mark293 a b c r)
    (T : Matrix (Fin a × Fin b) (Fin c) ℂ) (π : Equiv.Perm (Fin r)) :
    stationaryRadials368 (contactMarkRelabel457 m π) ⊔
      stationaryContactSum368 (contactMarkRelabel457 m π) T =
      stationaryRadials368 m ⊔ stationaryContactSum368 m T := by
  have hR : stationaryRadials368 (contactMarkRelabel457 m π)=stationaryRadials368 m := by
    unfold stationaryRadials368
    congr 1
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨π i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨π.symm i,by simp [contactMarkRelabel457]⟩
  have hC : stationaryContactSum368 (contactMarkRelabel457 m π) T =
      stationaryContactSum368 m T := by
    let C (j : Fin r) := contactImage132 (literalBorderFirst365 m T j)
      (literalBorderHess365 m T j) (literalPairMatrix362 m j).mulVecLin
    simp only [stationaryContactSum368,contact_image_relabel457]
    change (⨆ i, C (π i)) = ⨆ i, C i
    apply le_antisymm
    · apply iSup_le
      intro i
      exact le_iSup C (π i)
    · apply iSup_le
      intro i
      exact le_iSup_of_le (π.symm i) (by rw [π.apply_symm_apply])
  rw [hR,hC]

theorem raw_contact_relabel457 {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    (s : I ⊕ J ≃ Fiber293 a b c) (π : Equiv.Perm (Fin r)) (x : Arm293 a b c r ⊕ J → ℂ)
    (hx : eval x (fanRawPolyDen307 s)≠0) :
    extendedContact308 Sum.inl (fanRawWord307 s) (x ∘ fanRawWordPerm308 π) =
      extendedContact308 Sum.inl (fanRawWord307 s) x := by
  have hw := fan_raw_word_relabel308 s π x hx
  have hm : literalMarkOf294 ((x ∘ fanRawWordPerm308 π) ∘ Sum.inl) =
      contactMarkRelabel457 (literalMarkOf294 (x ∘ Sum.inl)) π := rfl
  rw [actual_contact_stationary370,actual_contact_stationary370,hw,hm]
  exact stationary_contact_relabel457 _ _ _

#print axioms raw_contact_relabel457
end
end RectangularH3.FortyEight.SmallWide
