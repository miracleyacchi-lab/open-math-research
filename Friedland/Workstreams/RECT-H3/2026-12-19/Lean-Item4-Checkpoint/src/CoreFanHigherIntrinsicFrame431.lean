import CoreFanHigherAmbientCells430
import CoreFanHigherActualJoint377
import CoreFanPhysicalIntrinsicSeed392

/-! The intrinsic output used by the physical differential is exactly
the higher chart row output, with no change in quotient coordinates. -/
namespace RectangularH3.FortyEight.SmallWide
open LinearMap Matrix
noncomputable section

variable {H O I : Type} [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I]

def higherPhysicalGraph431 (F M : FanPrivate344 H O I) (P : H → Matrix I O ℂ) :
    LinearMap.range (fanPrivateProject344 F P) :=
  ⟨fanPrivateProject344 F P (fun j => M j*(P j*M j)⁻¹),⟨_,rfl⟩⟩

theorem higherPhysicalGraph_val431 (F M : FanPrivate344 H O I) (P : H → Matrix I O ℂ) (j : H) :
    (higherPhysicalGraph431 F M P).val j = higherChartRead359 (1-F j*P j) (P j) (M j) := by
  change (1-F j*P j)*(M j*(P j*M j)⁻¹) = _
  rw [←Matrix.mul_assoc]
  rfl

theorem higherIntrinsicShift431 (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hp : ∀ j, P j*F j=1) (g : LinearMap.range (fanPrivateProject344 F P)) :
    ∀ j, P j*g.val j=0 := by
  obtain ⟨M,hm⟩ := g.property
  intro j
  rw [←hm]
  change P j*((1-F j*P j)*M j)=0
  rw [←Matrix.mul_assoc,Matrix.mul_sub,Matrix.mul_one,←Matrix.mul_assoc,hp,Matrix.one_mul,
    sub_self,Matrix.zero_mul]

theorem higherIntrinsicProbe431 (F : FanPrivate344 H O I) (P : H → Matrix I O ℂ)
    (hp : ∀ j, P j*F j=1) (g : LinearMap.range (fanPrivateProject344 F P)) :
    ∃ M : FanPrivate344 H O I, (∀ j, (P j*M j).det≠0) ∧ higherPhysicalGraph431 F M P=g := by
  let M := fun j => F j+g.val j
  have hY := higherIntrinsicShift431 F P hp g
  have h (j : H) := higherIntrinsicProbe376 (F j) (P j) (g.val j) (hp j) (hY j)
  refine ⟨M,fun j => (h j).1,?_⟩
  apply Subtype.ext
  funext j
  rw [higherPhysicalGraph_val431]
  exact (h j).2

#print axioms higherIntrinsicProbe431
end
end RectangularH3.FortyEight.SmallWide
