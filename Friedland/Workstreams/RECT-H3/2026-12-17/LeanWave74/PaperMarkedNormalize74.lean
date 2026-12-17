import PaperSlotMarkedGuard74
import PaperJointShearRows73
import PaperSlotInterpolate67
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper
section
variable {Y W : Type*} [AddCommGroup Y] [Module ℂ Y] [AddCommGroup W] [Module ℂ W]

def privateRow74 (i : Fin 6) : Submodule ℂ (Fin 6 → Y) :=
  LinearMap.range (LinearMap.single ℂ (fun _ : Fin 6 => Y) i)

noncomputable def markedDomain74 (i : Fin 6) : Submodule ℂ SpaceC :=
  LinearMap.range (markedSlot74 i)

theorem exists_normalized_marked_record74 (p : MvPolynomial RecordIdx ℂ) (hp : p ≠ 0)
    (ζ : (Fin 6 → Y) →ₗ[ℂ] SlotC) (Q : ((Fin 6 → Y) × SpaceC) →ₗ[ℂ] W) :
    ∃ r ∈ scalarRecords, MvPolynomial.eval r p ≠ 0 ∧
      ∃ J : (Fin 6 → Y) →ₗ[ℂ] SpaceC,
        (∀ z, ζ (jointShear73 J z).1 +
          evalPsi (readRecord r) (jointShear73 J z).2 = evalPsi (readRecord r) z.2) ∧
        (∀ x, jointShear73 J (0,x)=(0,x)) ∧
        ∀ i : Fin 6, ((privateRow74 (Y:=Y) i).prod (markedDomain74 i)).map
          (Q.comp (jointShear73 J).toLinearMap) =
          ((privateRow74 (Y:=Y) i).prod (markedDomain74 i)).map Q := by
  obtain ⟨r,hr,hp',hs⟩ := scalar_records_all_marks74 p hp
  let ψ := evalPsi (readRecord r)
  have hs' (i : Fin 6) : Function.Surjective (ψ.comp (markedDomain74 i).subtype) := by
    intro t
    obtain ⟨w,hw⟩ := hs i t
    exact ⟨⟨markedSlot74 i w,⟨w,rfl⟩⟩,hw⟩
  obtain ⟨J,hJ,hrow⟩ := exists_joint_row_correction73 markedDomain74 ψ ζ hs'
  refine ⟨r,hr,hp',J,jointShear_normalize73 J ψ ζ hJ,jointShear_fix_scalar73 J,?_⟩
  intro i
  apply jointShear_image73
  rintro u ⟨w,rfl⟩
  exact hrow i w
end
#print axioms exists_normalized_marked_record74
end RectangularH3.Paper.SmallSeam
