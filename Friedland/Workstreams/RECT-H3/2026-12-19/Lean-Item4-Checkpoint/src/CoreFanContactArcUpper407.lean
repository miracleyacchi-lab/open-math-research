import CoreFanTensorUpper403
import CoreFanContactLinearJet405

/-! One common outer-kernel arc is enough to derive the strict
contact-tensor upper bound. The old-support and the enlarged
label-wise sections may be chosen separately, but not on different
base curves. Their normal first jets are forced to agree. -/
namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module RectangularH3.Projective
noncomputable section
variable {I J L P S : Type*} [Fintype J]
  [AddCommGroup P] [Module ℂ P] [FiniteDimensional ℂ P]
  [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S]

theorem contact_arc_upper407
    (Z : Submodule ℂ (J → ℂ))
    (e : P →ₗ[ℂ] Z) (he : Function.Injective e)
    (A : L → Submodule ℂ P) (C : L → Submodule ℂ Z) (B : L → Submodule ℂ S)
    (read : (J → ℂ) →ₗ[ℂ] Module.Dual ℂ S) (hRead : Z≤ker read)
    (hArc : ∀ f : P →ₗ[ℂ] Module.Dual ℂ S,
      (∀ l (x : A l) (y : B l), f (x:P) (y:S)=0) →
      ∃ M : Matrix I J (Polynomial ℂ),
        ker (atParam M 0).mulVecLin=Z ∧
        (∀ z : Z, ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=z.val ∧ M*V=0) ∧
        (∀ x : P, ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=(e x).val ∧
          M*V=0 ∧ read ((pCoeff 1 V).col ())=f x) ∧
        (∀ l (z : C l), ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=(z:Z).val ∧
          M*V=0 ∧ ∀ y : B l, read ((pCoeff 1 V).col ()) (y:S)=0)) :
    finrank ℂ (labelledContactTensor403 C B)+finrank ℂ P*finrank ℂ S ≤
      finrank ℂ (labelledContactTensor403 A B)+finrank ℂ Z*finrank ℂ S := by
  apply labelled_contact_tensor_upper403 e he A C B
  intro f hf
  obtain ⟨M,hM,hExtend,hOld,hNew⟩ := hArc f hf
  have ex : ∀ z ∈ ker (atParam M 0).mulVecLin,
      ∃ V : Matrix J Unit (Polynomial ℂ), (atParam V 0).col ()=z ∧ M*V=0 := by
    intro z hz
    exact hExtend ⟨z,hM ▸ hz⟩
  have H := contact_kernel_linear_jet405 M ex
  dsimp only at H
  rw [hM] at H
  obtain ⟨d,hd⟩ := H
  let q := Z.liftQ read hRead
  refine ⟨q.comp d,?_ ,?_⟩
  · apply LinearMap.ext
    intro x
    obtain ⟨V,hV,hSol,hj⟩ := hOld x
    change q (d (e x))=f x
    rw [hd _ V hV hSol]
    exact hj
  · intro l z y
    obtain ⟨V,hV,hSol,hj⟩ := hNew l z
    change q (d (z:Z)) (y:S)=0
    rw [hd _ V hV hSol]
    exact hj y

#print axioms contact_arc_upper407
end
end RectangularH3.FortyEight.SmallWide
