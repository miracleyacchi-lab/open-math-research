import PaperSmallCoreAffine71
import PaperCoreBijectiveOpen68
import PaperComplexRelativeBases72
import PaperSlotSewnSpan68
open scoped Polynomial Matrix
namespace RectangularH3.Paper.SmallSeam
open Module RectangularH3.Paper RectangularH3.PaperArc65
section
variable {I D : Type*} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module ℂ D]
local notation "Y" => (I → ℂ)
local notation "Rows" => (Fin 6 → Y →ₗ[ℂ] Y)

noncomputable def rowPencil72 (A : Rows) (S : Fin 5 → Submodule ℂ Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (i : Fin 6) : Matrix I I ℂ[X] :=
  endPencil68 (A i) (slotInc67 S Δ i)

theorem rowPencil_eval72 (A : Rows) (S : Fin 5 → Submodule ℂ Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (t : ℂ) (i : Fin 6) :
    evalM t (rowPencil72 A S Δ i) =
      LinearMap.toMatrix' (A i+slotInc67 S (fun j => t • Δ j) i) := by
  rw [rowPencil72, endPencil_eval68]
  have h : t • slotInc67 S Δ i = slotInc67 S (fun j => t • Δ j) i :=
    LinearMap.ext (fun y => (slotInc_scale71 S Δ t i y).symm)
  rw [h]

noncomputable def rowGuard72 (A : Rows) (S : Fin 5 → Submodule ℂ Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) : ℂ[X] :=
  commonRelativeGuard70 (rowPencil72 A S Δ 0) (rowPencil72 A S Δ 1)
    (fun i : Fin 4 => rowPencil72 A S Δ i.succ.succ)

theorem rowGuard_inputs72 (A : Rows) (S : Fin 5 → Submodule ℂ Y)
    (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i) (t : ℂ) (ht : (rowGuard72 A S Δ).eval t ≠ 0) :
    Function.Bijective (A 0+slotInc67 S (fun j => t • Δ j) 0) ∧
      ∃ (b : Fin 4 → Basis I ℂ Y) (mu : Fin 4 → I → ℂ),
        ∀ i j, (A i.succ.succ+slotInc67 S (fun k => t • Δ k) i.succ.succ) (b i j) -
            (A 1+slotInc67 S (fun k => t • Δ k) 1) (b i j) =
          mu i j • (A 0+slotInc67 S (fun k => t • Δ k) 0) (b i j) := by
  obtain ⟨ha,b,mu,h⟩ := complex_relative_bases72 _ _ _ t ht
  rw [rowPencil_eval72] at ha
  refine ⟨(endMatrix_det_ne_zero_iff68 _).mp ha,b,mu,fun i j => ?_⟩
  simpa only [rowPencil_eval72,LinearMap.toMatrix'_mulVec] using h i j

end
#print axioms rowGuard_inputs72
end RectangularH3.Paper.SmallSeam
