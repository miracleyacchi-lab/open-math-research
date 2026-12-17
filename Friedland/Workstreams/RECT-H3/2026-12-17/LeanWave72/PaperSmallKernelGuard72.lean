import PaperSmallCorePencil72
import PaperSmallSlotWhole68
open scoped Polynomial
namespace RectangularH3.Paper.SmallSeam
open RectangularH3.Paper
section
variable {I D : Type*} [Fintype I] [DecidableEq I] [AddCommGroup D] [Module ℂ D]
local notation "Y" => (I → ℂ)
local notation "Rows" => (Fin 6 → Y →ₗ[ℂ] Y)

theorem guarded_whole_sewn_kernel72 (A : Rows) (P : Y →ₗ[ℂ] D)
    (S : Fin 5 → Submodule ℂ Y) (Δ : ∀ i : Fin 5, Y →ₗ[ℂ] S i)
    (t : ℂ) (ht : (rowGuard72 A S Δ).eval t ≠ 0)
    (hP : Function.Surjective P) (hA : ∀ y, P y=0 → A 0 y=A 1 y)
    (s m : Moves) (hm : SlotGood m) (v : Fin 20 → Y)
    (hMove : ∀ j, evalPsi s (movedPoint j (m j))=0)
    (extra : Fin 10 → Y × D) :
    ∃ C : SpaceC →ₗ[ℂ] (Y × D),
      (∀ k, C ((liveBasis m).row (Sum.inr k)) = extra k) ∧
      Function.Surjective (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) ∧
      LinearMap.ker (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) =
        Submodule.span ℂ {q | q ∈ LinearMap.ker
          (sewnMap (axisCoreMap67 A P S (fun j => t • Δ j)) C (evalPsi s)) ∧ IsSplitPure68 q} := by
  obtain ⟨h0,b,mu,hE⟩ := rowGuard_inputs72 A S Δ t ht
  exact whole_sewn_pure_kernel68 A P S (fun j => t • Δ j) h0 hP hA b mu hE
    s m hm v (evalPsi_mark s) hMove extra

end
#print axioms guarded_whole_sewn_kernel72
end RectangularH3.Paper.SmallSeam
