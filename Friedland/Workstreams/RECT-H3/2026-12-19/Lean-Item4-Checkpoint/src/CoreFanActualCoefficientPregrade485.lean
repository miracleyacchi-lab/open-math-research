import CoreFanActualCoefficientExchange482
import CoreFanTensorUpper403

namespace RectangularH3.FortyEight.SmallWide
open Matrix LinearMap Module MvPolynomial
open scoped TensorProduct

theorem actual_coefficient_pregrade485 {a b c r : ℕ} {σ V : Type*}
    [AddCommGroup V] [Module ℂ V]
    (inc : Arm293 a b c r → σ) (f : Fiber293 a b c → MvPolynomial σ ℂ) (x : σ → ℂ)
    (B : Fin r → Submodule ℂ V) (U : Finset (Fin r)) :
    let Z := actualCoefficient460 inc f x
    let M := labelledContactTensor403 (fun j => Z {j}) B
    let C := Z U
    let N := M.comap (C.subtype.rTensor V)
    (∀ j ∈ U, ∀ (v : C) (w : B j), v ⊗ₜ[ℂ] (w : V) ∈ N) ∧
    ∀ j (v : (Z (insert j U)).comap C.subtype) (w : B j), (v : C) ⊗ₜ[ℂ] (w : V) ∈ N := by
  dsimp only
  let Z := actualCoefficient460 inc f x
  let C := Z U
  let M := labelledContactTensor403 (fun j => Z {j}) B
  have hmono : ∀ {A D : Finset (Fin r)}, A ⊆ D → Z D ≤ Z A := by
    intro A D h v hv
    simp only [Z,actualCoefficient460,Submodule.mem_inf,Submodule.mem_iInf] at hv ⊢
    exact ⟨hv.1,fun j => hv.2 ⟨j.val,h j.property⟩⟩
  have hMember (A : Finset (Fin r)) (j : Fin r) (hj : j ∈ A) (v : C)
      (hv : v.val ∈ Z A) (w : B j) : v ⊗ₜ[ℂ] (w : V) ∈ M.comap (C.subtype.rTensor V) := by
    change (v.val ⊗ₜ[ℂ] (w : V)) ∈ M
    exact Submodule.subset_span ⟨j,⟨v.val, hmono (Finset.singleton_subset_iff.mpr hj) hv⟩,w,rfl⟩
  exact ⟨fun j hj v w => hMember U j hj v v.property w,
    fun j v w => hMember (insert j U) j (Finset.mem_insert_self j U) v.val v.property w⟩

#print axioms actual_coefficient_pregrade485
end RectangularH3.FortyEight.SmallWide
