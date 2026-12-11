import ResearchVerification.Friedland.SquareH2.OddHead11_16Check7

namespace ResearchVerification.Friedland.SquareH2.OddHead11_16

open Matrix GroupedCollisionGlue HeadCoreFiniteKernel
open scoped Nat BigOperators

private theorem kernel_zero (v : Q → F) (hv : (modM A).mulVec v=0) : v=0 := by
  let : Fact (Nat.Prime 1009) := ⟨CompactElimination1009.prime1009⟩
  apply global_zero A cr lr xr core_support head_border_support head_cross_support cross_support _ _ v hv
  · exact local_zero (coreMatrix A cr) (localMatrix A lr) (fun _ => tr) rb rr stackAt
      residual_zero (fun i => check_unit _ [] (border_checked i))
      (check_unit _ (identityTrace 396) stack_checked)
  · intro i z hz
    apply Matrix.mulVec_injective_iff_isUnit.mpr
      (check_unit _ (identityTrace 44) (cross_checked i))
    rw [hz,Matrix.mulVec_zero]

private theorem entry_eq (q : Row) (c : Col) :
    tangent (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ))
      (fun t k => (Z t k : ℂ)) q c = (entry q c : ℂ) := by
  rcases c with ⟨t,i|j|k⟩
  · by_cases h : i=q.1 <;> simp [tangent,entry,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [tangent,entry,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [tangent,entry,h,Int.cast_mul]

/-- Source-level exact bounded square endpoint, with no extra
geometric premises. Compilation and practical kernel replay remain. -/
theorem square_16 : SquareWidthAnchors.BoundedSquare 11 16 := by
  apply GenericSquareGrowth.bounded_of_spans
  change GenericSquareGrowth.Spans (Fin 11) (Fin 16) (Fin 69)
  apply GenericSquareGrowth.spans_of_matrix
    (fun t i => (X t i : ℂ)) (fun t j => (Y t j : ℂ)) (fun t k => (Z t k : ℂ))
  exact ModularKernelLift.transport _ A rowAt colCode.symm
    (fun i j => entry_eq (rowAt i) (colCode.symm j))
    (ModularKernelLift.surjective A kernel_zero)

#print axioms square_16

end ResearchVerification.Friedland.SquareH2.OddHead11_16
