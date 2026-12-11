import ResearchVerification.Friedland.SquareH2.GridAnchor11Rank

namespace ResearchVerification.Friedland.SquareH2.GridAnchor11

open Matrix DistinguishedGrid
open scoped Nat

private theorem center : ∀ i : Fin 13,xr 0 i=xc 0 i := by
  decide +kernel

private theorem entry_eq (q : Row) (c : Col) :
    cellMatrix 0 (fun t i => (xr t i : ℂ)) (fun t i => (xc t i : ℂ))
      (fun t i => (y t i : ℂ)) (fun t i => (z t i : ℂ)) q c =
      (cellMatrix 0 xr xc y z q c : ℂ) := by
  rcases c with i|⟨t,j⟩|⟨t,k⟩
  · by_cases h : i=q.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : j=q.2.1 <;> simp [cellMatrix,h,Int.cast_mul]
  · by_cases h : k=q.2.2 <;> simp [cellMatrix,h,Int.cast_mul]

theorem witness : Witness (A:=Fin 13) (B:=Fin 11) (0 : Fin 71) := by
  refine ⟨fun t i => (xr t i : ℂ),fun t i => (xc t i : ℂ),
    fun t i => (y t i : ℂ),fun t i => (z t i : ℂ),?_,?_⟩
  · funext i
    exact_mod_cast center i
  · exact TransposeMinor1009.surjective _ minor rowAt' colAt'
      (fun i j => entry_eq (rowAt' i) (colAt' j)) checked

theorem square : SquareWidthAnchors.BoundedSquare 13 781 :=
  DistinguishedGrid.bounded 13 11 71 781 0 (by decide) (by decide) witness

#print axioms witness
#print axioms square

end ResearchVerification.Friedland.SquareH2.GridAnchor11
