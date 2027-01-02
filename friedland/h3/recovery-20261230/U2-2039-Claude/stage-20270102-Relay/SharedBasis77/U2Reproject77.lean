import U2Kill77
namespace RectangularH3.U2Jan.Repeat.Fill.Shared.Chart
open Module Submodule Matrix
noncomputable section
set_option Elab.async false
set_option maxRecDepth 42000
set_option maxHeartbeats 12000000
variable {I J:Type} {b k:ℕ} (E:Chart I J b k)

def dropped (Y:Matrix I (Fin b) ℂ) :=
  span ℂ (Set.range (fun j => Y (E.kill j)))

theorem image_front (Y:Matrix I (Fin b) ℂ) :
    (E.dropped Y).map (LinearMap.funLeft ℂ ℂ E.front)=((E.pivot Y)ᵀ).mulVecLin.range := by
  rw [dropped,Submodule.map_span,←Set.range_comp,Matrix.range_mulVecLin]
  rfl

theorem unit_front (Y:Matrix I (Fin b) ℂ) :
    (E.dropped Y).map (LinearMap.funLeft ℂ ℂ E.front)=⊤ ↔ (E.pivot Y).det≠0 := by
  rw [E.image_front,LinearMap.range_eq_top]
  change (Function.Surjective (fun v=>((E.pivot Y)ᵀ).mulVec v)) ↔ _
  rw [Matrix.mulVec_surjective_iff_isUnit,Matrix.isUnit_iff_isUnit_det,Matrix.det_transpose,
    isUnit_iff_ne_zero]

variable {E} {Y Y':Matrix I (Fin b) ℂ}
theorem reproject (ok:(E.pivot Y).det≠0) (same:E.dropped Y'=E.dropped Y) :
    (E.pivot Y').det≠0 ∧ E.IsQuotient Y' ∧
    ∀ x, (E.pivot Y).det • E.projection Y' x=(E.pivot Y').det • E.projection Y x := by
  have full:=(E.unit_front Y).mpr ok
  have ok':(E.pivot Y').det≠0 := (E.unit_front Y').mp (by rw [same,full])
  refine ⟨ok',E.quotient_of_det Y' ok',?_⟩
  intro x
  have h : (LinearMap.funLeft ℂ ℂ E.front) x ∈
      (E.dropped Y).map (LinearMap.funLeft ℂ ℂ E.front) := by rw [full];exact Submodule.mem_top
  obtain ⟨y,hy,eq⟩:=h
  have drop : E.projection Y y=0 := LinearMap.mem_ker.mp (by rw [E.kernel Y ok];exact hy)
  have drop' : E.projection Y' y=0 := LinearMap.mem_ker.mp (by rw [E.kernel Y' ok'];exact same.ge hy)
  have nil : (x-y) ∘ E.front=0 := by
    change y ∘ E.front=x ∘ E.front at eq
    funext j
    change x (E.front j)-y (E.front j)=0
    exact sub_eq_zero.mpr (congrFun eq.symm j)
  have r (Z:Matrix I (Fin b) ℂ) (h0:E.projection Z y=0) :
      E.projection Z x=(E.pivot Z).det • ((x-y) ∘ E.back) := by
    have d : E.projection Z (x-y)=E.projection Z x := by rw [map_sub,h0,sub_zero]
    rw [←d]
    change _ - Matrix.vecMul ((x-y) ∘ E.front) _ = _
    rw [nil,Matrix.zero_vecMul,sub_zero]
  rw [r Y drop,r Y' drop',smul_comm]

#print axioms image_front
#print axioms unit_front
#print axioms reproject
end
end RectangularH3.U2Jan.Repeat.Fill.Shared.Chart
