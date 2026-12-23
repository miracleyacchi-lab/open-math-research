import PaperContactD1Lower1405
import SharedSpineSchubertIncidenceLight1159

namespace RectangularH3.PaperPencil
open Module Matrix LinearMap RectangularH3.SharedSpine
noncomputable section
variable {E I H Z : Type} [Fintype E] [Fintype I] [Fintype H] [DecidableEq H] [Fintype Z]

theorem paper_native_base_graph1550
    (K : I→Submodule ℂ (E→ℂ)) (F : ∀i,K i) (P : Submodule ℂ (E→ℂ))
    (hspan : LinearMap.range (paperSupport1405 K F)=P)
    (hE : Fintype.card E=Fintype.card H+Fintype.card Z) (hp : finrank ℂ P=Fintype.card H) :
    ∃ (C : H→I→ℂ) (row : H→E) (A0 : Matrix E H ℂ),
      Matrix.of (fun z h=>paperSupport1405 K F (C h) z)=A0 ∧
      Matrix.of (fun h j=>paperSupport1405 K F (C j) (row h))=(1 : Matrix H H ℂ) ∧
      LinearMap.range (Matrix.of (fun z h=>paperSupport1405 K F (C h) z)).mulVecLin=P := by
  classical
  obtain ⟨e,B,hB⟩ := submodule_has_graph_chart P hp hE
  let A₀ : Matrix E H ℂ := (Matrix.fromRows (1 : Matrix H H ℂ) B).submatrix e.symm _root_.id
  have hC (j : H) : ∃ x : I→ℂ,paperSupport1405 K F x=A₀.col j := by
    have hj : A₀.col j∈P := by
      rw [←hB,Matrix.range_mulVecLin]
      exact Submodule.subset_span ⟨j,rfl⟩
    rw [←hspan] at hj
    exact hj
  choose C hC using hC
  let row : H→E := fun h=>e (.inl h)
  have hA0 : Matrix.of (fun z h=>paperSupport1405 K F (C h) z)=A₀ := by
    ext z h
    exact congrFun (hC h) z
  have hPivot : Matrix.of (fun h j=>paperSupport1405 K F (C j) (row h))=(1 : Matrix H H ℂ) := by
    ext h j
    change paperSupport1405 K F (C j) (row h)=_
    rw [congrFun (hC j) (row h)]
    change (Matrix.fromRows (1 : Matrix H H ℂ) B) (e.symm (e (.inl h))) j = _
    rw [Equiv.symm_apply_apply,Matrix.fromRows_apply_inl]
  have hA : LinearMap.range (Matrix.of (fun z h=>paperSupport1405 K F (C h) z)).mulVecLin=P := by
    rw [hA0]
    exact hB
  exact ⟨C,row,A₀,hA0,hPivot,hA⟩

#print axioms paper_native_base_graph1550
end
end RectangularH3.PaperPencil
