import SharedSpineActualMatrixCoordinatePivot
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
namespace RectangularH3.PaperPencil
open Matrix IntermediateField Module
open scoped BigOperators Classical
noncomputable section
/-- Exact arbitrary-rank coordinate elimination over the field of the
actual coefficients. No parametric genericity assumption: the unchosen
coordinates of the actual vector become the only new parameters, never
(n) fresh coordinates pretending the original equation was absent.
This is the reconstruction primitive for every row-loss in V24 §6.70. -/
theorem v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
    {K E : Type} [Field K] [Field E] [Algebra K E] {m n : ℕ}
    (P : Finset E) (A : Matrix (Fin m) (Fin n) E)
    (x : Fin n → E) (y : Fin m → E) (solve : A.mulVec x=y)
    (ha : ∀ i j,A i j∈IntermediateField.adjoin K (P:Set E))
    (hy : ∀ i,y i∈IntermediateField.adjoin K (P:Set E)) :
    ∃ Q : Finset E,Q.card≤n-A.rank ∧
      ∀ j,x j∈IntermediateField.adjoin K ((P∪Q : Finset E):Set E) := by
  classical
  let w:=A.rank
  obtain ⟨I',J',_,er,ec,hp⟩:=
    RectangularH3.SharedSpine.Literal.actual_matrix_rank_coordinate_pivot A w rfl
  let Q : Finset E := Finset.univ.image (fun j : J'=>x (ec (.inr j)))
  have card := Fintype.card_congr ec
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  have qb:Q.card≤n-w:=by
    have q := Finset.card_image_le (s:=Finset.univ) (f:=fun j:J'=>x (ec (.inr j)))
    simp only [Finset.card_univ] at q
    change Q.card≤Fintype.card J' at q
    have hJ : Fintype.card J' = n-w := by omega
    exact q.trans_eq hJ
  let F:=IntermediateField.adjoin K ((P∪Q:Finset E):Set E)
  have incl:IntermediateField.adjoin K (P:Set E)≤F:=
    IntermediateField.adjoin.mono _ _ _ (fun v h=>Finset.mem_union_left _ h)
  have atail (j:J') : x (ec (.inr j))∈F:=
    IntermediateField.subset_adjoin K _ <| Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  let C : Matrix (Fin w) (Fin w) E := A.submatrix (fun i=>er (.inl i)) (fun j=>ec (.inl j))
  let C' : Matrix (Fin w) (Fin w) F := fun i j=>⟨C i j,incl (ha _ _)⟩
  let rhs (i:Fin w):E:= y (er (.inl i)) - ∑ j:J', A (er (.inl i)) (ec (.inr j))*x (ec (.inr j))
  have rmem (i:Fin w):rhs i∈F:= F.sub_mem (incl (hy _)) <|
    F.sum_mem (fun j _=>F.mul_mem (incl (ha _ _)) (atail j))
  let rhs' (i:Fin w):F :=⟨rhs i,rmem i⟩
  have Cmap : C'.map (algebraMap F E)=C:=rfl
  have detnz:C'.det≠0:=by
    intro h
    have a := (algebraMap F E).map_det C'
    change (algebraMap F E) C'.det = (C'.map (algebraMap F E)).det at a
    rw [h,map_zero,Cmap] at a
    exact hp a.symm
  let u (i:Fin w):E:=x (ec (.inl i))
  have hu : C.mulVec u=rhs:=by
    funext i
    have eq := congrFun solve (er (.inl i))
    change (∑ j:Fin n,A (er (.inl i)) j*x j)=y (er (.inl i)) at eq
    have sum := Equiv.sum_comp ec (fun j:Fin n=>A (er (.inl i)) j*x j)
    rw [Fintype.sum_sum_type] at sum
    have hEq : (∑ j:Fin w,A (er (.inl i)) (ec (.inl j))*x (ec (.inl j))) +
        (∑ j:J',A (er (.inl i)) (ec (.inr j))*x (ec (.inr j)))= y (er (.inl i)) := sum.trans eq
    change (∑ j:Fin w,A (er (.inl i)) (ec (.inl j))*x (ec (.inl j)))=rhs i
    exact eq_sub_of_add_eq hEq
  let z : Fin w→F := C'⁻¹.mulVec rhs'
  have hz : C'.mulVec z=rhs':=by
    rw [show z=C'⁻¹.mulVec rhs' from rfl,Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr detnz),Matrix.one_mulVec]
  have hzmap : C.mulVec (fun i => (z i:E))=rhs:=by
    funext i
    have eq := congrArg (algebraMap F E) (congrFun hz i)
    change algebraMap F E (∑ j:Fin w,C' i j*z j)=algebraMap F E (rhs' i) at eq
    rw [map_sum] at eq
    simp only [map_mul] at eq
    change (∑ j:Fin w,C i j*(z j:E))=rhs i at eq
    exact eq
  have hC : Function.Injective C.mulVec:=Matrix.mulVec_injective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hp))
  have eq : u=(fun i=>(z i:E)):=hC (hu.trans hzmap.symm)
  refine ⟨Q,qb,?_⟩
  intro j
  obtain ⟨i,rfl⟩:=ec.surjective j
  cases i with
  | inl i =>
    change u i∈F
    rw [congrFun eq i]
    exact (z i).property
  | inr i => exact atail i

#print axioms v24_true_matrix_equation_reconstructs_every_actual_solution_from_only_nullity_many_new_parameters_dec27
end
end RectangularH3.PaperPencil
