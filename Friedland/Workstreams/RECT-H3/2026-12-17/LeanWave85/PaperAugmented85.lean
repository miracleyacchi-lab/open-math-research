import PaperOwnerPoly81

namespace RectangularH3.Paper
open MvPolynomial
variable {K I J : Type*} [Field K] [Fintype I] [Fintype J]
  [DecidableEq I] [DecidableEq J]

/-- All owner radials and the pivot owner's two off-center derivative
arms, ordered by their coordinate cells at the opposite witness. -/
noncomputable def augmented85 (i : I) (j : J) :
    Matrix (I × J) (I × J) (MvPolynomial (OwnerVars81 (OppLabel80 i j) I J) K) :=
  fun p c =>
    if h : c.1 ≠ i ∧ c.2 ≠ j then
      ownerPack81 (K := K) p (some ⟨c,h⟩)
    else if c.1 = i then
      if c.2 = j then ownerPack81 (K := K) p none
      else if p.2 = c.2 then X (.inl (none,p.1)) else 0
    else
      if p.1 = c.1 then X (.inr (none,p.2)) else 0

omit [Fintype I] [Fintype J] in
theorem augmented_eval85 (i : I) (j : J) :
    (augmented85 (K := K) i j).map
      (eval (ownerPoint81 i j (Equiv.refl (OppLabel80 i j)))) = 1 := by
  ext p c
  let z := ownerPoint81 (K := K) i j (Equiv.refl (OppLabel80 i j))
  change eval z (augmented85 i j p c) = _
  by_cases hi : c.1 = i <;> by_cases hj : c.2 = j
  · have hno : ¬ (c.1 ≠ i ∧ c.2 ≠ j) := fun h => h.1 hi
    rw [augmented85,dif_neg hno,if_pos hi,if_pos hj]
    simp only [ownerPack81,map_mul,eval_X]
    change oppPack80 (K:=K) i j p none = _
    rw [oppPack_entry80]
    have hc : c = (i,j) := Prod.ext hi hj
    subst c
    have hv : oppCells79 i j none = (i,j) := rfl
    rw [hv]
    simp [basisCell79,Pi.single_apply,Matrix.one_apply]
  · have hno : ¬ (c.1 ≠ i ∧ c.2 ≠ j) := fun h => h.1 hi
    rw [augmented85,dif_neg hno,if_pos hi,if_neg hj]
    by_cases hp : p.2 = c.2
    · rw [if_pos hp,eval_X]
      change (Pi.single i (1:K) : I → K) p.1 = _
      simp [Pi.single_apply,Matrix.one_apply,Prod.ext_iff,hp,hi,eq_comm]
    · rw [if_neg hp,map_zero]
      simp [Prod.ext_iff,hp]
  · have hno : ¬ (c.1 ≠ i ∧ c.2 ≠ j) := fun h => h.2 hj
    rw [augmented85,dif_neg hno,if_neg hi]
    by_cases hp : p.1 = c.1
    · rw [if_pos hp,eval_X]
      change (Pi.single j (1:K) : J → K) p.2 = _
      simp [Pi.single_apply,Matrix.one_apply,Prod.ext_iff,hp,hj,eq_comm]
    · rw [if_neg hp,map_zero]
      simp [Prod.ext_iff,hp]
  · rw [augmented85,dif_pos (And.intro hi hj)]
    simp only [ownerPack81,map_mul,eval_X]
    change oppPack80 (K:=K) i j p (some ⟨c,hi,hj⟩) = _
    rw [oppPack_entry80]
    have hv : oppCells79 i j (some ⟨c,hi,hj⟩) = c := rfl
    rw [hv]
    simp [basisCell79,Pi.single_apply,Matrix.one_apply]

theorem augmented_nonzero85 (i : I) (j : J) : (augmented85 (K := K) i j).det ≠ 0 := by
  let z := ownerPoint81 (K := K) i j (Equiv.refl (OppLabel80 i j))
  have hh : eval z (augmented85 (K := K) i j).det = 1 := by
    calc
      _ = ((augmented85 (K := K) i j).map (eval z)).det := (eval z).map_det _
      _ = 1 := by rw [augmented_eval85, Matrix.det_one]
  intro h
  rw [h,map_zero] at hh
  exact zero_ne_one hh

#print axioms augmented_eval85
#print axioms augmented_nonzero85
end RectangularH3.Paper
