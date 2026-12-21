import HigherRetainedSchubertPolynomial1139

namespace RectangularH3.LowDeficit
open Matrix MvPolynomial

private theorem higher_full_normal_frames_hit1139
    {H : Type*} [Fintype H] {E f : ℕ} (hf : f ≤ E)
    (Q : MvPolynomial (H × Fin E × Fin f) ℂ) (hQ : Q ≠ 0) :
    ∃ A : H → Matrix (Fin E) (Fin f) ℂ, (∀ i, Function.Injective (A i).mulVec) ∧
      eval (fun t => A t.1 t.2.1 t.2.2) Q ≠ 0 := by
  classical
  let _ : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  let e : Fin f ↪ Fin E := ⟨Fin.castLE hf,Fin.castLE_injective _⟩
  let Xs := H × Fin E × Fin f
  let B (i : H) : Matrix (Fin f) (Fin f) (MvPolynomial Xs ℂ) :=
    fun r j => X (i,e r,j)
  let x₀ : Xs → ℂ := fun (i,r,j) => if r = e j then 1 else 0
  have hEval (x : Xs → ℂ) (i : H) : eval x (B i).det = ((B i).map (eval x)).det :=
    (eval x).map_det _
  have hOne (i : H) : (B i).map (eval x₀) = 1 := by
    ext r j
    rw [Matrix.map_apply,show B i r j = X (i,e r,j) from rfl,MvPolynomial.eval_X]
    simp only [x₀,Matrix.one_apply,e.injective.eq_iff]
  have hB (i : H) : (B i).det ≠ 0 := by
    intro he
    have h := hEval x₀ i
    rw [he,map_zero,hOne,Matrix.det_one] at h
    exact zero_ne_one h
  let P := Q * ∏ i, (B i).det
  have hP : P ≠ 0 := mul_ne_zero hQ (Finset.prod_ne_zero_iff.mpr (fun i _ => hB i))
  obtain ⟨x,hx⟩ : ∃ x : Xs → ℂ, eval x P ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun x => (h x).trans (map_zero _).symm)
  have hx' : eval x Q ≠ 0 ∧ ∀ i, ((B i).map (eval x)).det ≠ 0 := by
    simpa only [P,map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,Finset.mem_univ,
      true_implies,hEval] using hx
  let A (i : H) : Matrix (Fin E) (Fin f) ℂ := fun r j => x (i,r,j)
  refine ⟨A,fun i => ?_,hx'.1⟩
  have hSub : (A i).submatrix e id = (B i).map (eval x) := by
    ext r j
    change x (i,e r,j) = eval x (X (i,e r,j))
    exact (MvPolynomial.eval_X _).symm
  have hu : IsUnit ((B i).map (eval x)) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (hx'.2 i))
  intro u v h
  apply Matrix.mulVec_injective_iff_isUnit.mpr hu
  rw [← hSub]
  funext j
  exact congrFun h (e j)

/-- Every nonzero normal-frame test pulls back to an explicit nonzero
retained-cell condition. A physical hU proof now needs only to hit that
condition on the genuine record it already constructs. -/
theorem higher_retained_schubert_reach1139
    {H I J : Type} [Fintype H] [Fintype I] [Fintype J] {E f L : ℕ}
    (hEF : L+f=E) (hRoom : 2*Fintype.card H+E < L+L)
    (hL : Fintype.card J + Fintype.card I + 2*(Fintype.card H-1) = L)
    (Q : MvPolynomial (H × Fin E × Fin f) ℂ) (hQ : Q ≠ 0) :
    ∃ P : MvPolynomial (HigherRetainedRecordCells H I J × Fin E) ℂ, P ≠ 0 ∧
      ∀ z : HigherRetainedRecordCells H I J × Fin E → ℂ, eval z P ≠ 0 →
        ∃ N : H → Matrix (Fin E) (Fin f) ℂ,
          eval (fun t => N t.1 t.2.1 t.2.2) Q ≠ 0 ∧
          ∀ i, LinearMap.range (N i).mulVecLin =
            LinearMap.ker (higherRetainedRows (fun x j => z (x,j)) i).mulVecLin := by
  obtain ⟨A,hA,hQA⟩ := higher_full_normal_frames_hit1139 (by omega : f ≤ E) Q hQ
  exact higher_retained_schubert_polynomial1139 A hA hEF hRoom hL Q hQA

#print axioms higher_retained_schubert_reach1139
end RectangularH3.LowDeficit
