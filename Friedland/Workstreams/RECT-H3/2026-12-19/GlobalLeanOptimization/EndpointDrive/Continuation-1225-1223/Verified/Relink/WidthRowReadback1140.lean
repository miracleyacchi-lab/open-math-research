import GridBase
namespace RectangularH3.WidthStep
open scoped BigOperators

variable {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]

def addSlope1140 {B : Type*} (u : B→ℂ) (s : ℂ) : (B⊕Fin 2)→ℂ :=
  Sum.elim u (fun j=>if j=0 then 1 else s)

def form1140 (Q : (B⊕Fin 2)→(C⊕Fin 2)→ℂ) (u : (B⊕Fin 2)→ℂ) (v : (C⊕Fin 2)→ℂ) : ℂ :=
  ∑ j, ∑ k, u j*v k*Q j k

/-- V24 (2), literally with the old space erased. Taking the difference
of both new centres is justified by the two genuine own arm vanishings;
the surviving coefficients are the last corner and the two strips. -/
theorem foreign_read1140 (Q : (B⊕Fin 2)→(C⊕Fin 2)→ℂ)
    (u u' : B→ℂ) (v v' : C→ℂ) (s t : ℂ)
    (hOld : ∀ j k,Q (.inl j) (.inl k)=0)
    (hY : ∀ j, ∑ k, addSlope1140 v s k * Q j k=0)
    (hZ : ∀ k, ∑ j, addSlope1140 u s j * Q j k=0) :
    form1140 Q (addSlope1140 u' t) (addSlope1140 v' t) =
      (t-s)*(∑ j,(u' j-u j)*Q (.inl j) (.inr 1)) +
      (t-s)*(∑ k,(v' k-v k)*Q (.inr 1) (.inl k)) +
      (t-s)^2 * Q (.inr 1) (.inr 1) := by
  let y:=addSlope1140 u s
  let z:=addSlope1140 v s
  let y':=addSlope1140 u' t
  let z':=addSlope1140 v' t
  have h1 (x : (B⊕Fin 2)→ℂ) : form1140 Q x z=0 := by
    unfold form1140
    simp_rw [mul_assoc,←Finset.mul_sum]
    simp [z,hY]
  have h2 (x : (C⊕Fin 2)→ℂ) : form1140 Q y x=0 := by
    unfold form1140
    rw [Finset.sum_comm]
    have hs (j : B⊕Fin 2) (k : C⊕Fin 2) : y j*x k*Q j k=x k*(y j*Q j k) := by ring
    simp_rw [hs,←Finset.mul_sum]
    simp [y,hZ]
  have hdiff : form1140 Q (y'-y) (z'-z) =
      form1140 Q y' z'-form1140 Q y z'-form1140 Q y' z+form1140 Q y z := by
    unfold form1140
    calc
      _ = ∑ j, ∑ k, (y' j*z' k*Q j k-y j*z' k*Q j k-y' j*z k*Q j k+y j*z k*Q j k) := by
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro k _
        simp only [Pi.sub_apply]
        ring
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  rw [h1,h1,h2,sub_zero,sub_zero,add_zero] at hdiff
  change form1140 Q y' z' = _
  rw [←hdiff]
  unfold form1140
  simp only [Fintype.sum_sum_type,Pi.sub_apply,y,z,y',z',addSlope1140,
    Sum.elim_inl,Sum.elim_inr,hOld,mul_zero,Finset.sum_const_zero,zero_add]
  simp [Fin.sum_univ_two]
  have hB : (∑ j,(u' j-u j)*(t-s)*Q (.inl j) (.inr 1)) =
      (t-s)*(∑ j,(u' j-u j)*Q (.inl j) (.inr 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hC : (∑ k,(t-s)*(v' k-v k)*Q (.inr 1) (.inl k)) =
      (t-s)*(∑ k,(v' k-v k)*Q (.inr 1) (.inl k)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [hB,hC]
  ring

/-- If the last corner and the second strip components are zero, the
genuine own-arm vanishings force the entire row to be zero, including
the first three corner components. -/
theorem row_zero_of_residual1140 (Q : (B⊕Fin 2)→(C⊕Fin 2)→ℂ)
    (u : B→ℂ) (v : C→ℂ) (s : ℂ)
    (hOld : ∀ j k,Q (.inl j) (.inl k)=0)
    (hY : ∀ j, ∑ k, addSlope1140 v s k * Q j k=0)
    (hZ : ∀ k, ∑ j, addSlope1140 u s j * Q j k=0)
    (hB : ∀ j,Q (.inl j) (.inr 1)=0)
    (hC : ∀ k,Q (.inr 1) (.inl k)=0)
    (hK : Q (.inr 1) (.inr 1)=0) :
    ∀ j k,Q j k=0 := by
  have hB0 (b : B) : Q (.inl b) (.inr 0)=0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,addSlope1140,hOld,hB] using hY (.inl b)
  have hC0 (c : C) : Q (.inr 0) (.inl c)=0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,addSlope1140,hOld,hC] using hZ (.inl c)
  have h10 : Q (.inr 1) (.inr 0)=0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,addSlope1140,hC,hK] using hY (.inr 1)
  have h01 : Q (.inr 0) (.inr 1)=0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,addSlope1140,hB,hK] using hZ (.inr 1)
  have h00 : Q (.inr 0) (.inr 0)=0 := by
    simpa [Fintype.sum_sum_type,Fin.sum_univ_two,addSlope1140,hC0,h01] using hY (.inr 0)
  intro j k
  rcases j with j|j <;> rcases k with k|k
  · exact hOld _ _
  · fin_cases k <;> first | exact hB0 _ | exact hB _
  · fin_cases j <;> first | exact hC0 _ | exact hC _
  · fin_cases j <;> fin_cases k <;> first | exact h00 | exact h01 | exact h10 | exact hK

#print axioms foreign_read1140
#print axioms row_zero_of_residual1140
end RectangularH3.WidthStep
