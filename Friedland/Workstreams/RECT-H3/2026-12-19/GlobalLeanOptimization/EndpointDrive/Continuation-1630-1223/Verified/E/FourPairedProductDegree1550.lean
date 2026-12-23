import FourPairedDiagDegree1550
namespace RectangularH3.Four.V24
open Matrix Polynomial
open scoped BigOperators Matrix Polynomial
noncomputable section

/-- Actual factored repeated-root M0 has the exact original column
degrees, constant identity and a nonzero scaled shift leading column.
This supplies the real carry proof without assuming sparse intermediate
coefficients (the ordinary single-root M is not substituted). -/
theorem paired_product_leading1550 {l q v:ℕ} (hq:0<q)
    (π:Equiv.Perm (Fin l)) (β:Fin l→ℂ) (hβ:∀j,β j≠0)
    (tL:Fin l→Fin (q-1)→ℂ)
    (tR:∀j:Fin l,Fin (if j.val<l-v then 0 else 1)→ℂ)
    (htL:∀j i,tL j i≠0) (htR:∀j i,tR j i≠0) :
    let αL:=pairedDiagNormalize1550 tL
    let αR:=pairedDiagNormalize1550 tR
    let M:=pairedDiag1550 tL αL*cyclicPolyMatrix1338 π β (fun _=>1)*pairedDiag1550 tR αR
    let γ:=fun j=>αL (π j)*β j*αR j
    (∀j,γ j≠0) ∧
    (∀i j,natDegree (M i j)≤carryDegrees1338 l q v j) ∧
    (∀i j,(M i j).coeff (carryDegrees1338 l q v j)=if i=π j then γ j else 0) ∧
    (∀i j,(M i j).coeff 0=if i=j then 1 else 0) := by
  classical
  dsimp only
  let αL:=pairedDiagNormalize1550 tL
  let αR:=pairedDiagNormalize1550 tR
  let L:=pairedDiagScalar1550 tL αL
  let R:=pairedDiagScalar1550 tR αR
  let M:=pairedDiag1550 tL αL*cyclicPolyMatrix1338 π β (fun _=>1)*pairedDiag1550 tR αR
  let γ:=fun j=>αL (π j)*β j*αR j
  have hL:=paired_diag_normalize1550 tL htL
  have hR:=paired_diag_normalize1550 tR htR
  have hLd:=paired_diag_scalar_degree1550 tL αL (fun j=>(hL j).1)
  have hRd:=paired_diag_scalar_degree1550 tR αR (fun j=>(hR j).1)
  let A (i j:Fin l):ℂ[X]:=if i=j then L i*R j else 0
  let B (i j:Fin l):ℂ[X]:=if i=π j then L i*(C (β j)*X)*R j else 0
  have hRead (i j:Fin l):M i j=A i j+B i j:=by
    unfold M pairedDiag1550
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    simp only [cyclicPolyMatrix1338,Matrix.add_apply,Matrix.of_apply,pow_one,Matrix.one_apply]
    unfold A B L R pairedDiagScalar1550
    split_ifs <;> ring
  have hAd (i j:Fin l):natDegree (A i j)<carryDegrees1338 l q v j := by
    unfold A
    split_ifs with he
    · have h:=natDegree_mul_le (p:=L i) (q:=R j)
      rw [(hLd i).2.1,(hRd j).2.1] at h
      unfold carryDegrees1338
      split_ifs at h ⊢ <;> omega
    · simp [natDegree_zero,carryDegrees_pos1338 hq]
  have hBd (i j:Fin l) (he:i=π j):natDegree (B i j)=carryDegrees1338 l q v j := by
    unfold B
    rw [if_pos he,natDegree_mul (mul_ne_zero (hLd i).1
      (mul_ne_zero (C_ne_zero.mpr (hβ j)) X_ne_zero)) (hRd j).1,
      natDegree_mul (hLd i).1 (mul_ne_zero (C_ne_zero.mpr (hβ j)) X_ne_zero),
      natDegree_C_mul_X _ (hβ j),(hLd i).2.1,(hRd j).2.1]
    unfold carryDegrees1338
    split_ifs <;> omega
  have hBl (i j:Fin l) (he:i=π j):leadingCoeff (B i j)=γ j := by
    unfold B γ
    rw [if_pos he,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C_mul_X,(hLd i).2.2,(hRd j).2.2,he]
  change (∀j,γ j≠0) ∧ (∀i j,natDegree (M i j)≤_) ∧
    (∀i j,(M i j).coeff _=if i=π j then γ j else 0) ∧
    (∀i j,(M i j).coeff 0=if i=j then 1 else 0)
  refine ⟨fun j=>mul_ne_zero (mul_ne_zero (hL (π j)).1 (hβ j)) (hR j).1,?_,?_,?_⟩
  · intro i j
    rw [hRead]
    apply natDegree_add_le_of_degree_le (hAd i j).le
    by_cases he:i=π j
    · exact (hBd i j he).le
    · simp [B,he]
  · intro i j
    rw [hRead,coeff_add,coeff_eq_zero_of_natDegree_lt (hAd i j),zero_add]
    by_cases he:i=π j
    · rw [if_pos he,←hBd i j he,coeff_natDegree,hBl i j he]
    · simp [B,he]
  · intro i j
    rw [hRead,coeff_add]
    have hB0:(B i j).coeff 0=0 := by
      unfold B
      split_ifs <;> simp [mul_coeff_zero]
    rw [hB0,add_zero]
    unfold A
    split_ifs
    · rw [mul_coeff_zero]
      change (pairedDiagScalar1550 tL (pairedDiagNormalize1550 tL) i).coeff 0 *
        (pairedDiagScalar1550 tR (pairedDiagNormalize1550 tR) j).coeff 0=1
      rw [(hL i).2,(hR j).2,mul_one]
    · simp

#print axioms paired_product_leading1550
end
end RectangularH3.Four.V24
