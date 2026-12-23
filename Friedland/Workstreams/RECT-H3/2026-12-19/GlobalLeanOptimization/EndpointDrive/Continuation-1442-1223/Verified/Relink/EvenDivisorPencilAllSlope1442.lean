import EvenDivisorPencilCoeff1405
namespace RectangularH3.EvenDivisor
open Matrix
open scoped BigOperators Matrix
noncomputable section

/-- Evaluation of the polynomial-coefficient action at one slope.
Both endpoint rows are retained. This is the actual matrix action,
not a separately chosen linear map. -/
theorem pencilCoeff_eval1442 {k : ℕ}
    (P Q:Matrix (Fin k) (Fin (k+1)) ℂ)
    (x:Fin k×Fin (k+1)→ℂ) (t:ℂ) (i:Fin k) :
    (∑ r:Fin (k+1),t^r.val*(pencilCoeff1405 P Q*ᵥx) (r,i)) =
      (P*ᵥ(fun j=>∑ r:Fin k,t^r.val*x (r,j))) i +
      t*(Q*ᵥ(fun j=>∑ r:Fin k,t^r.val*x (r,j))) i := by
  let v (r:Fin k) : Fin (k+1)→ℂ := fun j=>x (r,j)
  have hP :
      (∑ r:Fin (k+1),t^r.val*(P*ᵥpencilCoeffBlock1405 x r.val) i) =
      ∑ r:Fin k,t^r.val*(P*ᵥv r) i := by
    rw [Fin.sum_univ_castSucc]
    have hlast : pencilCoeffBlock1405 x (Fin.last k).val=0 := by
      funext j
      simp [pencilCoeffBlock1405]
    rw [hlast,Matrix.mulVec_zero,Pi.zero_apply,mul_zero,add_zero]
    apply Finset.sum_congr rfl
    intro r _
    have hv : pencilCoeffBlock1405 x r.val=v r := by
      funext j
      simp [pencilCoeffBlock1405,r.isLt,v]
    rw [show (Fin.castSucc r).val=r.val from rfl,hv]
  have hQ :
      (∑ r:Fin (k+1),t^r.val*(if r.val=0 then 0 else (Q*ᵥpencilCoeffBlock1405 x (r.val-1)) i)) =
      t*∑ r:Fin k,t^r.val*(Q*ᵥv r) i := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero,if_true,mul_zero,zero_add]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    have hv : pencilCoeffBlock1405 x r.val=v r := by
      funext j
      simp [pencilCoeffBlock1405,r.isLt,v]
    simp only [Fin.val_succ,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,hv,pow_succ]
    ring
  have hsum (A:Matrix (Fin k) (Fin (k+1)) ℂ) :
      (∑ r:Fin k,t^r.val*(A*ᵥv r) i) =
      (A*ᵥ(fun j=>∑ r:Fin k,t^r.val*x (r,j))) i := by
    simp only [Matrix.mulVec,dotProduct,v,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp_rw [pencilCoeff_row1405,mul_add,Finset.sum_add_distrib]
  rw [hP,hQ,hsum,hsum]

/-- Nonzero polynomial-coefficient determinant implies surjectivity at
every finite slope and at infinity. No finite sampling of slopes is
used. -/
theorem pencilCoeff_all_slope1442 {k : ℕ} (hk:0<k)
    (P Q:Matrix (Fin k) (Fin (k+1)) ℂ)
    (hS:Function.Surjective (pencilCoeff1405 P Q).mulVec) :
    Function.Surjective Q.mulVec ∧
    ∀ t:ℂ, Function.Surjective (P+t • Q).mulVec := by
  classical
  constructor
  · intro y
    obtain ⟨x,hx⟩:=hS (fun r=>if r.1=Fin.last k then y r.2 else 0)
    refine ⟨pencilCoeffBlock1405 x (k-1),?_⟩
    funext i
    have hz : pencilCoeffBlock1405 x k=0 := by funext j;simp [pencilCoeffBlock1405]
    have hh:=congrFun hx (Fin.last k,i)
    rw [pencilCoeff_row1405] at hh
    simp only [Fin.val_last,hz,Matrix.mulVec_zero,Pi.zero_apply,zero_add,
      if_neg (Nat.ne_of_gt hk)] at hh
    exact hh
  · intro t y
    obtain ⟨x,hx⟩:=hS (fun r=>if r.1=0 then y r.2 else 0)
    refine ⟨fun j=>∑ r:Fin k,t^r.val*x (r,j),?_⟩
    funext i
    have h:=pencilCoeff_eval1442 P Q x t i
    have hh (r:Fin (k+1)) : (pencilCoeff1405 P Q*ᵥx) (r,i)=if r=0 then y i else 0:=congrFun hx (r,i)
    simp_rw [hh] at h
    rw [Finset.sum_eq_single 0] at h
    · rw [Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      simpa using h.symm
    · intro r _ hr
      simp [hr]
    · simp

#print axioms pencilCoeff_eval1442
#print axioms pencilCoeff_all_slope1442
end
end RectangularH3.EvenDivisor
