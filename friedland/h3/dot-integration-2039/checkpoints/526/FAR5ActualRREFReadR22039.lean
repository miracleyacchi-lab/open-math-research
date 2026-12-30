import FAR5PivotKernelFromInverseV22039

open Matrix
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {I N F : Type*} [Fintype I] [Fintype N] [Fintype F] [DecidableEq F] [DecidableEq I]

/-- A single actual full row-reduction product proves both the pivot
inverse and every free-coordinate chart entry. This reuses the same
certified RREF, rather than checking inverse and kernel products again. -/
theorem pivotInverse_of_actualRREF (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K) (R:Matrix I N K)
    (product:C*A=R) (pivot:∀i j,R i (e (.inl j))=if i=j then 1 else 0) :
    C*pivotBlock A e=1 := by
  ext i j
  have he:=congrFun (congrFun product i) (e (.inl j))
  change (C*pivotBlock A e) i j=R i (e (.inl j)) at he
  rw [he,pivot]
  exact (Matrix.one_apply _ _).symm

theorem freeProduct_of_actualRREF (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K) (R:Matrix I N K)
    (product:C*A=R) : C*freeBlock A e=R.submatrix id (fun j=>e (.inr j)) := by
  ext i j
  exact congrFun (congrFun product i) (e (.inr j))

/-- Exact old normalized RREF free-coordinate chart read. In each free
row it is the identity, and in each actual pivot row it is the negative
RREF entry at the selected free column. No new basis or determinant. -/
theorem kernelChart_of_actualRREF (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K) (R:Matrix I N K)
    (product:C*A=R) :
    kernelChart A e C = fun n j=>Sum.elim (fun i=>-R i (e (.inr j)))
      (fun k=>if k=j then 1 else 0) (e.symm n) := by
  unfold kernelChart
  rw [freeProduct_of_actualRREF A e C R product]
  rfl

/-- Verify the old supplied literal kernel table using exactly the
recorded original pivot and free row labels. The two row tests are
linear-size read identities, not a second matrix rank computation. -/
theorem kernelChart_eq_table (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K)
    (R:Matrix I N K) (B:Matrix N F K) (product:C*A=R)
    (pivot:∀i j,B (e (.inl i)) j=-R i (e (.inr j)))
    (free:∀i j,B (e (.inr i)) j=if i=j then 1 else 0) :
    kernelChart A e C=B := by
  rw [kernelChart_of_actualRREF A e C R product]
  ext n j
  cases h:e.symm n with
  | inl i =>
    have eq:e (.inl i)=n:=by rw [←h,Equiv.apply_symm_apply]
    change -R i (e (.inr j))=B n j
    exact (pivot i j).symm.trans (congrArg (fun v=>B v j) eq)
  | inr i =>
    have eq:e (.inr i)=n:=by rw [←h,Equiv.apply_symm_apply]
    change (if i=j then 1 else 0)=B n j
    exact (free i j).symm.trans (congrArg (fun v=>B v j) eq)

#print axioms pivotInverse_of_actualRREF
#print axioms kernelChart_eq_table
end
end FACombo.R5
