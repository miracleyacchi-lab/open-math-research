import Mathlib.LinearAlgebra.Matrix.ToLin

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {I N F R : Type*} [Fintype I] [Fintype N] [Fintype F] [Fintype R]
  [DecidableEq I] [DecidableEq F]

/-- A literal coordinate split, with pivot equations selected from the
actual row matrix. No generic kernel dimension or independently chosen
projection is assumed. -/
def pivotBlock (A:Matrix I N K) (e:I⊕F≃N) : Matrix I I K := A.submatrix id (fun i=>e (.inl i))
def freeBlock (A:Matrix I N K) (e:I⊕F≃N) : Matrix I F K := A.submatrix id (fun j=>e (.inr j))

def kernelChart (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K) : Matrix N F K :=
  fun n j=>Sum.elim (fun i=>-(C*freeBlock A e) i j) (fun k=>if k=j then 1 else 0) (e.symm n)

/-- Any actual vector killed by the selected *true rows* belongs to the
literal pivot/free chart computed from a left inverse of the actual
pivot square. We do not need to verify that unused original equations
kill every chart vector. Thus rank-kernel certificates can use a
containing subspace, reducing the number of modular checks. -/
theorem kernelChart_cover (A:Matrix I N K) (e:I⊕F≃N) (C:Matrix I I K)
    (inv:C*pivotBlock A e=1) (x:N→K) (hx:A.mulVec x=0) :
    (kernelChart A e C).mulVec (fun j=>x (e (.inr j)))=x := by
  classical
  let xp : I→K := fun i=>x (e (.inl i))
  let xf : F→K := fun j=>x (e (.inr j))
  have eq : (pivotBlock A e).mulVec xp+(freeBlock A e).mulVec xf=0 := by
    funext i
    have hi:=congrFun hx i
    change (∑n:N,A i n*x n)=0 at hi
    have h := Equiv.sum_comp e (fun n=>A i n*x n)
    rw [Fintype.sum_sum_type] at h
    change (∑j:I,A i (e (.inl j))*xp j)+(∑j:F,A i (e (.inr j))*xf j)=0
    exact h.trans hi
  have solve : xp+(C*freeBlock A e).mulVec xf=0 := by
    have h:=congrArg C.mulVec eq
    rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,inv,Matrix.one_mulVec,Matrix.mulVec_zero] at h
    exact h
  have read (i:I) : -((C*freeBlock A e).mulVec xf i)=xp i := by
    have h:=congrFun solve i
    change xp i+(C*freeBlock A e).mulVec xf i=0 at h
    exact (eq_neg_of_add_eq_zero_left h).symm
  funext n
  rcases h:e.symm n with i|j
  · have hn : e (.inl i)=n := by rw [←h,Equiv.apply_symm_apply]
    change (∑q:F,kernelChart A e C n q*xf q)=x n
    have hK (q:F):kernelChart A e C n q=-(C*freeBlock A e) i q := by simp only [kernelChart,h,Sum.elim_inl]
    simp only [hK,neg_mul,Finset.sum_neg_distrib]
    rw [←show ((C*freeBlock A e).mulVec xf i)=∑q:F,(C*freeBlock A e) i q*xf q from rfl,read]
    exact congrArg x hn
  · have hn : e (.inr j)=n := by rw [←h,Equiv.apply_symm_apply]
    change (∑q:F,kernelChart A e C n q*xf q)=x n
    have hK (q:F):kernelChart A e C n q=if j=q then 1 else 0 := by simp only [kernelChart,h,Sum.elim_inr]
    simp [hK,xf,hn]

/- Actual original rows can be reduced to any genuine row selection;
only inversion of its pivot square is needed to cover all original
annihilator vectors. -/
omit [Fintype R] in
theorem kernelChart_selected_cover (A:Matrix R N K) (sel:I↪R) (e:I⊕F≃N)
    (C:Matrix I I K) (inv:C*pivotBlock (A.submatrix sel id) e=1)
    (x:N→K) (hx:A.mulVec x=0) :
    (kernelChart (A.submatrix sel id) e C).mulVec (fun j=>x (e (.inr j)))=x := by
  apply kernelChart_cover _ _ _ inv x
  funext i
  exact congrFun hx (sel i)

#print axioms kernelChart_cover
#print axioms kernelChart_selected_cover
end
end FACombo.R5
