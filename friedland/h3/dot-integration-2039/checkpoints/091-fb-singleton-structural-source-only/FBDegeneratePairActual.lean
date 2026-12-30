import Mathlib.LinearAlgebra.Matrix.ToLin

/- Two structural ordered-pair cases do not require any modular inverse:
   a full free-source block, and a same physical one-column block. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K O U D P H : Type*} [Field K]
variable [Fintype O] [Fintype U] [Fintype D] [Fintype P] [Fintype H]

/-- If the true source free matrix is onto, the ambient augmented formula
    is onto independently of the receiver block or any correction ranks. -/
theorem augmented_source_onto (A:Matrix O U K) (B:Matrix P D K) (C:H→Matrix O D K)
    (onto:Function.Surjective A.mulVec) :
    ∀ R:Matrix O D K,∃ X:Matrix U D K,∃Y:Matrix O P K,∃l:H→K,
      A*X+Y*B+(∑h,l h•C h)=R := by
  classical
  intro R
  choose x hx using fun d:D=>onto (R.col d)
  let X:Matrix U D K:=fun u d=>x d u
  refine ⟨X,0,(fun _=>0),?_⟩
  have e:A*X=R:=by
    ext o d
    exact congrFun (hx d) o
  simp [e]

section Coordinate
variable {F A : Type*} [Fintype F] [DecidableEq A] [DecidableEq O]

omit [Fintype U] [Fintype D] [Fintype P] [Fintype H] in
/-- A genuine one-column source at y=1, with ordinary X factors placed
    on distinct free A-coordinate rows, has an onto free-source matrix.
    Free cells are not fictional tangent directions. -/
theorem singleton_free_source_coordinate (free:F↪A) (sel:O↪F) :
    let X:O→A→K:=fun o a=>if free (sel o)=a then 1 else 0
    let A0:Matrix O F K:=fun o f=>X o (free f)*1
    Function.Surjective A0.mulVec := by
  classical
  dsimp only
  intro z
  let v:F→K:=fun f=>∑ o:O,if sel o=f then z o else 0
  refine ⟨v,?_⟩
  funext o
  change (∑ f:F,((if free (sel o)=free f then 1 else 0)*1)*v f)=z o
  rw [Finset.sum_eq_single (sel o)]
  · simp only [if_pos rfl,one_mul,v]
    rw [Finset.sum_eq_single o]
    · simp
    · intro j _ hj
      have h:sel j≠sel o:=fun e=>hj (sel.injective e)
      simp [h]
    · simp
  · intro f _ hf
    have h:free (sel o)≠free f:=fun e=>hf ((free.injective e).symm)
    simp [h]
  · simp
end Coordinate

omit [Fintype U] [Fintype P] [Fintype H] in
/-- Same physical singleton B block: every ordinary A velocity is a real
    δ_label⊗e_A correction (with the true scalar y=1), so the ordinary
    corrections alone span the entire ambient local output. -/
theorem same_singleton_ordinary_basis_onto [DecidableEq O] [DecidableEq D]
    (R:Matrix O D K) :
    ∃l:O×D→K,∀ o d,
      (∑ j:O×D,l j*(if o=j.1 then 1 else 0)*(if d=j.2 then 1 else 0))=R o d := by
  classical
  refine ⟨fun j=>R j.1 j.2,?_⟩
  intro o d
  rw [Fintype.sum_prod_type,Finset.sum_eq_single o]
  · rw [Finset.sum_eq_single d]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

#print axioms augmented_source_onto
#print axioms singleton_free_source_coordinate
#print axioms same_singleton_ordinary_basis_onto
end RectangularH3.FBOriginalV24
