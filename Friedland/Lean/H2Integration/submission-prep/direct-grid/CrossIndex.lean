import CrossCommutator

/-! Connect the commutator check directly to the original cross equation
indexing XE = I × (Fin 2 ⊕ Fin 2), XR = I × Fin 2 × Fin 2. -/
namespace ResearchVerification.Friedland.Submission.CrossCommutator
open Matrix
open scoped BigOperators
variable {I K : Type*} [Field K] [Fintype I] [DecidableEq I]

def rowScale (X : Matrix I I K) (y : I → Fin 2 → K) (d : Fin 2) :
    Matrix I I K := fun i j => X i j * y i d

def crossIndexed (Xb Xc : Matrix I I K) (y z : I → Fin 2 → K) :
    Matrix (I × (Fin 2 ⊕ Fin 2)) (I × Fin 2 × Fin 2) K :=
  fun (t,e) (i,u,v) => match e with
    | .inl j => if j=v then Xb t i*y t u else 0
    | .inr j => if j=u then Xc t i*z t v else 0

theorem action_left (Xb Xc : Matrix I I K) (y z : I → Fin 2 → K)
    (f : I × Fin 2 × Fin 2 → K) (t : I) (v : Fin 2) :
    (crossIndexed Xb Xc y z).mulVec f (t,.inl v) =
      (rowScale Xb y 0).mulVec (fun i => f (i,0,v)) t +
      (rowScale Xb y 1).mulVec (fun i => f (i,1,v)) t := by
  fin_cases v <;>
    simp [crossIndexed,rowScale,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      Fin.sum_univ_two,Finset.sum_add_distrib]

theorem action_right (Xb Xc : Matrix I I K) (y z : I → Fin 2 → K)
    (f : I × Fin 2 × Fin 2 → K) (t : I) (u : Fin 2) :
    (crossIndexed Xb Xc y z).mulVec f (t,.inr u) =
      (rowScale Xc z 0).mulVec (fun i => f (i,u,0)) t +
      (rowScale Xc z 1).mulVec (fun i => f (i,u,1)) t := by
  fin_cases u <;>
    simp [crossIndexed,rowScale,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      Fin.sum_univ_two,Finset.sum_add_distrib]

theorem indexed_kernel (Xb Xc : Matrix I I K) (y z : I → Fin 2 → K)
    (L M : Matrix I I K) (s t : K)
    (hL : L*(rowScale Xb y 0+s • rowScale Xb y 1)=1)
    (hM : M*(rowScale Xc z 0+t • rowScale Xc z 1)=1)
    (hcomm : ∀ v : I → K,
      ((L*rowScale Xb y 1*(M*rowScale Xc z 1))-
      (M*rowScale Xc z 1*(L*rowScale Xb y 1))).mulVec v=0 → v=0)
    (f : I × Fin 2 × Fin 2 → K)
    (hf : (crossIndexed Xb Xc y z).mulVec f=0) : f=0 := by
  have hb (v : Fin 2) : (rowScale Xb y 0).mulVec (fun i => f (i,0,v)) +
      (rowScale Xb y 1).mulVec (fun i => f (i,1,v)) = 0 := by
    funext i
    exact (action_left Xb Xc y z f i v).symm.trans (congrFun hf (i,.inl v))
  have hc (u : Fin 2) : (rowScale Xc z 0).mulVec (fun i => f (i,u,0)) +
      (rowScale Xc z 1).mulVec (fun i => f (i,u,1)) = 0 := by
    funext i
    exact (action_right Xb Xc y z f i u).symm.trans (congrFun hf (i,.inr u))
  obtain ⟨h00,h01,h10,h11⟩ := matrix_cross_kernel _ _ _ _ L M s t hL hM hcomm
    (fun i => f (i,0,0)) (fun i => f (i,0,1)) (fun i => f (i,1,0)) (fun i => f (i,1,1))
    (hb 0) (hb 1) (hc 0) (hc 1)
  funext p
  obtain ⟨i,u,v⟩ := p
  fin_cases u <;> fin_cases v
  · exact congrFun h00 i
  · exact congrFun h01 i
  · exact congrFun h10 i
  · exact congrFun h11 i

end ResearchVerification.Friedland.Submission.CrossCommutator
