import FBRoutedJointInjectiveV3

/- The actual roster uses private-left and shared-right sum types. Generic
   combinatorial wrapper; the physical mixed-cell rank premise is separate. -/
namespace RectangularH3.FBOriginalV24
open Matrix
open scoped BigOperators
variable {K I P S Q T : Type*} [CommRing K]
variable [Fintype I] [Fintype P] [Fintype S] [DecidableEq I] [DecidableEq Q]

/-- If unique private roster cells index the left summand and the actual
    shared-only evaluated owner columns are injective, the complete routed
    matrix is injective. -/
theorem routedJoint_private_shared_sum
    (idx : I→P⊕S→Q) (M : I→Matrix T (P⊕S) K)
    (privateUnique : ∀ i p j l, idx i (.inl p)=idx j l → (i,Sum.inl p)=(j,l))
    (shared : ∀ i,Function.Injective ((M i).submatrix id Sum.inr).mulVec) :
    Function.Injective (routedJoint idx M).mulVec := by
  apply routedJoint_injective idx M (fun _ l => ∃ p : P,l=.inl p)
  · intro i l hl j m eq
    rcases hl with ⟨p,rfl⟩
    exact (privateUnique i p j m eq.symm).symm
  · intro i w hp hw
    let wS : S→K := fun j=>w (.inr j)
    have h0 : ((M i).submatrix id Sum.inr).mulVec wS=0 := by
      funext t
      have h := congrFun hw t
      change (∑ l : P⊕S,M i t l*w l)=0 at h
      rw [Fintype.sum_sum_type] at h
      have hP : (∑ j : P,M i t (.inl j)*w (.inl j))=0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hp _ ⟨j,rfl⟩,mul_zero]
      rw [hP,zero_add] at h
      exact h
    have hS : wS=0 := shared i (h0.trans (Matrix.mulVec_zero _).symm)
    funext l
    rcases l with l|l
    · exact hp _ ⟨l,rfl⟩
    · exact congrFun hS l

#print axioms routedJoint_private_shared_sum
end RectangularH3.FBOriginalV24
