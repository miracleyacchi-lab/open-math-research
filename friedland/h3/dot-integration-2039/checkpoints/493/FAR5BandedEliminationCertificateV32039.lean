import Mathlib.LinearAlgebra.Matrix.ToLin
import Lean.Elab.Tactic.Omega

open Matrix
open scoped BigOperators
namespace FACombo.R5
noncomputable section
variable {K : Type*} [Field K]
variable {m n : ℕ}

/-- A banded elimination certificate for the literal original field
matrix. Each pivot is certified from original rows and strictly earlier
pivot-stage rows, restricted to a true coordinate window. It suffices
that all contributing original/earlier rows are zero outside that
window. The local coefficient identity can be checked a whole stage at
a time by the accepted packed finite-field product helper. No dense
inverse of the final large coupling is needed. -/
structure BandedPivotCertificate (A:Matrix (Fin m) (Fin n) K) where
  U : Matrix (Fin n) (Fin n) K
  stage : Fin n→ℕ
  width : Fin n→ℕ
  origCount : Fin n→ℕ
  priorCount : Fin n→ℕ
  window : ∀i,Fin (width i)↪Fin n
  original : ∀i,Fin (origCount i)→Fin m
  earlier : ∀i,Fin (priorCount i)→Fin n
  earlierStage : ∀i j,stage (earlier i j)<stage i
  originalCoeff : ∀i,Fin (origCount i)→K
  earlierCoeff : ∀i,Fin (priorCount i)→K
  localEq : ∀i j,U i (window i j)=
    (∑v,originalCoeff i v*A (original i v) (window i j))+
    (∑v,earlierCoeff i v*U (earlier i v) (window i j))
  outsideU : ∀i j,j∉Set.range (window i)→U i j=0
  outsideOriginal : ∀i v j,j∉Set.range (window i)→A (original i v) j=0
  outsideEarlier : ∀i v j,j∉Set.range (window i)→U (earlier i v) j=0
  diagonal : ∀i,U i i=1
  triangular : ∀i j,j.val<i.val→U i j=0

namespace BandedPivotCertificate
variable {A:Matrix (Fin m) (Fin n) K} (C : BandedPivotCertificate A)

theorem fullEq (i j:Fin n) : C.U i j=
    (∑v,C.originalCoeff i v*A (C.original i v) j)+
    (∑v,C.earlierCoeff i v*C.U (C.earlier i v) j) := by
  classical
  by_cases h:j∈Set.range (C.window i)
  · obtain ⟨t,rfl⟩:=h
    exact C.localEq i t
  · rw [C.outsideU i j h]
    have h1 : (∑v,C.originalCoeff i v*A (C.original i v) j)=0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [C.outsideOriginal i v j h,mul_zero]
    have h2 : (∑v,C.earlierCoeff i v*C.U (C.earlier i v) j)=0 := by
      apply Finset.sum_eq_zero
      intro v _
      rw [C.outsideEarlier i v j h,mul_zero]
    rw [h1,h2,add_zero]

/-- Every actual normalized pivot equation kills every solution of the
original matrix, by induction on its genuine elimination stage. -/
theorem pivotKills (x:Fin n→K) (hx:A.mulVec x=0) (i:Fin n) : C.U.mulVec x i=0 := by
  classical
  have induct : ∀s:ℕ,∀v:Fin n,C.stage v=s→C.U.mulVec x v=0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro v hv
      have hold (j:Fin (C.priorCount v)) : C.U.mulVec x (C.earlier v j)=0 :=
        ih (C.stage (C.earlier v j)) (hv ▸ C.earlierStage v j) _ rfl
      change (∑j:Fin n,C.U v j*x j)=0
      simp_rw [C.fullEq v,add_mul,Finset.sum_mul]
      rw [Finset.sum_add_distrib,Finset.sum_comm]
      have h1 : (∑z:Fin (C.origCount v),∑j:Fin n,C.originalCoeff v z*A (C.original v z) j*x j)=0 := by
        apply Finset.sum_eq_zero
        intro z _
        simp_rw [mul_assoc,←Finset.mul_sum]
        have h:=congrFun hx (C.original v z)
        change (∑j:Fin n,A (C.original v z) j*x j)=0 at h
        rw [h,mul_zero]
      have h2 : (∑j:Fin n,∑z:Fin (C.priorCount v),C.earlierCoeff v z*C.U (C.earlier v z) j*x j)=0 := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro z _
        simp_rw [mul_assoc,←Finset.mul_sum]
        have h:=hold z
        change (∑j:Fin n,C.U (C.earlier v z) j*x j)=0 at h
        rw [h,mul_zero]
      rw [h1,h2,add_zero]
  exact induct (C.stage i) i rfl

/- Upper triangular unit pivots kill only zero, regardless of their
stage ordering. Every column has its actual private pivot by the
literal `U : Fin n × Fin n` indexing. -/
include C in
theorem zero (x:Fin n→K) (hx:A.mulVec x=0) : x=0 := by
  classical
  have rev : ∀s:ℕ,∀i:Fin n,n-i.val=s→x i=0 := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro i hi
      have h:=C.pivotKills x hx i
      change (∑j:Fin n,C.U i j*x j)=0 at h
      rw [Finset.sum_eq_single i] at h
      · rw [C.diagonal,one_mul] at h
        exact h
      · intro j _ ne
        by_cases h:j.val<i.val
        · rw [C.triangular i j h,zero_mul]
        · have hlt:i.val<j.val := by
            have hne : i.val≠j.val := fun z=>ne (Fin.ext z.symm)
            omega
          have hless : n-j.val<s := by have hj:=j.isLt;omega
          rw [ih (n-j.val) hless j rfl,mul_zero]
      · simp
  funext i
  exact rev (n-i.val) i rfl

include C in
theorem injective : Function.Injective A.mulVec := by
  intro x y eq
  have h : A.mulVec (x-y)=0 := by rw [Matrix.mulVec_sub,eq,sub_self]
  exact sub_eq_zero.mp (C.zero (x-y) h)

#print axioms fullEq
#print axioms pivotKills
#print axioms zero
#print axioms injective
end BandedPivotCertificate
end
end FACombo.R5
