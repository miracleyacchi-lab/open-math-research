import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! An explicit shared specialization of the BOUNDARY 3D marked pair
residual problem. The first-index space has four distinguished basis
vectors and arbitrarily many tail basis vectors. We avoid separate
rational maps to prove the two necessary nonproportionalities. -/
namespace RectangularH3.OddBoundary139

abbrev Col (I : Type*) := Fin 4 ⊕ I

/-- A sparse first marking vector with either one basis vector or a sum
of two basis vectors. -/
private def firstEval {I : Type*} (f : Col I → ℂ) : Col I ⊕ (Col I × Col I) → ℂ :=
  Sum.elim f fun p => f p.1+f p.2

/-- The normalized third component of each second vector is 1; both its
first and second components are the displayed coefficient. -/
private def headMark {I : Type*} (j : Fin 4) : (Col I ⊕ (Col I × Col I)) × ℂ :=
  if j=0 then (.inl (.inl 2),0) else if j=1 then (.inl (.inl 3),0)
  else if j=2 then (.inr (.inl 3,.inl 0),1) else (.inr (.inl 2,.inl 1),1)

/-- Scalar pair conditions for either of the two first marked residuals.
The two outside marks for every tail direction are evaluated at the same
first vector but different genuine normalized second vectors. -/
def MarkedTests {I : Type*} (A B : Col I → ℂ) : Prop :=
  (∀ j : Fin 4, let p := headMark (I:=I) j;
    p.2*firstEval A p.1 + firstEval B p.1=0) ∧
  (∀ k : I, B (.inr k)=0 ∧ A (.inr k)+B (.inr k)=0)

private theorem tests_iff {I : Type*} {A B : Col I → ℂ} : MarkedTests A B ↔
    B (.inl 2)=0 ∧ B (.inl 3)=0 ∧
    (A (.inl 3)+A (.inl 0))+(B (.inl 3)+B (.inl 0))=0 ∧
    (A (.inl 2)+A (.inl 1))+(B (.inl 2)+B (.inl 1))=0 ∧
    (∀ k : I, B (.inr k)=0 ∧ A (.inr k)+B (.inr k)=0) := by
  unfold MarkedTests
  rw [Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ,Fin.forall_fin_succ]
  simp [headMark,firstEval,and_assoc]

private def delta {I : Type*} (i : Fin 4) (z : ℂ) : Col I → ℂ :=
  Sum.elim (fun j => if j=i then z else 0) (fun _ => 0)

/-- The left residual `(0,A,B)` has its own first-index zero conditions,
and is precisely a one-dimensional solution, with free coordinate A(e₂). -/
theorem left_line_exact {I : Type*} {A B : Col I → ℂ}
    (a0 : A (.inl 0)=0) (a1 : A (.inl 1)=0) (b0 : B (.inl 0)=0) :
    MarkedTests A B ↔ A=delta 2 (A (.inl 2)) ∧ B=delta 1 (-A (.inl 2)) := by
  rw [tests_iff]
  constructor
  · rintro ⟨b2,b3,h3,h2,tail⟩
    have a3 : A (.inl 3)=0 := by simpa [a0,b0,b3] using h3
    have b1 : B (.inl 1) = -A (.inl 2) := by
      rw [a1,b2,add_zero,zero_add] at h2
      linear_combination h2
    constructor <;> funext j <;> cases j with
    | inl j => fin_cases j <;> simp_all [delta]
    | inr j =>
      have hj := tail j
      simp_all [delta]
  · rintro ⟨hA,hB⟩
    have h3 : A (.inl 3)=0 := by simpa [delta] using congrFun hA (.inl 3)
    have ht (j : I) : A (.inr j)=0 := by simpa [delta] using congrFun hA (.inr j)
    simp [hB,a0,a1,h3,ht,delta]

/-- The right residual `(C,0,D)` has the same marking data, but the other
own first-index condition. Its free coordinate is C(e₃). -/
theorem right_line_exact {I : Type*} {C D : Col I → ℂ}
    (c0 : C (.inl 0)=0) (c1 : C (.inl 1)=0) (d1 : D (.inl 1)=0) :
    MarkedTests C D ↔ C=delta 3 (C (.inl 3)) ∧ D=delta 0 (-C (.inl 3)) := by
  rw [tests_iff]
  constructor
  · rintro ⟨d2,d3,h3,h2,tail⟩
    have c2 : C (.inl 2)=0 := by simpa [c1,d1,d2] using h2
    have d0 : D (.inl 0) = -C (.inl 3) := by
      rw [c0,d3,add_zero,zero_add] at h3
      linear_combination h3
    constructor <;> funext j <;> cases j with
    | inl j => fin_cases j <;> simp_all [delta]
    | inr j =>
      have hj := tail j
      simp_all [delta]
  · rintro ⟨hC,hD⟩
    have h2 : C (.inl 2)=0 := by simpa [delta] using congrFun hC (.inl 2)
    have ht (j : I) : C (.inr j)=0 := by simpa [delta] using congrFun hC (.inr j)
    simp [hD,c0,c1,h2,ht,delta]

/-- One common explicit witness for both marked residual tests. The left
and right forms have rank two, the two middle coefficients A,C are not
proportional, and A(x₃)=1 for x₃=e₂. -/
theorem common_marked_nonproportional (I : Type*) :
    ∃ (A B C D : Col I → ℂ),
      MarkedTests A B ∧ MarkedTests C D ∧
      A (.inl 0)=0 ∧ A (.inl 1)=0 ∧ B (.inl 0)=0 ∧
      C (.inl 0)=0 ∧ C (.inl 1)=0 ∧ D (.inl 1)=0 ∧
      A (.inl 2)=1 ∧ C (.inl 3)=1 ∧
      (∀ s : ℂ, B ≠ fun j => s*A j) ∧
      (∀ s : ℂ, D ≠ fun j => s*C j) ∧
      (∀ s : ℂ, C ≠ fun j => s*A j) := by
  refine ⟨delta 2 1,delta 1 (-1),delta 3 1,delta 0 (-1),?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [tests_iff,delta]
  · simp [tests_iff,delta]
  all_goals try simp [delta]
  · intro s h
    have he := congrFun h (.inl 1)
    simp at he
  · intro s h
    have he := congrFun h (.inl 0)
    simp at he
  · intro s h
    have he := congrFun h (.inl 3)
    simp at he

#print axioms left_line_exact
#print axioms right_line_exact
#print axioms common_marked_nonproportional
end RectangularH3.OddBoundary139
