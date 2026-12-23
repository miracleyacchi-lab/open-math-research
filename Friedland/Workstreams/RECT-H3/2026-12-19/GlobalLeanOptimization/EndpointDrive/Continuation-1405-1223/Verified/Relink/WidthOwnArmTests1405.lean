import WidthDualConsumer1302
namespace RectangularH3.WidthStep
open Matrix MvPolynomial
open scoped BigOperators

variable {E A B C : Type*}
  [Fintype E] [Fintype A] [Fintype B] [Fintype C]
  [DecidableEq E] [DecidableEq A] [DecidableEq B] [DecidableEq C]

/-- Actual own-arm coordinate selector: the transpose reads the original
new-centre arm coordinates literally. -/
theorem own_selector_read1405 (x : AllArms E A B C→ℂ)
    (j : Arms A A (Plus B) (Plus C)) :
    (ownVelocitySelector1302 : Matrix (AllArms E A B C) (Arms A A (Plus B) (Plus C)) ℂ)ᵀ.mulVec x j =
      x (.inr j.1,j.2) := by
  classical
  change ∑ i,(if i=(.inr j.1,j.2) then (1:ℂ) else 0)*x i=_
  simp [ite_mul]

theorem selected_own_tests1405
    (M : Matrix (NewTen A B C) (AllArms E A B C) ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (M*ownVelocitySelector1302)ᵀ.mulVec q=0) :
    ∀ j a,Mᵀ.mulVec q (.inr j,a)=0 := by
  rw [Matrix.transpose_mul,←Matrix.mulVec_mulVec] at hq
  intro j a
  have h := congrFun hq (j,a)
  rwa [own_selector_read1405] at h

/-- Only the actual own columns need to vanish for the row-quotient
description. Do not assume full stress vanishing at this stage. -/
theorem own_test_readback1405 (s : A→ℂ) (v : FullRaw E A B C→ℂ)
    (q : NewTen A B C→ℂ)
    (hq : (quotientAt1302 s v*ownVelocitySelector1302)ᵀ.mulVec q=0) :
    (∀ i j,∑ k,eval v (rawZ1140 s (.inr i) k)*extendStress1140 q (i,j,k)=0) ∧
    (∀ i k,∑ j,eval v (rawY1140 s (.inr i) j)*extendStress1140 q (i,j,k)=0) := by
  classical
  let Q := extendStress1140 q
  let x : E⊕A→A→ℂ := fun e i => eval v (rawX1140 e i)
  let y : E⊕A→Plus B→ℂ := fun e j => eval v (rawY1140 s e j)
  let z : E⊕A→Plus C→ℂ := fun e k => eval v (rawZ1140 s e k)
  have hh : ∀ j a, ((tangent1140 x y z)ᵀ).mulVec Q (.inr j,a)=0 := by
    have hM : ((fullTangent1140 s).map (eval v))=tangent1140 x y z := by
      rw [fullTangent1140,tangent_map1140]
    intro j a
    rw [←hM,show Q=extendStress1140 q by rfl,extendStress_transpose1140]
    exact selected_own_tests1405 (quotientAt1302 s v) q hq j a
  have hx (i j : A) : x (.inr i) j=if i=j then 1 else 0 := by
    simp [x,rawX1140]
  constructor
  · intro i j
    have h := hh i (.inr (.inl j))
    rw [transpose_second1140,Finset.sum_eq_single i] at h
    · simpa [hx,z] using h
    · intro k _ hk
      simp [hx,Ne.symm hk]
    · simp
  · intro i k
    have h := hh i (.inr (.inr k))
    rw [transpose_third1140,Finset.sum_eq_single i] at h
    · simpa [hx,y] using h
    · intro j _ hj
      simp [hx,Ne.symm hj]
    · simp

#print axioms own_selector_read1405
#print axioms selected_own_tests1405
#print axioms own_test_readback1405
end RectangularH3.WidthStep
